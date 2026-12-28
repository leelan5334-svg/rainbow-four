/* Finite CSP for rainbow-free colourings, no external solver.
   Build as a shared library with Clang or GCC. The Python driver passes
   the four-sets as rows of four unsigned bytes, and checks any witness.
   All masks are exact for n < 128 and at most 15 colours. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

typedef unsigned __int128 Mask;
typedef unsigned long long Count;
typedef unsigned short Domain;
typedef unsigned char Byte;
enum { NN=128, CC=16, MAXDEG=65536 };

static Mask completes[NN][NN][NN];
static unsigned deg[NN], incident[NN][MAXDEG];
static int n,k,rep[CC];
static Count *visits;
static Byte *solution;

static Mask bit(int i) { return (Mask)1 << i; }
static int next(Mask s) {
    Count lo=(Count)s;
    return lo ? __builtin_ctzll(lo) : 64+__builtin_ctzll((Count)(s>>64));
}

/* If three other domains are pairwise disjoint, the vertex must take a
   colour from their union. An empty domain is a certificate of failure.
   The remaining search branches on every possible value in a domain. */
static int complete(Domain *D, Mask changed) {
    ++visits[k+1];
    while (changed) {
        int a=next(changed);
        changed &= changed-1;
        for (unsigned i=0; i<deg[a]; ++i) {
            unsigned e=incident[a][i];
            int b=e&255, c=(e>>8)&255, d=e>>16;
            Domain w=D[a], x=D[b], y=D[c], z=D[d];
            if ((w & (w-1)) == 0 && (w==x || w==y || w==z)) continue;
            if ((x & (x-1)) == 0 && (x==y || x==z)) continue;
            if ((y & (y-1)) == 0 && y==z) continue;
#define REDUCE(v,A,B,C) do { \
    if (!(((A)&(B)) | ((A)&(C)) | ((B)&(C)))) { \
        Domain t=D[v] & ((A)|(B)|(C)); \
        if (!t) return 0; \
        if (D[v]!=t) { D[v]=t; changed |= bit(v); } \
    } \
} while (0)
            REDUCE(a,x,y,z);
            REDUCE(b,w,y,z);
            REDUCE(c,w,x,z);
            REDUCE(d,w,x,y);
#undef REDUCE
        }
    }
    int pick=-1, few=CC;
    for (int v=0; v<n; ++v) {
        int d=__builtin_popcount((unsigned)D[v]);
        if (d==0) return 0;
        if (d>1 && d<few) { pick=v; few=d; }
    }
    if (pick<0) {
        for (int v=0; v<n; ++v) solution[v]=(Byte)__builtin_ctz((unsigned)D[v]);
        return 1;
    }
    Domain scratch[NN];
    for (unsigned f=D[pick]; f; f&=f-1) {
        for(int v=0; v<n; ++v) scratch[v]=D[v];
        scratch[pick]=(Domain)(f & -f);
        if (complete(scratch,bit(pick))) return 1;
    }
    return 0;
}

/* rep[j] is the first occurrence of colour j. allowed[j] is a mask of
   vertices which could have that colour. later is the common mask of
   vertices that could have a colour which has not yet appeared. */
static int extend(int r, const Mask *allowed, Mask later) {
    ++visits[r];
    if (r==k) {
        Domain D[NN];
        for(int v=0; v<n; ++v) {
            unsigned x=0;
            for(int i=0; i<k; ++i) if (allowed[i]&bit(v)) x|=1u<<i;
            if (!x) return 0;
            D[v]=(Domain)x;
        }
        for(int i=0; i<k; ++i) {
            if (!(D[rep[i]] & (1u<<i))) return 0;
            D[rep[i]]=(Domain)(1u<<i);
        }
        /* Starting with all vertices also checks edges without representatives. */
        return complete(D,bit(n)-1);
    }
    for (Mask choices=later; choices; choices&=choices-1) {
        int v=next(choices);
        if (v>n-(k-r)) break;
        Mask nm[CC];
        for (int j=0; j<r; ++j) nm[j]=allowed[j];
        nm[r]=later & ~(bit(v)-1);
        Mask fresh=nm[r] & ~bit(v);
        for (int a=0; a<r; ++a) for (int b=a+1; b<r; ++b) {
            Mask hit=completes[rep[a]][rep[b]][v];
            if (!hit) continue;
            fresh &= ~hit;
            for(int j=0; j<r; ++j) if (j!=a && j!=b) nm[j]&=~hit;
        }
        Mask joined=(r+1<k ? fresh : 0);
        for(int j=0; j<=r; ++j) joined |= nm[j];
        if (joined != bit(n)-1) continue;
        rep[r]=v;
        if (extend(r+1,nm,fresh)) return 1;
    }
    return 0;
}

API int search(int order,int colours,unsigned rows,const Byte *edges,
               Count *counters,Byte *output) {
    if (order<1 || order>=NN || colours<1 || colours>=CC || colours>order) return -1;
    n=order; k=colours; visits=counters; solution=output;
    for(int j=0; j<k+2; ++j) visits[j]=0;
    for(int a=0; a<n; ++a) {
        deg[a]=0;
        for(int b=a+1; b<n; ++b)
            for(int c=b+1; c<n; ++c) completes[a][b][c]=0;
    }
    for(unsigned i=0; i<rows; ++i) {
        const Byte *e=edges+4*i;
        if (!(e[0]<e[1] && e[1]<e[2] && e[2]<e[3] && e[3]<n)) return -2;
        for(int j=0; j<4; ++j) {
            int v=e[j],a=e[j==0],b=e[1+(j<=1)],c=e[2+(j<=2)];
            if (deg[v]==MAXDEG) return -3;
            incident[v][deg[v]++]=(unsigned)(a+(b<<8)+(c<<16));
            completes[a][b][c] |= bit(v);
        }
    }
    Mask allowed[CC];
    allowed[0]=bit(n)-1;
    rep[0]=0;
    return extend(1,allowed,allowed[0]&~bit(0));
}
