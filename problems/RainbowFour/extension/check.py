"""Independent finite checks on marked sets, obsolete triples and optimal witnesses."""
from collections import defaultdict
from itertools import combinations,permutations
from pathlib import Path
import argparse
import re
import sys

HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent
WORK=PROJECT.parents[1]
sys.path.insert(0,str(PROJECT/"tools"))
sys.path.insert(0,str(WORK/"交付/延长树臂"))
from check_graph import grid, require
from small_exact import PRIVATE as SMALL
from certify import PRIVATE as MEDIUM
from further import points as MORE

def known_values():
    short=(PROJECT/"verification/small.txt").read_text(encoding="utf-8")
    middle=(WORK/"交付/延长树臂/核验记录.txt").read_text(encoding="utf-8")
    end=(WORK/"交付/延长树臂/新增核验.txt").read_text(encoding="utf-8")
    values={int(line.split()[0]):int(line.split()[3]) for line in short.splitlines()
            if line.split() and line.split()[0].isdigit()}
    values.update({int(L):int(k) for L,k in re.findall(r"(?m)^Full +(\d+) +edges +\d+ +upper=(\d+)",middle)})
    values.update({int(L):int(k) for L,k in re.findall(r"Both orders agree\. Exact value a\((\d+)\)=(\d+)",end)})
    require(all("PASS." in record for record in (short,middle,end)),"Prior upper bounds missing")
    require(sorted(values)==list(range(1,21)),"Unexpected base sequence")
    return values

def four_sets(L):
    # Generate sets from graph edges and BFS. This traversal chooses both
    # endpoints after choosing the two middle points, with no colour assumptions.
    labels,I,ds=grid(L)
    near=[defaultdict(list) for _ in labels]
    for v,row in enumerate(ds):
        for u,d in enumerate(row):
            if d:
                near[v][d].append(u)
    edges=set()
    for i,j in combinations(range(len(labels)),2):
        d=ds[i][j]
        for x in near[i][d]:
            if x==j:
                continue
            for y in near[j][d]:
                if y!=i and x!=y:
                    edges.add(tuple(sorted((x,i,j,y))))
    return labels,I,ds,edges

def triple_masks(n,edges):
    result=[[0]*n for _ in range(n)]
    for e in edges:
        mask=sum(1<<v for v in e)
        for x,y in combinations(e,2):
            result[x][y]|=mask^(1<<x)^(1<<y)
            result[y][x]=result[x][y]
    return result

def set_of_three(n,U):
    for x in range(n):
        for y in range(x+1,n):
            mask=((1<<n)-(1<<(y+1))) & ~U[x][y]
            while mask:
                bit=mask&-mask
                yield x,y,bit.bit_length()-1
                mask-=bit

def anchors(L,labels):
    if L<=12:
        return [labels[v] for v in SMALL[L]]
    return [((v-2)%8//4,(v-2)%4,(v-2)//8+1) for v in (MEDIUM if L<=17 else MORE)[L]]

def expected(L,I):
    return {tuple(sorted([I[b,a,L],I[b,a,r-1],I[1-b,c,r]]))
            for b in range(2) for a in range(4) for c in range(4) if a!=c
            for r in range(2,L+1) if 2*r>L+1 and r!=L-1}

def obstruction(L,labels,J,ds,e):
    assignment={J[labels[n]]:i+1 for i,n in enumerate(e)}
    v=[labels[n] for n in e]
    (bx,a,k),(by,c,r),(bz,g,j)=next((x,y,z) for x,y,z in permutations(v)
        if x[2]==L and x[0]==z[0]!=y[0] and x[1]==z[1]!=y[1] and y[2]==z[2]+1)
    require(k==L and j==r-1,"Triple labels")
    x,y,z=(J[t] for t in [(bx,a,L),(by,c,r),(bz,g,j)])
    for f in range(4):
        if f in (a,c):
            continue
        h=next(i for i in range(4) if i not in (a,c,f))
        w=J[by,f,L+1]
        u=J[bx,h,L]
        q=J[by,h,r]
        # Taking a fifth value represents an arbitrary new colour.
        for colour in range(5):
            assignment[w]=colour
            hit=False
            for path in ((x,y,w,z),(u,y,w,z),(z,w,q,x),(q,x,y,w)):
                require(len(set(path))==4 and all(ds[p][q]==L+r+1
                        for p,q in zip(path,path[1:])),"Bad blocking path")
                if len({assignment.get(t,0) for t in path})==4:
                    hit=True
            require(hit,"A colour remains available")
        del assignment[w]

def run():
    values=known_values()
    prev=four_sets(1)
    lines=["Finite checks of the extension theorem. Unrestricted upper bounds are read from earlier runs.",
           "Columns: L, graph four-sets, safe triples, lost after one step, private witness size, a(L)."]
    total=lost=0
    for L in range(1,21):
        labels,I,dist,edges=prev
        n=len(labels)
        U=triple_masks(n,edges)
        nxt,J,ds,nextedges=four_sets(L+1)
        V=triple_masks(len(nxt),nextedges)
        embed=[J[p] for p in labels]
        require(all(ds[embed[p]][embed[q]]==dist[p][q] for p,q in combinations(range(n),2)),"Not isometric")
        actual=set()
        good=0
        for x,y,z in set_of_three(n,U):
            good+=1
            if (V[embed[x]][embed[y]]>>embed[z])&1:
                actual.add((x,y,z))
                forbidden=U[x][y]|U[x][z]|U[y][z]|(1<<x)|(1<<y)|(1<<z)
                require(forbidden==(1<<n)-1,"Fourth private point possible")
        require(actual==expected(L,I),("Classification",L))
        for triple in actual:
            obstruction(L,labels,J,ds,triple)
        if L==1:
            require(good==0,"Three private points are impossible at length one")
            size=2
        else:
            p=anchors(L,labels)
            size=len(p)
            require(size+2==values[L] and len(set(p))==size,"Witness size")
            for F,D in ((U,I),(V,J)):
                require(all(not ((F[D[x]][D[y]]>>D[z])&1) for x,y,z in combinations(p,3)),"Private witness failed")
            if L>=3:
                require(size>=4,"Insufficient marks for persistence")
        lines.append(f"{L:2} {len(edges):7} {good:7} {len(actual):4} {size:3} {values[L]:3}")
        total+=good
        lost+=len(actual)
        prev=(nxt,J,ds,nextedges)
    lines+=[f"Safe triples {total}. All {lost} failing triples match the formula.",
            f"Tested {10*lost} forced colour cases on the new positions.",
            "PASS. Each witness at lengths 2 through 20 reaches the previously certified threshold minus one.",
            "The graph at length 21 is used only to check extension. Its threshold was not searched here."]
    return "\n".join(lines)+"\n"

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    output=run()
    print(output,end="")
    p=HERE/"finite.txt"
    if args.record:
        p.write_text(output,encoding="utf-8")
    elif p.is_file():
        require(output==p.read_text(encoding="utf-8"),"Mismatch in the stored finite check")
