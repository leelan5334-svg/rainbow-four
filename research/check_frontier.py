"""Independent lower witnesses. Read neither the search program nor its hypergraph."""
from itertools import product
from collections import defaultdict,Counter
# The centre in each layer has arm = -1. Others are numbered by depth, layer, arm.
marked={
 21:{42,50,70,78,87,95,104,113,120,129,135,143,153,164,169},
 22:{42,50,70,78,88,96,105,111,121,127,140,144,155,161,171,177},
 23:{42,50,78,86,96,105,111,119,128,136,149,153,163,168,181,183},
}
def audit(length,S):
    V=[(0,0,-1),(0,1,-1)]+list(product(range(1,length+1),range(2),range(4)))
    if not S<=set(range(len(V))):raise ValueError('out of range')
    def dist(x,y):
        m,b,i=V[x];n,c,j=V[y]
        return (b!=c)+(abs(m-n) if i==j else m+n)
    spheres=[defaultdict(list) for _ in V]
    for i in range(len(V)):
        for j in range(len(V)):
            if i!=j:spheres[i][dist(i,j)].append(j)
    hist=Counter();objects=set()
    for y in range(len(V)):
        for d,zs in spheres[y].items():
            for z in zs:
                if y>=z:continue
                for x in zs:
                    if x==z:continue
                    for w in spheres[z][d]:
                        if w==x or w==y:continue
                        key=tuple(sorted((x,y,z,w)))
                        if key in objects:continue
                        objects.add(key)
                        t=sum(v in S for v in key)
                        if t>=3:raise ValueError(('rainbow',key))
                        hist[t]+=1
    print('L =',length,'marked =',len(S),'four-sets =',len(objects),'by marked count =',dict(sorted(hist.items())),'lower bound =',len(S)+2)
    if sum(hist.values())!=len(objects) or not objects:raise ValueError('incomplete count')
if __name__=='__main__':
    for length,S in marked.items():audit(length,S)
    print('PASS. Each additional vertex may take the background colour under the extension theorem.')
