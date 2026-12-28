"""Additional exact endpoints. Run after certify.py, with the same project and compiler."""
from certify import *
import sys
import time
points={
    18:(34,42,62,70,79,88,95,104,113,119,129,135,144),
    19:(36,44,64,72,78,87,94,103,113,121,131,134,149,153),
    20:(36,44,64,72,81,87,98,102,117,121,131,135,146,157),
    21:(42,50,70,78,87,95,104,113,120,129,135,143,153,164,169),
    22:(42,50,70,78,88,96,105,111,121,127,140,144,155,161,171,177),
    23:(42,50,78,86,96,105,111,119,128,136,149,153,163,168,181,183),
}
target={18:15,19:16,20:16,21:17,22:18,23:18}


def run(L,order,lib,k):
    bases=AW+EXACT+[15,16]
    require(len(bases)>=min(L,20),L)
    n,E=diagram(L,None,order)
    require(E==alternate(L,None,order),"edge check")
    def other(v):
        j=v-2
        return 2+encode((j%8)//4,j%4,j//8+1,order)
    p={other(v) for v in points[L]}
    require(len(p)+2==target[L] and max(p)<n and all(len(p.intersection(row))<3 for row in E),"lower witness")
    ok,calls,w=search(lib,n,E,k,2,order,limits(L,k,True,bases))
    text=f"L={L}, order={order}, edges={len(E)}, upper tested={k}, exists={ok}, lower={target[L]}, nodes={sum(calls)}, ranks={calls}."
    print(text,flush=True)
    if ok:
        print("Witness",[(i,x) for i,x in enumerate(w) if x],flush=True)
    return text,ok


if __name__=="__main__":
    lib=library(False)
    for arg in sys.argv[1:]:
        L,order,*rest=map(int,arg.split("/"))
        k=rest[0] if rest else target[L]
        line,ok=run(L,order,lib,k)
        out=HERE.parent/".build"/"larger"
        out.mkdir(parents=True,exist_ok=True)
        (out/f"{L}-{order}-{k}.txt").write_text(line+"\n",encoding="utf-8")
