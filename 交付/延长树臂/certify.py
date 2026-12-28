"""Certify the local profile, exact values and the finite bridge for all larger lengths."""
from __future__ import annotations
from collections import defaultdict
from hashlib import sha256
from itertools import permutations,combinations
from pathlib import Path
import argparse
from windows import (HERE,TOOLS,TAIL,AW,diagram,encode,grid,library,limits,require,search)

P13 = (10,18,38,46,63,72,81,89,95,104)
P16 = (18,26,46,54,71,80,88,97,105,111,119,128)
PRIVATE = {13:P13,14:P13,15:P16[:-1],16:P16,17:P16}
EXACT = [12,12,13,14,14]


def alternate(L,m,order):
    # A second edge construction. It uses the distance formula directly and
    # forms a pair of endpoint spheres of every admissible middle pair.
    vertices=[(b,-1,0) for b in range(2)]+[(b,a,d) for d in range(1,L+1)
        for a in range(4) for b in range(2)]
    if m is None:
        ids=[b if d==0 else 2+encode(b,a,d,order) for b,a,d in vertices]
    else:
        ids=[0 if d<=m else 1+encode(b,a,d-m,order) for b,a,d in vertices]
    spheres=[defaultdict(set) for _ in vertices]
    rows=[]
    for i,(b,a,d) in enumerate(vertices):
        for j in range(i):
            e,c,h=vertices[j]
            if m is not None and ids[i]==ids[j]:
                continue
            distance=(abs(d-h) if a==c else d+h)+(b!=e)
            spheres[i][distance].add(ids[j])
            spheres[j][distance].add(ids[i])
            rows.append((i,j,distance))
    edges=set()
    for i,j,d in rows:
        x,y=ids[i],ids[j]
        for u in spheres[i][d]:
            if u==y:
                continue
            for v in spheres[j][d]:
                if v!=x and v!=u:
                    edges.add(tuple(sorted((u,x,y,v))))
    return sorted(edges)


def local_windows(t,k,certified):
    # Only previously certified widths occur below. The old palette has one label.
    result=[]
    for r in range(k):
        lo,hi=0,8*t+1
        if t>8:
            for s in range(1,t):
                if r>=1+certified[s]:
                    lo=max(lo,8*s+1)
                if r<k-certified[t-s]:
                    hi=min(hi,8*s+1)
        result.extend((lo,hi))
    return result


def solve_local(lib,t,certified):
    n,E=diagram(2*t,t,1)
    require(E==alternate(3*t+1,2*t+1,1),"Shift check failed")
    k=TAIL[t]+2
    yes,_,w=search(lib,n,E,k-1,1,0,[0,n]*(k-1))
    require(yes and w[0]==0,"Missing construction")
    counts=[]
    for order in (1,2):
        if order==2:
            n,E2=diagram(2*t,t,2)
        else:
            E2=E
        # No arm or layer symmetry is used to rule out colours in the tail problem.
        ok,visits,_=search(lib,n,E2,k,1,0,local_windows(t,k,certified))
        require(not ok,("tail upper",t,order))
        counts.append(sum(visits))
    certified[t]=k-2
    return (f"Tail {t:2}  edges {len(E):6}  K={k-2:2}  upper nodes {counts[0]},{counts[1]}",
            "  lower "+",".join(f"{i}={x}" for i,x in enumerate(w) if x))


def layers32():
    # The printed word places both layers of a private pair at every odd offset.
    word = [int(x) for x in "0101232301012323"]
    _,index,ds=grid(62)
    marks=[index[b,a,31+2*j+1] for j,a in enumerate(word) for b in range(2)]
    spheres={}
    for y in marks:
        groups=defaultdict(int)
        for v,d in enumerate(ds[y]):
            groups[d]|=1<<v
        spheres[y]=groups
    count=0
    for x,y,z in permutations(marks,3):
        d=ds[x][y]
        require(ds[y][z]!=d and not (spheres[y][d] & spheres[z][d]),("31-step witness",x,y,z))
        count+=1
    require(count==29760,"Incorrect triple count")
    for i,j,k in permutations(range(16),3):
        if word[i]==word[j]==word[k]:
            u,v=abs(i-j),abs(j-k)
            require(u>=2 and u!=v and abs(2*u-v)>=2,"word arithmetic")
    return "32 private marks in X_62. All 29,760 ordered triples passed the two BFS sphere tests."


def small_logs():
    original=(TOOLS.parent/"verification/small.txt").read_text(encoding="utf-8").splitlines()
    rows=[list(map(int,s.split()[:4])) for s in original if s.split() and s.split()[0].isdigit()]
    require([p[0] for p in rows]==list(range(1,13)) and [p[3] for p in rows]==AW[1:],"Base audit")


def finite(lib,L,k,bases):
    n,E=diagram(L,None,1)
    require(E==alternate(L,None,1),"Graph formula and BFS differ")
    if L in PRIVATE:
        selected=set(PRIVATE[L])
        require(len(selected)+2==k and max(selected)<n,"Private label count")
        require(all(sum(v in selected for v in row)<3 for row in E),("rainbow lower",L))
        # At the next colour count any split of the common colour must create a rainbow.
        failures=sum(len(selected.intersection(e))==2 and 0 in e for e in E)
        require(failures>0,("negative control",L))
    visits=[]
    for order in (1,2):
        if order==2:
            n,E2=diagram(L,None,2)
        else:
            E2=E
        ok,calls,_=search(lib,n,E2,k,2,order,limits(L,k,True,bases))
        require(not ok,("upper",L,k,order))
        visits.append(sum(calls))
    result=[f"Full {L:2}  edges {len(E):6}  upper={k:2}  nodes {visits[0]},{visits[1]}"]
    if L in PRIVATE:
        result.append(f"  lower={k-1}, private IDs {','.join(map(str,PRIVATE[L]))}, split-at-hub rainbow sets {failures}")
    return result


def certify(tails_only=False):
    report=[]
    def say(line):
        report.append(line)
        print(line,flush=True)
    small_logs()
    say("BFS checked against the explicit tree-product metric. Each upper search uses two vertex orders.")
    say("Private IDs use 2 + 8*(depth-1) + 4*layer + arm. For contracted tails replace 2 by 1 and use relative depth.")
    for path in [HERE/"certify.py", HERE/"windows.py", HERE/"window.c", TOOLS/"small_exact.py", TOOLS/"check_graph.py"]:
        say(f"{path.name}  sha256 {sha256(path.read_bytes()).hexdigest()}")
    narrow=library(True)
    certified={}
    for t in range(1,15):
        for entry in solve_local(narrow,t,certified):
            say(entry)
    say(layers32())
    for t in range(7,33):
        r=t
        while r>=15:
            r-=8
        require(certified[r]+((t-r)//8)*certified[8]==2*((t+1)//2), "Profile recurrence")
    say("K(t) = 2 ceil(t/2) for 7 <= t <= 32. Upper recurrence via widths 7 through 14.")
    if tails_only:
        return report
    wide=library(False)
    bases=AW.copy()
    for L,k in enumerate(EXACT,start=13):
        for entry in finite(wide,L,k,bases):
            say(entry)
        require(len(bases)==L,"Unexpected prefix bound")
        bases.append(k)
    say("PASS. Exact values for lengths 13 through 17 are 12,12,13,14,14.")
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    p.add_argument("--tails-only",action="store_true")
    args=p.parse_args()
    if args.tails_only and args.record:
        p.error("Only a full run may be recorded.")
    result="\n".join(certify(args.tails_only))+"\n"
    log=HERE/"核验记录.txt"
    if args.record:
        log.write_text(result,encoding="utf-8")
    elif not args.tails_only and log.exists():
        require(log.read_text(encoding="utf-8")==result,"Recorded result differs")
