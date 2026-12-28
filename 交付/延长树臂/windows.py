"""Recheck the growth bounds for the two-layer four-armed spider, using unweighted BFS."""
from __future__ import annotations
from ctypes import CDLL, POINTER, c_int, c_uint, c_ulonglong, c_ubyte
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOLS = ROOT/"problems/RainbowFour/tools"
sys.path.insert(0,str(TOOLS))
from small_exact import four_sets, grid, require

TAIL = [0,3,3,4,5,6,7,8,8,10,10,12,12,14,14]
AW = [0,5,5,6,6,7,8,8,9,10,10,11,12]


def library(narrow):
    build = HERE.parent/".build"
    build.mkdir(exist_ok=True)
    directory = Path(tempfile.mkdtemp(dir=build,prefix="window-"))
    win = os.name=="nt"
    output = directory/("check.dll" if win else "check.so")
    home = Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0"
    clang = home/"bin/clang.exe"
    if win and clang.is_file() and "CC" not in os.environ:
        exe,extra = str(clang), ["-L"+str(home/"lib")]
    else:
        exe = os.environ.get("CC") or shutil.which("clang")
        extra = [] if win else ["-fPIC"]
    if not exe:
        raise RuntimeError("Use Clang with _BitInt(192), or set CC to its path.")
    cmd=[exe,"-Wall","-Wextra","-Werror","-shared","-O3",str(HERE/"window.c"),"-o",str(output),*extra]
    if narrow:
        cmd.append("-DNARROW")
    subprocess.run(cmd,check=True)
    lib = CDLL(str(output))
    lib.search.argtypes = (c_int,c_int,c_uint,POINTER(c_ubyte),POINTER(c_ulonglong),
                           POINTER(c_ubyte),c_int,c_int,POINTER(c_ubyte))
    lib.search.restype = c_int
    return lib


def limits(L, k, use=True, bases=None):
    if bases is None:
        bases=AW
    # [lo, hi) for the 0-indexed rank r in the sorted first occurrences.
    ranges = []
    for r in range(k):
        lo,hi = 0,8*L+2
        if use:
            for m in range(1,L):
                if m<len(bases) and r>=bases[m]-1:
                    lo = max(lo,8*m+2)
                t = L-m
                if t<len(TAIL) and m>=t and r<k-TAIL[t]:
                    hi = min(hi,8*m+2)
        ranges.extend([lo,hi])
    return ranges


def search(lib,n,E,k,centres,ordering,rs):
    require(len(rs)==2*k and 1<=k<=n and all(0<=v<=n for v in rs),"invalid windows")
    require(all(0<=a<b<c<d<n for a,b,c,d in E),"invalid four-set")
    buf = (c_ubyte*(4*len(E))).from_buffer_copy(bytes(v for e in E for v in e))
    counts = (c_ulonglong*(k+2))()
    sol = (c_ubyte*n)()
    win = (c_ubyte*(2*k))(*rs)
    rc = lib.search(n,k,len(E),buf,counts,sol,centres,ordering,win)
    require(rc in (0,1), ("solver status",rc,n,k))
    if rc:
        require(set(sol)==set(range(k)) and all(len({sol[v] for v in e})<4 for e in E),
                ("solution invalid",n,k,list(sol)))
        require(all(rs[2*c]<=list(sol).index(c)<rs[2*c+1] for c in range(k)),"representatives")
    return bool(rc), list(counts), list(sol)


def encode(b,a,d,order):
    return (d-1)*8+(4*b+a if order==1 else 2*a+b)


def diagram(L,m,order):
    # m=None keeps all vertices. Otherwise all of X_m is given one common label.
    labels = grid(L)[0]
    n, raw = four_sets(L)
    require(n==len(labels)==8*L+2,"graph order")
    if m is None:
        ids = [b if d==0 else 2+encode(b,a,d,order) for b,a,d in labels]
        size = n
    else:
        ids = [0 if d<=m else 1+encode(b,a,d-m,order) for b,a,d in labels]
        size = 8*(L-m)+1
    require(set(ids)==set(range(size)),"labels")
    edges = set()
    for q in raw:
        row = tuple(sorted(ids[v] for v in q))
        if row[0]<row[1]<row[2]<row[3]:
            edges.add(row)
    return size, sorted(edges)


def bridge(lib,L,order,windows=True,sym=True,k=None):
    if k is None:
        k=L
    n,E = diagram(L,None,order)
    ret,calls,w = search(lib,n,E,k,2,order if sym else 0,limits(L,k,windows))
    print(f"Bridge L={L}, k={k}, order={order}, edges={len(E)}, exists={ret}, visits={sum(calls)}, ranks={calls}.",flush=True)
    if ret:
        print("Witness",w,flush=True)
    return ret


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--bridge",nargs="+",type=int,required=True)
    p.add_argument("--order",type=int,choices=[1,2],default=1)
    p.add_argument("--no-sym",action="store_true")
    p.add_argument("--unrestricted",action="store_true")
    args=p.parse_args()
    lib=library(max(args.bridge)<=15)
    for L in args.bridge:
        bridge(lib,L,args.order,not args.unrestricted,not args.no_sym)
