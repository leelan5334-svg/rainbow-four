"""Certify exact small anti-van der Waerden numbers using the companion C search."""
import argparse
from collections import defaultdict
from ctypes import CDLL, POINTER, c_int, c_uint, c_ulonglong, c_ubyte
from itertools import permutations
from pathlib import Path
import os
import shutil
import subprocess
from check_graph import grid, require

ROOT = Path(__file__).resolve().parents[1]
# IDs follow grid(): layer 0, then layer 1. In each layer the centre comes
# first, followed by the four arms, with depth increasing within each arm.
PRIVATE = {
    1: None,  # the published witness is written explicitly in private_colour()
    2: (0, 2, 13),
    3: (0, 3, 13, 16),
    4: (0, 1, 8, 21),
    5: (1, 3, 10, 34, 36),
    6: (1, 2, 10, 12, 41, 43),
    7: (0, 1, 12, 14, 48, 50),
    8: (2, 4, 14, 16, 53, 57, 63),
    9: (2, 5, 16, 18, 39, 42, 62, 64),
    10: (1, 4, 18, 20, 42, 45, 69, 71),
    11: (2, 3, 22, 50, 62, 74, 78, 86, 87),
    12: (3, 6, 20, 24, 34, 52, 55, 69, 73, 83),
}


def four_sets(L):
    labels, _, ds = grid(L)
    n = len(labels)
    result = set()
    near = [defaultdict(list) for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a != b:
                near[a][ds[a][b]].append(b)
    # Reverse a tuple if necessary so the two middle vertices are increasing.
    for b in range(n):
        for c in range(b+1,n):
            d = ds[b][c]
            for a in near[b][d]:
                if a == c:
                    continue
                for w in near[c][d]:
                    if w != a and w != b:
                        result.add(tuple(sorted((a,b,c,w))))
    if L <= 3:
        literal = {tuple(sorted((a,b,c,d))) for a,b,c,d in permutations(range(n),4)
                   if ds[a][b] == ds[b][c] == ds[c][d]}
        require(result == literal, ("BFS edge list",L))
    return n, sorted(result)


def library():
    build = ROOT / ".build"
    build.mkdir(exist_ok=True)
    source = ROOT / "tools" / "transversal.c"
    win = os.name == "nt"
    output = build / ("transversal.dll" if win else "transversal.so")
    home = Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0"
    clang = home / "bin/clang.exe"
    if win and clang.exists() and "CC" not in os.environ:
        exe,extra = str(clang), ["-L"+str(home/"lib")]
    else:
        exe = os.getenv("CC") or shutil.which("clang") or shutil.which("gcc")
        extra = [] if win else ["-fPIC"]
    if not exe:
        raise RuntimeError("Set CC to a GCC/Clang executable with 128-bit integer support.")
    cmd = [exe, "-Wall","-Wextra","-Werror","-shared","-O3",str(source),"-o",str(output),*extra]
    subprocess.run(cmd,check=True)
    lib = CDLL(str(output))
    lib.search.argtypes = (c_int,c_int,c_uint,POINTER(c_ubyte),POINTER(c_ulonglong),POINTER(c_ubyte))
    lib.search.restype = c_int
    return lib


def decide(lib,n,k,E):
    buf = (c_ubyte*(4*len(E))).from_buffer_copy(bytes(v for e in E for v in e))
    counters = (c_ulonglong*(k+2))()
    sol = (c_ubyte*n)()
    rc = lib.search(n,k,len(E),buf,counters,sol)
    require(rc in (0,1), ("solver capacity or input check",rc,n,k))
    if rc:
        require(set(sol)==set(range(k)) and all(len({sol[v] for v in e})<4 for e in E),
                ("returned assignment",n,k,list(sol)))
    return bool(rc), list(counters), list(sol)


def private_colour(L,n):
    if L == 1:
        return [0,1,1,1,1,1,0,0,2,3]
    colour = [0]*n
    for c,v in enumerate(PRIVATE[L],1):
        colour[v] = c
    return colour


def relabel(E, order):
    inverse = {old:i for i,old in enumerate(order)}
    require(len(inverse)==len(order) and set(inverse)==set(range(len(order))), "permutation")
    return sorted(tuple(sorted(inverse[v] for v in e)) for e in E)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start",type=int,default=1)
    parser.add_argument("--end",type=int,default=max(PRIVATE))
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    if not 1 <= args.start <= args.end <= max(PRIVATE):
        parser.error("unsupported range")
    if args.record and (args.start!=1 or args.end!=max(PRIVATE)):
        parser.error("record only after the entire advertised range")
    lib = library()
    notes = []
    def say(msg):
        print(msg,flush=True)
        notes.append(msg)
    say("Exact finite searches. Four-sets from independent BFS. Lower witnesses checked separately.")
    say("Two orders for each upper bound, plus a positive control with aw-1 colours.")
    say("L   order   four_sets   aw   full_rep_tuples   reversed_tuples   propagation_nodes   all_prefix_counts")
    for L in range(args.start,args.end+1):
        n,E = four_sets(L)
        colour = private_colour(L,n)
        k = len(set(colour))+1
        require(all(len({colour[v] for v in e})<4 for e in E), ("lower witness",L))
        sat,counts,sol = decide(lib,n,k,E)
        require(not sat, ("stronger witness found",L,k,sol))
        # A separate ordering by depth, then layer and arm, reversing the depth order.
        labels,_,_ = grid(L)
        order = sorted(range(n), key=lambda v: (-labels[v][2],labels[v][0],labels[v][1]))
        other,c2,sol2 = decide(lib,n,k,relabel(E,order))
        require(not other, ("different result in a new order",L,k,sol2))
        # A valid solution has representatives first, so a solver always
        # reporting failure cannot pass, even at the largest test sizes.
        prefix = [colour.index(i) for i in range(k-1)]
        order = prefix+[v for v in range(n) if v not in prefix]
        good,_,_ = decide(lib,n,k-1,relabel(E,order))
        require(good, ("positive control failed",L))
        say(f"{L:2} {n:7} {len(E):11} {k:4} {counts[k]:17} {c2[k]:17} {counts[k+1]:19}   {counts[1:k+1]}")
    say("PASS. No colouring with exactly aw colours avoids all rainbow four-sets.")
    say("The lower colourings have aw-1 colours. Merging colours gives lower witnesses for every smaller count.")
    if args.record:
        (ROOT/"verification"/"small.txt").write_text("\n".join(notes)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
