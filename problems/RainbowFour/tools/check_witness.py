"""Verify an explicit 35-colouring of X_64 by checking every actual progression."""
from collections import Counter, defaultdict
from itertools import combinations
from check_graph import grid, require

# Top-level index is the layer, then arm (numbered from zero), then the depth.
WITNESS = (
    ((25,43,45,54), (34,38,56,62), (36,58,59,63,64), (27,29,32,47,49)),
    ((27,29,32,47,49), (34,38,52,56), (36,40,41), (25,43,45,54)),
)


def check():
    labels,index,ds = grid(64)
    n = len(labels)
    selected = [index[b,a,j] for b,layer in enumerate(WITNESS)
                for a,arm in enumerate(layer) for j in arm]
    require(len(set(selected)) == len(selected) == 34, selected)
    f = [0]*n
    for i,v in enumerate(selected,1):
        f[v] = i
    near = [defaultdict(list) for _ in range(n)]
    for x in range(n):
        for y in range(n):
            if x != y:
                near[x][ds[x][y]].append(y)
    # Every ordered progression or its reverse has an increasing middle pair.
    # The endpoints range over the complete BFS spheres of that distance.
    by_marked = Counter()
    for y,z in combinations(range(n),2):
        d = ds[y][z]
        for x in near[y][d]:
            if x == z:
                continue
            for w in near[z][d]:
                if w == y or w == x:
                    continue
                hits = (f[x]!=0)+(f[y]!=0)+(f[z]!=0)+(f[w]!=0)
                by_marked[hits] += 2
                require(hits<=2, (labels[x],labels[y],labels[z],labels[w]))
    require(len(set(f)) == 35 and n == 514, "exact colours or order")
    print(f"L=64: {n} vertices, {len(selected)} private colours plus one common colour.")
    print("Private vertex IDs:",selected)
    print(f"Checked {sum(by_marked.values())} ordered graph progressions, including reversals.")
    print("Number by private vertices:",dict(sorted(by_marked.items())))
    print("PASS. Every progression has at most two private vertices, so a_64 >= 36.")
    return by_marked


if __name__ == "__main__":
    check()
