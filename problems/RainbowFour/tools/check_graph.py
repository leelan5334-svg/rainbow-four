"""Independent finite checks using unweighted BFS and direct enumeration only."""
from collections import Counter, deque
from itertools import combinations, permutations, product
from math import comb


def require(ok, context):
    if not ok:
        raise AssertionError(context)


def grid(length, arms=4, layers=2, edges=None):
    """Tree times a labelled graph. A vertex is (layer, arm, depth)."""
    if edges is None:
        edges = [(i, i + 1) for i in range(layers - 1)]
    tree = [(-1, 0)] + list(product(range(arms), range(1, length + 1)))
    labels = [(b, a, i) for b in range(layers) for a, i in tree]
    index = {v: i for i, v in enumerate(labels)}
    adj = [set() for _ in labels]

    def link(v, w):
        u, t = index[v], index[w]
        adj[u].add(t)
        adj[t].add(u)

    for b in range(layers):
        for a, i in tree[1:]:
            link((b, a, i), (b, a, i - 1) if i > 1 else (b, -1, 0))
    for u, v in edges:
        for a, i in tree:
            link((u, a, i), (v, a, i))

    def bfs(start):
        dist = [-1] * len(labels)
        dist[start] = 0
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if dist[w] == -1:
                    dist[w] = dist[v] + 1
                    queue.append(w)
        require(-1 not in dist, "disconnected")
        return dist

    distances = [bfs(i) for i in range(len(adj))]
    for u, (b, a, i) in enumerate(labels):
        for v, (c, d, j) in enumerate(labels):
            height = distances[index[(b, -1, 0)]][index[(c, -1, 0)]]
            require(distances[u][v] == height + (abs(i - j) if a == d else i + j),
                    ("distance", labels[u], labels[v]))
    return labels, index, distances


def exact_one():
    """Canonical colour labels (restricted growth strings) quotient colour permutations."""
    labels, index, ds = grid(1)
    known = [0, 1, 1, 1, 1, 1, 0, 0, 2, 3]
    require(labels[0] == (0, -1, 0) and index[1, 3, 1] == 9, "label order")
    counts = Counter()
    edges = set()
    for a, b, c, d in permutations(range(10), 4):
        if ds[a][b] == ds[b][c] == ds[c][d]:
            counts[ds[a][b]] += 1
            edges.add(tuple(sorted((a, b, c, d))))
            require(len({known[a], known[b], known[c], known[d]}) < 4, "published colouring")
    require(counts == {1: 104, 2: 240, 3: 96}, counts)
    ending = [[] for _ in range(10)]
    for a, b, c, d in sorted(edges):
        ending[d].append((a, b, c))
    valid = Counter()
    witnesses = {}
    f = []

    def recurse(m):
        i = len(f)
        if i == len(labels):
            valid[m] += 1
            witnesses.setdefault(m, tuple(f))
            return
        for col in range(m + 1):
            if any(len({f[a], f[b], f[c], col}) == 4 for a, b, c in ending[i]):
                continue
            f.append(col)
            recurse(max(m, col + 1))
            f.pop()

    recurse(0)
    print(f"L=1: 5040 ordered tuples, APs by distance {dict(sorted(counts.items()))}; "
          f"{len(edges)} different four-sets. Published exact 4-colouring verified.")
    print(f"L=1: all non-rainbow partitions by colour count {dict(sorted(valid.items()))}; "
          f"a_1={max(valid)+1}. Example {witnesses[max(valid)]}.")


def clean(s):
    return all(x + y != 2 * z and x + 2 * y != 3 * z for x, y, z in permutations(s, 3))


def check_selected(ds, special):
    """Each marked vertex has a private colour. All others share a single colour."""
    require(len(special) == len(set(special)) < len(ds), special)
    marked = set(special)
    rest = sorted(set(range(len(ds))) - marked)
    total = 0
    rainbow = 0
    for k in (3, 4):
        for group in combinations(special, k):
            for extra in combinations(rest, 4 - k):
                for a, b, c, d in permutations(group + extra):
                    total += 1
                    if ds[a][b] == ds[b][c] == ds[c][d]:
                        rainbow += 1
    require(total == 24 * (comb(len(special), 4) + len(rest)*comb(len(special), 3)), total)
    return total, rainbow


def binary(n):
    return sorted(sum(b * 4**i for i, b in enumerate(bits)) for bits in product((0, 1), repeat=n))


def finite_examples():
    layer = {sum(d * 5**i for i, d in enumerate(x))
             for x in product(range(3), repeat=3) if sum(d*d for d in x) == 5}
    require({11, 27, 35} <= layer and 19 not in layer and 11+2*35 == 3*27, layer)
    print(f"Base 5, squared norm 5: {sorted(layer)} contains 11, 27, 35 from 11, 19, 27, 35.")
    for n in range(1, 4):
        s = binary(n)
        positions = [3 * x + 1 for x in s]
        labels, index, ds = grid(4**n)
        require(len(s) == 2**n and max(positions) == 4**n and clean(s), n)
        total, count = check_selected(ds, [index[0, 0, i] for i in positions])
        require(count == 0, (n, count))
        print(f"L={4**n}: {len(labels)} vertices, depths {positions}, "
              f"{len(s)+1} colours, {total} candidate ordered tuples, {count} rainbow APs.")
    # Negative control. The clean triple (1,2,5) has gaps 1 and 3.
    # Without the modulus restriction some clean triples fail in the product.
    _, idx, ds = grid(10)
    for s in combinations(range(1, 11), 3):
        if not clean(s):
            continue
        _, count = check_selected(ds, [idx[0, 0, i] for i in s])
        if count:
            require(s == (1, 2, 5) and count == 2, (s, count))
            path = [idx[b, 0, i] for i, b in [(2, 0), (5, 0), (3, 1), (1, 0)]]
            require([ds[a][b] for a, b in zip(path, path[1:])] == [3]*3, path)
            print(f"Negative control: unscaled clean triple {s} gives {count} rainbow APs.")
            break
    else:
        raise AssertionError("no negative control detected")
    for name, m, edges, D in (
            ("path P3", 3, [(0, 1), (1, 2)], 2),
            ("cycle C5", 5, [(i, (i+1) % 5) for i in range(5)], 2),
            ("complete K4", 4, list(combinations(range(4), 2)), 1)):
        positions = [1+(2*D+1)*x for x in binary(2)]
        labels, idx, ds = grid(max(positions), arms=3, layers=m, edges=edges)
        total, count = check_selected(ds, [idx[0, 0, i] for i in positions])
        require(not count, name)
        print(f"3 arms x {name}: {len(labels)} vertices, {total} candidates, 0 rainbow APs.")


if __name__ == "__main__":
    exact_one()
    finite_examples()
