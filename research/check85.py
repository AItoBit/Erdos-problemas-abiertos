"""Erdős 85. Construct and check the lower bound f(48) >= 8.

The value was previously reported by Walters et al. (2026).
The generators here are obtained by a short inverse-closed search.
Only Python's standard library is needed.
"""
from itertools import combinations, product

G = list(product(range(24), range(2)))
I = (0, 0)


def mul(x, y):
    """C24 semidirect C2, whose involution acts by multiplication by 19."""
    a, b = x
    c, d = y
    return ((a + 19**b * c) % 24, (b + d) % 2)


def find():
    blocks = []
    for x in G:
        if x == I:
            continue
        y = next(t for t in G if mul(x, t) == I)
        if x <= y:
            blocks.append(sorted({x, y}))

    def search(gens, start):
        k = len(gens)
        if k > 7:
            return None
        if len({mul(x, y) for x in gens for y in gens} - {I}) != k * (k - 1):
            return None
        if k == 7:
            return gens
        for j in range(start, len(blocks)):
            result = search(gens + blocks[j], j + 1)
            if result:
                return result
        return None

    return search([], 0)


def check(gens):
    # Check the whole graph, independently of the search's pruning criterion.
    adj = {x: {mul(x, s) for s in gens} for x in G}
    assert len(adj) == 48
    assert all(x not in adj[x] and len(adj[x]) == 7 for x in G)
    assert all(x in adj[y] for x in G for y in adj[x])
    common = [len(adj[x] & adj[y]) for x, y in combinations(G, 2)]
    assert len(common) == 1128 and max(common) == 1
    print("Generators:", gens)
    print("Vertices:", len(G), "degree:", min(map(len, adj.values())))
    print("Pairs tested:", len(common), "maximum common neighbours:", max(common))
    print("Edges:", sum(map(len, adj.values())) // 2, "four-cycles: 0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked.")
    check(find())
