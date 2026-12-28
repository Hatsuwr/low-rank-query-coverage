"""Check the signed five-vertex test, averaging and cut thresholds exactly."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

V = range(5)
edges = list(combinations(V, 2))
table = [(0, 0, 1), (0, 0, 1), (1, 1, 0), (1, -1, 0),
         (-1, 1, 0), (-1, -1, 0), (0, 1, -1), (0, 0, 0)]


def local(mask):
    E = [edge for i, edge in enumerate(edges) if mask >> i & 1]
    A = [[0]*5 for _ in V]
    for i, j in E:
        A[i][j] = A[j][i] = 1
    # There are exactly 2^c binary labelings constant on edges.
    labels = sum(all(v[i] == v[j] for i, j in E) for v in product((0, 1), repeat=5))
    assert labels in (2, 4, 8, 16, 32)
    loss = 192-384//labels
    P = sum(set(a).isdisjoint(b) for a, b in combinations(E, 2))
    odd = sum(A[i][j] ^ A[j][k] ^ A[k][i] for i, j, k in combinations(V, 3))
    cut = all(A[i][j] == A[0][i] ^ A[0][j] for i, j in edges)
    assert cut == (odd == 0)

    R = 0
    grouped = Counter()
    for u, v, w, x, y in permutations(V):
        if A[u][w] or A[v][w]:
            continue
        f, h, k = table[4*A[u][x]+2*A[v][x]+A[w][x]]
        g, b, t = table[4*A[u][y]+2*A[v][y]+A[w][y]]
        term = 3*f*g+h*b+2*k*t if A[u][v] else 6*f*g
        grouped[min(u, v), max(u, v), w, term] += 1
        R += term
    assert all(count == 4 for count in grouped.values())
    slack = loss - (180-45*len(E)+15*P+R)
    assert (cut and slack == 0) or (not cut and slack >= 1)
    return slack, R, odd


stats = [local(mask) for mask in range(1024)]
hist = Counter(d for d, _, _ in stats)
assert hist[0] == 16 and hist[1] == 120

# Every graph of order six. Each 5-set is sampled with probability 1/6.
positions = {e: i for i, e in enumerate(combinations(range(6), 2))}
maps = [[positions[e] for e in combinations(S, 2)] for S in combinations(range(6), 5)]
for graph in range(1 << 15):
    terms = [stats[sum(((graph >> j) & 1) << i for i, j in enumerate(mapping))]
             for mapping in maps]
    assert sum(R for _, R, _ in terms) >= -6*720//(6-4)
    # Averaging odd-triple fractions over the six 5-sets gives sigma.
    assert 10*sum(d > 0 for d, _, _ in terms) >= sum(odd for _, _, odd in terms)


def poly(p):
    return 31*p**3-129*p*p+72*p-4


lo = F(62434891552876, 10**15)
hi = lo+F(1, 10**15)
assert poly(lo) < 0 < poly(hi) and poly(F(1, 2)) > 0
assert 2*F(62, 63)*F(1, 63) < lo  # ratio bound for s >= 6
grid = [F(i, 2048) for i in range(1, 1025)]+[lo, hi, F(2, 5)]
for p in grid:
    # Powers of the two roots of x^2 - x + p/2.
    powers = [2, 1]
    for j in range(2, 17):
        powers.append(powers[-1]-p*powers[-2]/2)
    b = [0, 0]+[(1-F(1, 2**(s-1)))*powers[s] for s in range(2, 17)]
    assert 192*b[5] == 180-450*p+225*p*p
    assert 128*(b[5]-b[6]) == poly(p)
    if p >= hi:
        assert b[5] >= b[6] and all(b[s] > b[s+1] for s in range(6, 16))
        if p <= F(2, 5):
            assert max(b) == max(b[3:6])
    else:
        assert b[6] > max(b[:6])
print("Five-vertex graphs", len(stats), "cuts", hist[0], "minimum noncut slack 1")
print("Six-vertex averages", 1 << 15, "exact density samples", len(grid))
