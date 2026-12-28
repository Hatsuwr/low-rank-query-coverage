"""Finite checks of the odd-cycle rule for joint service, k = r - 2.

The k columns have matched the diagonal. Only the m outside vertices remain.
Use unnormalized Gram matrices since scaling to trace one changes no test.
Gaussian integers and cross multiplication keep all arithmetic exact.
These examples exercise the recovery rule. They do not prove the minimax result.
"""
from itertools import combinations, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def edge(i, j):
    return (i, j) if i < j else (j, i)


def cycle_edges(w):
    return {edge(i, j) for i, j in zip(w, w[1:] + w[:1])}


def masks(m):
    """Compare an odd-cycle search to an independent two-color test."""
    V = range(m)
    E = list(combinations(V, 2))
    cycles = {frozenset(cycle_edges(w)) for n in range(3, m+1, 2)
              for w in permutations(V, n) if w[0] == min(w) and w[1] < w[-1]}
    cuts = []
    for tail in product(range(2), repeat=m-1):
        c = (0,) + tail
        cut = {(i, j) for i, j in E if c[i] != c[j]}
        # Two signed line assignments agreeing on all edges of this cut.
        a, b = next(pair for pair in E if pair not in cut)
        A = {(i, j): int(c[i] == c[j]) for i, j in E}
        B = {ij: x * (-1 if a in ij else 1) for ij, x in A.items()}
        assert A[a, b] != B[a, b] and all(A[ij] == B[ij] == 0 for ij in cut)
        cuts.append(cut)
    feasible = ambiguous = 0
    for e in range(len(E)+1):
        for subset in combinations(E, e):
            M = set(subset)
            odd = any(C <= M for C in cycles)
            bipartite = any(M <= cut for cut in cuts)
            assert odd != bipartite
            assert odd or e <= m*m//4
            if e >= 2*m-3:
                feasible += 1
                ambiguous += bipartite
    assert feasible == sum(comb(len(E), e) for e in range(2*m-3, len(E)+1))
    assert ambiguous == (10 if m == 6 else 0)
    print("Order", m, "masks", 2**len(E), "at feasible budgets", feasible,
          "of which bipartite", ambiguous)


Z = (0, 0)


def bar(z):
    return z[0], -z[1]


def mul(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def scale(a, z):
    return a*z[0], a*z[1]


def gram(rows):
    return [[add(*(mul(a, bar(b)) for a, b in zip(u, v))) for v in rows]
            for u in rows]


def serve(A, n, M):
    """The cycle runs from 0 through n-1 and back. M is the planned mask."""
    m = len(A)
    V = range(m)
    d = [A[i][i][0] for i in V]
    seen = {}

    def read(i, j):
        if i == j:
            return d[i], 0
        ij = edge(i, j)
        if ij not in seen:
            seen[ij] = A[ij[0]][ij[1]]
        return seen[ij] if i < j else bar(seen[ij])

    for t in range(1, n+1):
        if read(t-1, t % n) != Z:
            break
    else:
        match = all(read(i, j) == Z for i, j in sorted(M))
        assert seen.keys() <= M
        if match:
            assert seen.keys() == M
        return 0, "diagonal" if match else "abstain"

    if t == 1:
        x = [read(i, 0) for i in V]
        b = next((i for i in V if mul(x[i], bar(x[i]))[0] < d[i]*d[0]), None)
        if b is None:
            assert len(seen) == m-1
            return t, (d[0], [[mul(u, bar(v)) for v in x] for u in x])
        a = 0
        y = [read(i, b) for i in V]
    else:
        # Both stars use the last two path vertices. Opposite-parity
        # entries are inferred to be zero only after the norm checks below.
        a, b = t-2, t-1
        x = [read(i, a) if i >= t or (i-a) % 2 == 0 else Z for i in V]
        y = [read(i, b) if i >= t or (i-b) % 2 == 0 else Z for i in V]
    c = read(a, b)
    assert len(seen) == 2*m-3 <= len(M)
    det = d[a]*d[b] - mul(c, bar(c))[0]
    assert det > 0
    # Multiply the two columns by the adjugate of the pivot block.
    u = [add(scale(d[b], p), scale(-1, mul(bar(c), q))) for p, q in zip(x, y)]
    v = [add(scale(d[a], q), scale(-1, mul(c, p))) for p, q in zip(x, y)]
    B = [[add(mul(u[i], bar(x[j])), mul(v[i], bar(y[j]))) for j in V] for i in V]
    if any(B[i][i] != (det*d[i], 0) for i in V):
        return t, "abstain"
    return t, (det, B)


def exact(A, n, M):
    t, (den, B) = serve(A, n, M)
    assert B == [[scale(den, x) for x in row] for row in A]
    return t


def exercise(m, n, M):
    assert n % 2 and cycle_edges(tuple(range(n))) <= M and len(M) == 2*m-3
    phases = [(1, 0), (0, 2), (-3, 0), (0, -4)]
    for t in range(1, n+1):
        rows = [(phases[i % 4], Z, Z) if i % 2 == 0 else (Z, phases[i % 4], Z)
                for i in range(m)]
        for i in range(t, m):
            rows[i] = ((i, 1), (-1, i+1), Z)
        assert exact(gram(rows), n, M) == t
        # A higher-rank impostor preserves all cycle replies up to mismatch.
        # Test both a failed parity star and a failed outside projection.
        for j in ({0} if t >= 3 else set()) | ({m-1} if t < m else set()):
            bad = rows.copy()
            bad[j] = rows[j][:2] + ((1, 1),)
            assert serve(gram(bad), n, M) == (t, "abstain")
    D = [[(int(i == j), 0) for j in range(m)] for i in range(m)]
    assert serve(D, n, M) == (0, "diagonal")
    for ij in set(combinations(range(m), 2)) - cycle_edges(tuple(range(n))):
        i, j = ij
        D[i][j] = D[j][i] = (1, 0)
        assert serve(D, n, M) == (0, "abstain" if ij in M else "diagonal")
        D[i][j] = D[j][i] = Z


signed = 0
axes = [((1, 0), Z), ((-1, 0), Z), (Z, (1, 0)), (Z, (-1, 0))]
for m in range(3, 7):
    masks(m)
    for n in range(3, m+1, 2):
        M = cycle_edges(tuple(range(n)))
        M.update(sorted(set(combinations(range(m), 2)) - M)[:2*m-3-n])
        exercise(m, n, M)
        for tail in product(axes, repeat=m-1):
            exact(gram((axes[0],) + tail), n, M)
            signed += 1
print("Exact recoveries on signed assignments", signed)

# Replace two consecutive vertices of an odd cycle by independent sets.
# For n=5 this is the subdivision of one edge of K_{3,4}.
for n in range(5, 16, 2):
    labels = list(range(n)) + [0, 0] + [1]*((n-3)//2)
    m = len(labels)
    M = {(i, j) for i, j in combinations(range(m), 2)
         if (labels[i]-labels[j]) % n in (1, n-1)}
    assert all(not set(combinations(S, 2)) <= M for S in combinations(range(m), 3))
    exercise(m, n, M)
    print("Triangle-free order", m, "pairs", len(M), "mismatch positions", n)
