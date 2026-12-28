"""Finite joint-service examples. Use Python 3 with assertions enabled.

N=5, target rank and output cap 2, tolerance 0, diagonal response rate 1.
Multiply all matrices by 5 so that their diagonal is one. This scales both
sides of the error test equally. The examples do not prove the general result.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions")

V = range(5)
pairs = list(combinations(V, 2))
tapes = list(permutations(V, 2))


def matrix(entry):
    return tuple(tuple(F(entry(i, j)) for j in V) for i in V)


def gram(rows):
    return matrix(lambda i, j: sum(x*y for x, y in zip(rows[i], rows[j])))


D = matrix(lambda i, j: i == j)
B = matrix(lambda i, j: i == j and i < 2)  # Error 3 on D, equal to its tail.


def serve(A, c, h, k):
    """Read a pivot and a residual star. Return the answer and exposed pairs."""
    # On D the two centers are c and h. On a mismatch the second may change.
    observed = set()
    columns = entries = 0

    def read(i, js):
        nonlocal columns, entries
        if columns < k:
            columns += 1
            js = V
        else:
            entries += sum(j != i for j in js)
        observed.update(tuple(sorted((i, j))) for j in js if i != j)
        return {j: A[i][j] if i != j else F(1) for j in js}

    x = read(c, V)
    d = [1 - x[j]**2 for j in V]  # Residual diagonal after pivoting on c.
    live = [j for j in V if d[j] > 0]
    if not live:
        answer = matrix(lambda i, j: x[i]*x[j])
    else:
        p = h if h in live else live[0]
        y = read(p, live)
        if all(x[j] == 0 for j in V if j != c) and all(y[j] == 0 for j in y if j != p):
            answer = B
        else:
            z = [y[j] - x[p]*x[j] if j in live else F(0) for j in V]
            # Zero residual rows need no entries. Reject a failed star test.
            if all(z[j]**2 == d[p]*d[j] for j in live):
                answer = matrix(lambda i, j: x[i]*x[j] + z[i]*z[j]/d[p])
            else:
                answer = None
    assert columns <= k and entries <= (7, 3, 0)[k]
    return answer, observed


# Signed partitions into one or two classes. Symmetries let us fix row zero.
axes = ((1, 0), (-1, 0), (0, 1), (0, -1))
low = {gram(((1, 0),) + rows) for rows in product(axes, repeat=4)}
assert len(low) == 136

# A bipartite zero mask admits a rank-at-most-two signed partition completion.
# Flipping one sign in a nonsingleton class changes the matrix but no answer.
splits = [(0,) + rest for rest in product(range(2), repeat=4)]
ambiguous = 0
for bits in range(1 << len(pairs)):
    mask = [edge for t, edge in enumerate(pairs) if bits & (1 << t)]
    split = next((s for s in splits if all(s[i] != s[j] for i, j in mask)), None)
    compatible = {A for A in low if all(A[i][j] == 0 for i, j in mask)}
    assert bool(compatible) == (split is not None)
    if split is not None:
        a, b = next((i, j) for i, j in pairs if split[i] == split[j])
        P = matrix(lambda i, j: split[i] == split[j])
        Q = matrix(lambda i, j: -P[i][j] if (i == a) != (j == a) else P[i][j])
        assert P in compatible and Q in compatible and P[a][b] != Q[a][b]
        ambiguous += 1
assert ambiguous == 376
print("Zero masks checked", 1 << len(pairs), "with signed ambiguity", ambiguous)

# Add a rank-two Gram with nonorthogonal, nonparallel rows and repeated rays.
u, v = F(3, 5), F(4, 5)
low.add(gram(((1, 0), (u, v), (-v, u), (-1, 0), (0, 1))))
assert len(low) == 137
for k, e in enumerate((7, 3, 0)):
    for A in low:
        assert all(serve(A, c, h, k)[0] == A for c, h in tapes)
    misses = {edge: 0 for edge in pairs}
    for c, h in tapes:
        answer, mask = serve(D, c, h, k)
        assert answer == B
        assert mask == {edge for edge in pairs if c in edge or h in edge}
        for a, b in pairs:
            # Eigenvalues 3/2, 1, 1, 1, 1/2. Tail 5/2 < trace(A-B) = 3.
            A = matrix(lambda i, j: F(1, 2) if {i, j} == {a, b} else D[i][j])
            answer, _ = serve(A, c, h, k)
            assert answer == (B if (a, b) not in mask else None)
            misses[a, b] += answer == B
    rates = {F(count, len(tapes)) for count in misses.values()}
    assert rates == {F(3, 10)}
    print("Columns", k, "entries", e, "exact recoveries", len(low)*len(tapes),
          "failure on each one-pair example", next(iter(rates)))
