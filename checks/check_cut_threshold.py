"""Auxiliary arithmetic for the large-order bound with N >= 32768.

Run with python -I -B -S check_cut_threshold.py. For the proof at
all admissible orders see finite_cut.py and Section 5.7 of the manuscript.
"""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions to run this check.")

N = 2**15
L = 16
half = Q(1, 2)
assert 2**(L - 1) == N
# At this endpoint L^2/N and L*(L-1)^2/N are decreasing.
# The logarithmic derivatives with respect to log N are negative
# since 1/log 2 <= 2 and L increases thereafter.
assert 2 * (Q(1, L) + Q(2, L - 1)) < 1

# Locate the largest active test using the previous split.
assert Q(N - 4, 16 * (N - 1)) >= Q(1, 17)
B = Q(1, 17) / (1 + Q(4, 3))
prev = Q(2, 3) * B
assert B == Q(3, 119) > Q(1, 40)
assert prev == Q(2, 119)
assert half**7 / prev == Q(119, 256) < half
assert Q(2, 3) * (Q(15, 16)*(1 - Q(35, N)) - Q(1, 8)) > half
assert 1 + Q(2*N, 3) <= N
assert 1/prev < 60 and 60*L**2 < N
print("Localization checks passed at N =", N, "and L =", L)

# Retain more of the high-degree cut estimate for s >= 8.
def upper_f(z, terms):
    low = 1 - z
    t = Q(47, 100)
    r = t/low + Q(1, 32)/(low*t) + Q(4, 32)/(2*low**2)
    assert r < 1
    return Q(6, 63) + Q(57, 63)*r + terms*z/(2*Q(63, 64)*low)

z = Q("0.016")
assert 7*6*half == 21
assert upper_f(z, 21) < Q("0.83")
assert upper_f(Q("0.035"), 30) < Q("1.22")
x = z * half
assert 6*x == Q("0.048")
assert 1 - 6*x - x**7/(1-x) > Q("0.95")
assert Q("0.95") - Q("0.83") > Q("0.10")
assert Q("0.95") - Q("0.1")**6 > Q("0.10")
assert (Q("1.470") - Q("1.22"))/2 >= Q("0.125")
assert Q("1.470") - 1/Q("0.79") > Q("0.20")
assert 1 + 1/(1-Q("0.0323")-Q("0.073")) <= Q("2.12")
assert max(4*Q("0.073"), 5*Q("0.035")) == Q("0.292")
assert 6*half*Q("0.035") == Q("0.105")
assert Q("0.004")*Q(31, 32)*Q("0.708") / Q("2.12") > Q(1, 800)
assert Q("0.05")*Q(31, 32)*Q("0.895") / Q("2.12") > Q(1, 50)
print("High-degree cut constants passed")

# The d=3 case forces a maximizing test s >= 8.
assert Q(127, 128)*(1-Q(24, N)) > Q(63, 64)+Q(7, N)**3
complement = Q(7**4, N**2)
assert complement < Q("0.000003")
c = [Q(1, 56), Q(1, 960), Q(1, 640), Q(6, 800), Q(7, 800)]
E = [Q(v, 100000) for v in (14, 54, 148, 332, 652)]
for s, penalty, error in zip(range(3, 8), c, E):
    x = Q(1, 2**(s-1)-1)
    m = (1-x)*N
    if s <= 5:
        A = 1 + 1/(half-x)
        assert 1/([8, 240, 192][s-3]*A) >= penalty
    else:
        assert Q(s, 800) == penalty
    count = comb(s, 2)
    assert count*(count-1)/(2*m) <= error
    assert penalty - error > Q("0.00008")
    assert 4*Q(1, 40)*(penalty - error) > complement
    print("s =", s, "m/N >=", m/N, "penalty >=", penalty, "collision cost <=", error)

# The estimates 1/(2^(s-1)-1) and s/(2^(s-1)-1) decrease.
assert 1-Q(1, 127) >= Q(29, 30)
assert 1-Q(8, 127) >= Q(4, 5)
assert Q(30*L*(L-1)**2, 8*29*N) < Q("0.015")
assert Q(L**2, N) < Q("0.008")
assert 4*Q("0.8")*(Q(1, 50)-Q("0.015")) == Q("0.016") > Q("0.008")
print("Checks for s >= 8 passed")

# Empty graph with k=2, giving the first interval of the bracket.
assert Q(6, 7)*(Q(31, 32)*(1-Q(12, N))-Q(1, 4)) > Q("0.6")
assert half / Q("0.6") == Q(5, 6)
assert 1+3*N <= 4*N and Q(L+2, N)/Q("0.6") < Q(1, 3)
assert 1+Q(3*N, 4) <= N
print("Adjacent bracket checks passed")
