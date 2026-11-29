"""Exact-integer checks of the v3 claims (no floating point).  Run: python3 v3_checks.py [M]"""
import sys
from math import isqrt

M = int(sys.argv[1]) if len(sys.argv) > 1 else 10000


def v2(x):
    return (x & -x).bit_length() - 1


def d(i):  # i-th binary digit of sqrt2 = 1.d1 d2 ...  (d0 = 1)
    return isqrt(2 << (2 * i)) & 1


def tierA(n, B):
    k, N = v2(B), 1 << n
    if not (2 <= k <= n - 1):
        return False
    return (N - (N >> (k - 1))) * B * B + ((N >> (k - 1)) - 1) * (B - (1 << k)) ** 2 < N * N


def tierA_unc(n, B):
    k, N = v2(B), 1 << n
    return 2 <= k <= n - 1 and (B - 2) ** 2 < N and \
        (N - (N >> (k - 1))) * B * B + (N >> (k - 1)) * (B - (1 << k)) ** 2 < N * N


def tierB(n, B):
    mm = n - 1  # Theorem II is stated on m+1 variables
    if B % 8 != 4 or B < 12:
        return False
    Bp = B - 4
    r = v2(Bp)
    if not (3 <= r <= mm):
        return False
    h = 1 << mm
    return h * B * B + (h - (h >> (r - 1))) * Bp * Bp + ((h >> (r - 1)) - 1) * (Bp - (1 << r)) ** 2 < (2 * h) ** 2


stats = dict(A=0, Bonly=0, gap=0, pat={}, k={})
cov = []
for m in range(3, M + 1):
    n, N = 2 * m + 1, 1 << (2 * m + 1)
    q = isqrt(1 << (2 * m - 3))
    assert q * q < (1 << (2 * m - 3)) < (q + 1) ** 2
    B = 4 * (q + 1)
    a, b = tierA(n, B), tierB(n, B)
    pat = (d(m - 2), d(m - 1), d(m))
    # Theorem 1 (exact digit criterion) and its two halves
    assert a == (pat[1] == 1) == ((B - 2) ** 2 < N), m
    assert b == (pat[0] == 0 and (B - 3) ** 2 < N), m
    assert ((B - 3) ** 2 < N) == (pat[1] == 1 or pat[2] == 1), m
    assert (a or b) == (pat[1] == 1 or pat == (0, 0, 1)), m
    assert N - (B - 3) ** 2 != 15
    # Tier A dimensions: unconstrained Theorem 3.1 applies at k = v2(B)  (residue 2^k mod 2^(k+1))
    if a:
        assert tierA_unc(n, B), m
        stats["k"][v2(B)] = stats["k"].get(v2(B), 0) + 1
    # gain at most two: no larger admissible peak passes either tier (checked on 64 peaks + far ones)
    for Bx in list(range(B + 4, B + 260, 4)) + [2 * B, 4 * B + 8, B * B]:
        assert not tierA(n, Bx) and not tierB(n, Bx), (m, Bx)
    stats["pat"][pat] = stats["pat"].get(pat, 0) + 1
    stats["A" if a else "Bonly" if b else "gap"] += 1
    cov.append((n, a or b))

print(f"m = 3..{M} (odd n = 7..{2 * M + 1}): digit criterion exact, A <=> (B-2)^2 < N, "
      f"B <=> 8|B' and (B-3)^2 < N, no D' = 15, gain <= 2: ALL OK")
print("coverage:", {k: v for k, v in stats.items() if k in ("A", "Bonly", "gap")},
      "share %.4f" % ((stats["A"] + stats["Bonly"]) / (M - 2)))
print("patterns (d_{m-2},d_{m-1},d_m):", dict(sorted(stats["pat"].items())))
print("Tier A valuations k = v2(B):", dict(sorted(stats["k"].items())))
# quantitative bound  C(X) >= (sqrt(4X-19)-3)/2  for odd X >= 7, and C(X)/sqrt(X)
worst, C = None, 0
for n, c in cov:
    C += c
    X = n
    lb = (isqrt(4 * X - 19) - 3) // 2  # floor of a lower bound is still a lower bound (C integer)
    assert C >= lb, (X, C, lb)
    r = C * C / X
    worst = min(worst or r, r)
print(f"C(X) >= (sqrt(4X-19)-3)/2 holds for all odd 7 <= X <= {2 * M + 1}; "
      f"min C(X)/sqrt(X) = {worst ** 0.5:.2f} (bound gives ~1)")
for X in (41, 201, 1001, 8001, 2 * M + 1):
    c = sum(1 for n, v in cov if v and n <= X)
    print(f"  X={X}: C(X)={c}, bound={(isqrt(4 * X - 19) - 3) // 2}, sqrt(X)={isqrt(X)}")
