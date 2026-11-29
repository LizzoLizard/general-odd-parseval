#!/usr/bin/env python3
"""Which odd n = 2m+1 do Master Theorems I-B (Tier A) and II (Tier B) cover?

Mirrors the hypotheses of balanced_tierA_no_nl / balanced_tierB_no_nl exactly,
applied at the balanced Parseval peak B = 4(q(m)+1), q(m) = isqrt(2^(2m-3)).
Also tries larger admissible peaks B (gain > 2), since hd only needs 2^n - 2d <= B.
"""
import sys
from math import isqrt

def v2(x):
    return (x & -x).bit_length() - 1

def tierA(n, B):
    k = v2(B)
    if k < 2 or k + 1 > n: return False
    a = 2 ** (n - (k - 1))
    return (2**n - a) * B * B + (a - 1) * (B - 2**k) ** 2 < 2 ** (2 * n)

def tierB(n, B):          # n = m'+1, B = B'+4
    mp, Bp = n - 1, B - 4
    if Bp <= 0: return False
    r = v2(Bp)
    if r < 3 or r > mp: return False
    a = 2 ** (mp - (r - 1))
    return (2**mp * (Bp + 4) ** 2 + (2**mp - a) * Bp * Bp + (a - 1) * (Bp - 2**r) ** 2
            < 2 ** (2 * (mp + 1)))

def analyse(m, maxgain=4):
    n = 2 * m + 1
    q = isqrt(2 ** (2 * m - 3))
    peak = 4 * (q + 1)
    best, how = 0, ""
    # excluding nl = parsevalBalNL - 2(j)  <=>  using B = peak + 4j
    for j in range(maxgain):
        B = peak + 4 * j
        a, b = tierA(n, B), tierB(n, B)
        if a or b:
            best, how = j + 1, ("A" if a else "") + ("B" if b else "")
        else:
            break
    return n, best, how, q

if __name__ == "__main__":
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    rows = [analyse(m) for m in range(3, M + 1)]
    cov = [r for r in rows if r[1] > 0]
    print("covered n <= 41:", [r[0] for r in cov if r[0] <= 41])
    print("covered n <= 201:", [r[0] for r in cov if r[0] <= 201])
    for lim in [41, 101, 201, 501, 1001, 2001]:
        tot = [r for r in rows if r[0] <= lim]; c = [r for r in tot if r[1] > 0]
        a = sum('A' in r[2] for r in c); b = sum(r[2] == 'B' for r in c)
        g = sum(r[1] >= 2 for r in c)
        print(f"odd n in [7,{lim}]: {len(c)}/{len(tot)} covered ({100*len(c)/len(tot):.1f}%); "
              f"Tier A {a}, Tier B only {b}; gain >= 4: {g}")
