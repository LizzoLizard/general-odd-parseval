"""Usage: python3 criterion.py 4000

Check: with sqrt2 = 1.b1 b2 b3 ... in binary, odd n = 2m+1 is covered iff
   b_{m-1} = 1                         (Tier A), or
   b_{m-2} b_{m-1} b_m = 0 0 1         (Tier B only)."""
import sys
from math import isqrt
from coverage import tierA, tierB
M = int(sys.argv[1]); bad = 0; cov = 0
for m in range(3, M + 1):
    n = 2*m+1; q = isqrt(2**(2*m-3)); B = 4*(q+1)
    b = lambda j: isqrt(2**(2*j+1)) & 1         # b_j: j-th binary digit of sqrt2 after the point
    pred = b(m-1) == 1 or (b(m-2), b(m-1), b(m)) == (0, 0, 1)
    actual = tierA(n, B) or tierB(n, B)
    cov += actual
    if pred != actual: bad += 1; print("mismatch m =", m)
print(f"m in [3,{M}]: criterion mismatches = {bad}; covered {cov}/{M-2} = {cov/(M-2):.4f} (5/8 = 0.625)")
