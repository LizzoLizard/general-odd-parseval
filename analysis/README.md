# Which odd dimensions do the cascade theorems cover?

Scripts: `coverage.py` (applies the exact hypotheses of `balanced_tierA_no_nl` and
`balanced_tierB_no_nl` at the balanced Parseval peak), `criterion.py` (checks the digit rule below).

## Sanity check
Covered odd n ≤ 41: 7, 9, 13, 17, 27, 29, 33, 35, 37, 39, 41, exactly the paper's 11 corollaries.
Not covered: 11, 15, 19, 21, 23, 25, 31.

## Coverage
| odd n up to | covered | share |
|---|---|---|
| 41 | 11 / 18 | 61.1% |
| 201 | 68 / 98 | 69.4% |
| 1001 | 319 / 498 | 64.1% |
| 2001 | 625 / 998 | 62.6% |
| 8001 | 2486 / 3998 | 62.2% |

No dimension gains more than 2 (a larger peak B never satisfies either energy inequality).

## Digit rule (checked for every m ≤ 4000, zero mismatches)
Write √2 = 1.b₁b₂b₃… in binary, so that q(m) = ⌊2^(m−2)√2⌋ ends in bit b_{m−2}. Then n = 2m + 1 is covered iff

- **Tier A:** b_{m−1} = 1 (the fractional part of 2^(m−2)√2 is ≥ 1/2), or
- **Tier B:** b_{m−2} b_{m−1} b_m = 001.

If the binary digits of √2 behave like random bits, the covered share tends to 1/2 + 1/8 = **5/8**,
matching the data. Proving that would need base-2 normality of √2, which is open, so
"infinitely many" is essentially the best unconditional statement this method can give.
Proving the digit rule itself (an asymptotic analysis of the two energy inequalities)
looks feasible and would turn the theorem into an exact, checkable description of which n are covered.

## Reproduce
```sh
cd analysis
python3 coverage.py 1000      # coverage table for odd n up to 2001
python3 criterion.py 4000     # digit rule, every odd n up to 8001
```
This analysis is computational and not part of the Lean formalization.

## Version 3: the digit rule is now a theorem

Version 3 proves the digit rule above (paper, Section 5; Lean: `exact_coverage`), shows that no
larger peak ever helps (`cascade_gain_at_most_two`), and gives the bound
C(X) ≥ (√(4X − 19) − 3)/2 on the number of covered odd n ≤ X (paper only).
`v3_checks.py` checks these statements in exact integer arithmetic for every odd n ≤ 20001:

```sh
python3 v3_checks.py 10000
```
