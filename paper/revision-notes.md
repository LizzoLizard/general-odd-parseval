# Notes for the author and referee

The rewrite is based on the v3.0.0 preprint and Lean release, commit `a3affa1ad0612b62098fc56dbe8e942356ab0c18`. The formal proof from that release is included in `lean/`. The rewritten paper uses the title *The Balanced Parseval Bound and Zero-Free Walsh Spectra in Odd Dimensions*.

## Section correspondence

| Rewritten manuscript | Original v3 manuscript |
| --- | --- |
| §1. Introduction and Theorem 1.1 | Original §1 and the two infinite-family theorems of §4 |
| §2. Walsh spectra and the Parseval bound | Original §1 and the Walsh translation lemma of §5 |
| §3. Finite differences and the loss of spectral energy | Original §2 and the successive divisibility estimates of §3 |
| §4. Two exclusion tests | The three results of original §3, including the unrestricted residue conclusion and both balanced tests |
| §5. Infinitely many dimensions | Original §4 |
| §6. Exact reach of the two tests | Normalized inequalities, digit criteria, peak limitation and zero-free conclusions of original §5 |
| §7. Counting and examples | Counting and coverage data of original §5 and the eleven examples of original §6 |
| Appendix A. Formalization and reproducibility | Original §6 and companion repository |

## Proof dependencies

| Conclusion | Mathematical inputs |
| --- | --- |
| Balanced Parseval bound | Character orthogonality, uniform divisibility by four and the zero coefficient at the origin |
| Energy bound for successive residues | Walsh difference divisibility and the Reed–Muller minimum-weight bound |
| Full-spectrum test | Energy bound and Parseval, starting with balance or the exclusion of odd weight |
| Hyperplane test | Support-vector congruence modulo eight, the inherited differences on a hyperplane and Parseval |
| Infinite-family theorem | Infinitely many binary transitions `01` in √2, the square gap modulo 32 and the full-spectrum test |
| Exact coverage and rigidity | The two energy inequalities, their arithmetic criteria and peak limitation, and translation of Walsh zeros |
| Quantitative coverage | Exact digit criterion and the binary count of terms in a square |

## Corrections and scope

- The printed difference lemma in original §2 omitted the condition `j + 1 ≤ n` on the number of differences. The released Lean lemma has that condition. At order `j = n`, the constant-zero Boolean function and the coordinate directions give a difference of magnitude `2^n`, so the printed stronger statement fails. Every use in the argument is within the corrected range, including the order-`n−1` differences taken along the hyperplane.
- The exact digit criterion classifies the reach of the two stated tests. Attainability in an uncovered dimension is a separate question. The three-bit table marks both tests when their applicability overlaps.
- The integer entries in the lower-bound column round the analytical bound up, since the quantity being bounded is an integer. The speculative density `5/8` follows if the two relevant blocks have their expected frequencies. Base-two normality is a sufficient condition for those frequencies.
- The quantitative lower bound is proved in prose. Finite counts come from exact integer computations of the digit criterion. The core exclusions and digit criteria are checked by the released Lean companion.

## Replay

Compile the manuscript from the repository root with `tectonic paper/paper.tex`. To replay the companion proof and the exact coverage count, run

```sh
./verify.sh
python3 analysis/v3_checks.py 10000
```

Lean 4.15.0 and Python 3 are required for the replay. The 24 comparator statements and their axiom checks passed. The exact-integer script reproduced coverage through dimension 20,001, including 5,030 dimensions covered by the full-spectrum test and 1,219 covered by the hyperplane test alone. The archived paper license is CC BY 4.0 and the companion code carries its MIT license.

[v3.0.0 archive](https://doi.org/10.5281/zenodo.24658042) · [Tagged source](https://github.com/LizzoLizard/general-odd-parseval/tree/v3.0.0)
