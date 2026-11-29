# Unconditional Infinite Families of Odd Dimensions Beating the Balanced Parseval Bound and Forcing Zero-Free Walsh Spectra

[![lean](https://github.com/LizzoLizard/general-odd-parseval/actions/workflows/lean.yml/badge.svg)](https://github.com/LizzoLizard/general-odd-parseval/actions/workflows/lean.yml)
![Lean 4.15.0](https://img.shields.io/badge/Lean-4.15.0-blue)
![no sorry](https://img.shields.io/badge/sorry-0-brightgreen)
[![License: MIT](https://img.shields.io/badge/code-MIT-green)](LICENSE)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24656329-blue)](https://doi.org/10.5281/zenodo.24656329)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey)](paper/LICENSE)

Project page: https://lizzolizard.github.io/general-odd-parseval/

**Author:** Daniel Ayomide Shittu, Rowan University (`ologicstudy@gmail.com`)  
**Archive:** https://doi.org/10.5281/zenodo.24656329 (all versions; v1.0.0: 10.5281/zenodo.24656330, v2.0.0: 10.5281/zenodo.24656965)  
**Formal verification:** standalone Lean 4.15.0, no Mathlib, no imports in the proof file, no `sorry`,
no `native_decide`, no `set_option`, no custom axioms.

## Contents

| Path | What it is |
|---|---|
| `paper/paper.tex`, `paper/paper.pdf` | The preprint (CC BY 4.0, see `paper/LICENSE`). |
| `lean/GeneralOddParseval.lean` | The proof (2,423 lines, 17 public theorems). |
| `lean/ChallengeDefs.lean` | The definitions used in the statements: Boolean vectors, Hamming distance, affine functions, balanced, nonlinearity, Walsh transform, `sqrtStep`, the balanced Parseval ceiling. No imports. |
| `lean/Challenge.lean` | The 17 statements, each with `sorry`. Together with `ChallengeDefs.lean` this is everything a reader has to trust. |
| `lean/Solution.lean` | Proofs of those 17 statements, taken from `GeneralOddParseval.lean`. It first shows the two files' definitions agree. |
| `lean/config.json`, `lean/check_comparator.sh` | The comparator check: Solution must prove exactly the statements of Challenge. |
| `lean/SHA256SUMS` | Checksums of the Lean files. |
| `formalization.yaml` | Machine-readable summary of what is formalized ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format). |
| `verify.sh` | Runs every check below. |
| `lakefile.toml`, `lean-toolchain` | Lake configuration; Lean v4.15.0. |
| `analysis/` | Which odd dimensions the cascade theorems cover (computational; see below). |
| `docs/` | The project page (GitHub Pages). |
| `.github/workflows/lean.yml` | GitHub Actions: validates `formalization.yaml` and runs `./verify.sh` on every push. |

## What is proved

1. Discrete Walsh difference divisibility (`diffs_walshBool_dvd`) and Reed–Muller minimum distance (`rm_min_distance`).
2. Master Theorem I-A (`unconstrained_exact_residue`): unconstrained 2-adic Walsh rigidity, forcing
   zero-free spectra W_F(a) ≡ 2^k (mod 2^(k+1)).
3. Master Theorem I-B (`balanced_tierA_no_nl`): balanced Tier-A 2-adic Reed–Muller cascade for any
   valuation k = v_2(B) ≥ 2.
4. Master Theorem II (`balanced_tierB_no_nl`): balanced Tier-B hyperplane descent for B ≡ 4 (mod 8).
5. Infinite family 1 (`infinitely_many_odd_beat_balanced_parseval`): infinitely many odd dimensions
   n = 2m + 1 with nl_bal(n) ≤ parsevalBalNL(m) − 2.
6. Infinite family 2 (`infinitely_many_odd_unconstrained_zero_free`): infinitely many odd dimensions in
   which every function (balanced or not) reaching parsevalBalNL(m) has W_F(a) ≡ 4 (mod 8) everywhere.
7. Eleven explicit corollaries: n ∈ {7, 9, 13, 17, 27, 29, 33, 35, 37, 39, 41}.

The main statement, from `lean/Challenge.lean`:

```lean
theorem infinitely_many_odd_beat_balanced_parseval (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ¬ ∃ F : Vec (2 * m + 1) → Bool,
          isBalanced (2 * m + 1) F ∧ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m)
```

## Which odd dimensions are covered?

Applying the two cascade theorems directly at the balanced Parseval peak covers more than the
infinite families. Checking their exact hypotheses for every odd n from 7 to 8001 (`analysis/`) gives:

- **Coverage:** 2,486 of 3,998 odd n (62.2%). Up to 41 the covered n are exactly the eleven listed above;
  11, 15, 19, 21, 23, 25 and 31 are not covered. No dimension gains more than 2.
- **Digit rule:** writing b_j for the last bit of ⌊2^(j−2)√2⌋, n = 2m + 1 is covered exactly when
  b_{m+1} = 1 (Tier A) or (b_m, b_{m+1}, b_{m+2}) = (0, 0, 1) (Tier B). No exceptions up to n = 8001.
- **Density:** if the binary digits of √2 behave like random bits, the share tends to 1/2 + 1/8 = 5/8.
  Proving that would need base-2 normality of √2, which is open, so "infinitely many" is essentially
  the best unconditional statement this method can give.

This part is computational and not formalized in Lean.

## Relation to earlier results

Two of the eleven explicit cases are already known, and the Lean proofs reprove them:

- **n = 7:** nl ≤ 56 holds for every 7-variable function, since the covering radius of RM(1,7) is 56
  (Mykkeltveit, *IEEE Trans. Inf. Theory* 26 (1980) 359–362).
- **n = 9:** the bound nl_bal(9) ≤ 242 follows from the covering radius of RM(1,9) being 242
  (arXiv:2610.17871, arXiv:2611.00890), and is superseded by the author's exact result
  nl_bal(9) = 240 (https://doi.org/10.5281/zenodo.24447815).

The new contributions are the two infinite-family theorems, the general cascade theorems, and the
explicit cases n = 13, 17, 27, 29, 33, 35, 37, 39 and 41.

## Checking the proof

You need Lean 4.15.0 (for example `elan toolchain install leanprover/lean4:v4.15.0`) and `python3`.
Then run

```sh
./verify.sh
```

It stops at the first failure. It:

1. checks that `lean --version` is 4.15.0;
2. checks the SHA-256 sums of the Lean files;
3. checks that none of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`,
   `extern`, `set_option` or `opaque` appears outside comments in the definition and proof files;
4. compiles the four Lean files;
5. runs the comparator check: for each of the 17 theorems, the statement in Solution must be
   identical to the one in Challenge, every definition it uses must be identical, and the proof
   may use only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`;
6. prints the axioms of the 17 theorems in the proof file and checks they are within those three.

With Lake you can also run `lake build` and then `lean/check_comparator.sh`.

## Acknowledgements

Huge thanks to Gemini Neon (Google), which helped enormously with the formalization and contributed
ideas, while I did the reasoning. Claude Opus 5.5 (Anthropic) created `ChallengeDefs.lean`,
`Challenge.lean` and `Solution.lean`, together with the comparator and verification scripts.

## License

Paper (`paper/`): CC BY 4.0, see `paper/LICENSE`. Code (Lean files and scripts): MIT, see `LICENSE`.

## Citation

```bibtex
@misc{shittu2026oddparseval,
  author = {Shittu, Daniel Ayomide},
  title  = {Unconditional Infinite Families of Odd Dimensions Beating the Balanced {P}arseval Bound and Forcing Zero-Free {W}alsh Spectra},
  year   = {2026},
  doi    = {10.5281/zenodo.24656329},
  note   = {Preprint. Paper and Lean 4 proof}
}
```
