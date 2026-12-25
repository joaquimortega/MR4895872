# Formalization of García-Ferrero and Ortega-Cerdà, *Stability of the concentration inequality on polynomials* (2025)

A Lean 4 / Mathlib formalization of

> M. Á. García-Ferrero, J. Ortega-Cerdà, *Stability of the concentration inequality on polynomials*, Comm. Math. Phys. **406** (2025), Paper No. 112, 35 pp. [doi:10.1007/s00220-025-05292-8](https://doi.org/10.1007/s00220-025-05292-8). MR4895872.

The formalization was directed by one of the authors. The published PDF is the source; page and equation numbers are those of the PDF.

Among the polynomials of degree at most `N` with the norm of `L²` of the sphere, the reproducing kernels concentrate the most mass in a set of given measure, and the best sets are discs. The paper proves that a polynomial with almost optimal concentration is close to a reproducing kernel, and that the set is close to a disc. It gives similar results for generalized Wehrl entropies, for the Fock space and for operators.

## What is proved

All the numbered results of the paper: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `ConcStab`.

| Paper | Lean | File |
|---|---|---|
| (1), the concentration inequality | `concentration_le` | `Main.lean` |
| Theorem 1.1, Proposition 1.1, Theorem 1.2 | `theorem1_1`, `proposition1_1`, `theorem1_2` | `Main.lean` |
| Proposition 1.1 with a factor that passes to the limit | `proposition1_1_refined` | `Main.lean` |
| Lemmas 2.1 - 2.5 | `lemma2_1`, ..., `lemma2_5`, `lemma2_3_bound` | `Main.lean` |
| Lemma 3.1 | `kernelDist_sq` | `Concentration.lean` |
| Lemmas 4.1 - 4.4 | `lemma4_1`, ..., `lemma4_4` | `Fock/` |
| Corollaries 4.1, 4.2 (Fock space) | `corollary4_1`, `corollary4_1_asymmetry`, `corollary4_2` | `Fock/Main.lean` |
| Proposition 5.1 and the sharpness of the exponents | `proposition5_1`, `deficit_exponent_sharp`, `entropy_exponent_sharp`, `measure_factor_sharp`, `asymmetry_exponent_sharp` | `Sharpness.lean` |
| Theorems 6.1, 6.2 (operators) | `theorem6_1`, `theorem6_2` | `Operators.lean` |
| Theorem 7.1 (Riesz rearrangement on the sphere, quoted in the paper) | `theorem7_1` | `Riesz/Main.lean` |
| Section 7 (localization operators) | `IsLocalizationOp.opNorm_le`, `IsLocalizationOp.schattenNorm_two_le`, ... | `Localization.lean` |

Not formalized: the remark that Theorems 6.1 and 6.2 give analogues for operators in the Fock space.

## Statements

- The definitions are in [`ConcStab/Defs.lean`](ConcStab/Defs.lean).
- The sphere is the plane with the probability measure `chordalMeasure` (`m` in the paper). The chordal distance has maximum 1; the distance of the paper is `chordalDist / √π`.
- `N ≥ 1`; the paper takes `N ≥ 2`. (1), Theorem 1.1 and the first part of Corollary 4.1 hold for every set `Ω`, measurable or not (the integral over `Ω` is the integral for the restricted measure).
- The proofs are for finite families `P_1, ..., P_k` with `∑ ‖P_j‖² = 1`. One polynomial is the case `k = 1`, and density operators are the general case.
- The errors found in the paper are in [`NOTEBOOK.md`](NOTEBOOK.md). Corollary 4.1, second part, does not follow from Proposition 1.1 as printed; the refined form repairs it.

## Repository

| Path | Content |
|---|---|
| `ConcStab/` | the formalization |
| `Monotonicity/` | the part of the formalization of MR4929479 (monotonicity theorem on manifolds) that is used |
| `ConcStabChallenge.lean`, `ConcStabSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, departures and simplifications |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 104 main theorems. `ConcStabChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `ConcStab/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems of `ConcStab/` and `Monotonicity/` are `propext`, `Classical.choice` and `Quot.sound`.
- `ConcStab/` has 31 files and about 15900 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.4.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build ConcStab
```
