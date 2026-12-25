# Quality pass (Tau Ceti filters), first half

One pass (2026-12-25) by an agent that had not written the proofs, on `Basic`, `Profile`, `Concentration`, `Entropy`, `Main`, `PolySpaceInner`, `Operators`, `Localization` and `Riesz/{Polarization,Main,Spheres,Compactness}`. The other modules are not covered here. `Defs.lean` was not edited.

## Mechanical checks
* `scripts/lbuild ConcStab ConcStabSolution ConcStabChallenge`: success, no warning in `ConcStab/` (the challenge file has its `sorry`s).
* `#lint in ConcStab` (14 linters): one report, `asymmetry_le_disc_infty` in `Asymmetry.lean`, which is not one of these files. With the branch `quality/qb` merged on trial: no report.
* Trial merge with `quality/qb` (then aborted): no conflict, `scripts/lbuild ConcStab` succeeds.
* `python3 scripts/check_statements.py formalized .`: OK.
* Axioms of the 1287 theorems of `ConcStab`: `propext`, `Classical.choice`, `Quot.sound`.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in these files. No line above 100 characters.
* `scripts/check_binders.py ConcStab`: the two reports in these files (`integral_four_reflect`, `integral_two_reflect`) are integrals of a whole sum, as intended.
* `scripts/check_constants.sh` was not run (it calls `lake` directly).

## 1. Library duplicates: changed
* `finrank_polySpace`: `Polynomial.degreeLT_succ_eq_degreeLE` and `degreeLTEquiv`.
* The points of the sphere are null: `MeasureTheory.Measure.toSphere_singleton` (Tau Ceti).
* The area of the caps is continuous in the radius: `continuous_measure_ball_of_measure_sphere_eq_zero` (Tau Ceti), instead of the continuity from below and from above by sequences.
* `chordalMeasure.map sphereOfComplex = normSphereMeasure 2`: `AnalysisToolkit.map_sphereOfComplex_eq_normSphereMeasure`.
* `1 / N ≤ 1`: `Nat.cast_inv_le_one`. Bounds of continuous functions on the sphere: `Continuous.bounded_above_of_compact_support`.

## 2. Project duplicates: changed
* `Basic` now has: `natDegree_reprKernel_le`, `polyNorm_eq_one_of_polyInner_self`, `polyNorm_C_mul` (was in `Concentration`), `polyNorm_one_eq_one`, `integrable_famDensity_of_natDegree_le`, `antitone_famSuperlevel`, `continuous_chordalDist_zero_sq`, `chordalMeasure_real_mem_Ioo`, `volume_absolutelyContinuous_chordalMeasure`.
* `Profile`: `continuous_modelSuperlevel`, `one_div_natCast_pos`, `one_sub_div_le_modelSuperlevel`, `IsProfile.integral_sub_modelSuperlevel`, `IsProfile.integral_modelSuperlevel_sub_nonneg`, `IsProfile.sq_div_le_integral_sub` (the tail bound, proved in `Profile` and in `Concentration`).
* `PolySpaceInner`: the calculus of `polyInner` on `𝒫_N` (was private in `Operators`, and repeated inline), Parseval, `IsOrthoBasis.polyNorm_sq_eq_sum`, `IsOrthoBasis.polyNorm_eq_one`, `schattenNorm_nonneg`; the orthonormal basis of the two proofs `sum_eq`, `trace_eq` is built once.
* `Riesz`: `integrable_pairing` also in `Polarization`; `antitone_comp_max_zero` (three copies); `setOf_lt_indicator_one` (three copies); `measurable_and_bounded_of_anti` and `measurable_of_ofReal`.

## 3. Imports and helpers: changed
Each import was removed in turn and the file elaborated: the two Mathlib imports of `PolySpaceInner`, `ConcStab.Defs` in `Riesz/Polarization` (now imported by `Riesz/Main`), two imports of `Riesz/Spheres` and one of `Riesz/Compactness` are gone. No helper is unused; the linter of unused arguments reports nothing in these files. It was not checked systematically whether hypotheses can be weakened.

## 4. Proofs: changed
14 declarations had more than 60 lines (the longest 99); none has now:
`exists_gap` (72), `exists_le_rightMass` (79), `IsEntropyFunction.integral_comp_eq` (93), `le_integral_mul_of_crossing` (99), `IsEntropyFunction.exists_one_sub_famSup_le` (85), `IsLocalizationOp.exists_max` (73), `IsLocalizationOp.schattenNorm_two_sq` (63), `lintegral_kernel_le` (69), `schattenNorm_pure_sub` (73), `IsDensityOperator.schattenNorm_sub_le` (93), `IsProfile.rightMass_mul_le_of_le` (83), `IsProfile.rightMass_mul_le_of_lt` (73), `IsProfile.mul_rightMass_le` (86), `riesz_lipschitz` (76).

Detour removed: the two cases of Lemma 2.4 used the same mean inequality twice with their own setup; it is now `IsProfile.integral_invGap_mul_le`. The arguments are the same.

## 5. Names and docstrings: changed
Docstrings for the helpers that had none; `(★)` replaced by words; "rightSlope of `Φ`" repaired. Private names that did not say what they state were renamed. The equation numbers (1), (4), (5), (26), (27), (43), (44) were compared with the published PDF; (5) at `integral_sub_eq` is right.

Public names were not changed: the tag `formalized` contains the public helpers too.

## 6. Blueprint: changed
The implementation notes of A, C, E, G, K, L, M and H2 describe the final proofs. Notes on unused hypotheses that are gone and references to scratch files were removed. `check_names.py` on these documents and files only reports mathematical notation (`P_j`, `r_m`, …) and a Mathlib name in the H1 notes.

## Left
* `integral_comp_self` (`Riesz/Polarization`): `MeasurePreserving.integral_comp` needs a measurable embedding, this one does not.
* `lintegral_Ioi_indicator_lt` (`Riesz/Main`) is a copy with its provenance line.
* The private `polyNorm_one` of `Sharpness.lean` is `polyNorm_one_eq_one` of `Basic`; the public lemma has the longer name so that the two branches can be merged. After the merge the private one can go and the public one take its name.
* `famSup_single` is private in `Main` and in `Rigidity`.
* `Rigidity`, `Rigidity/LevelSets` and `Isoperimetry` prove `chordalMeasure.IsOpenPosMeasure` by hand: `volume_absolutelyContinuous_chordalMeasure.isOpenPosMeasure` gives it. One instance in a low module would be better.
* `lintegral_kernel_le` (`Localization`) can use `measurableSet_centredDisc` (`AsymmetryDiscs`) after moving it to `Basic`.
* Public names that could follow the conventions better, if the tag may move: `exists_radius`, `map_eq_iff_superlevel`, `normSphereMeasure_dist_eq` (`Riesz`).

## Candidates for the library
General lemmas; (p) marks private ones. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was checked by name and keyword only.

| Name | File | Statement |
|---|---|---|
| `volume_absolutelyContinuous_chordalMeasure` | `Basic` | the Lebesgue measure of `ℂ` is absolutely continuous with respect to `chordalMeasure` |
| `map_chordalDist_sq` (p) | `Basic` | the image of `chordalMeasure` by `chordalDist · 0 ²` is the uniform measure on `(0, 1)` (the library has the integral form) |
| `integral_min_eq` (p) | `Profile` | `∫₀¹ min (μ t) σ = ∫₀^σ μ⁻¹` for an antitone `μ ≥ 0` and its generalized inverse |
| `mean_le_of_monotoneOn` (p), `weighted_mean_le` (p) | `Profile` | comparison of the means of monotone functions on adjacent intervals, without and with a weight |
| `IsEntropyFunction.integral_comp_eq` | `Entropy` | layer cake for `Φ(u)`, `Φ` convex and not monotone, `u` in `[0, 1]` and integrable |
| `antitone_comp_max_zero` | `Riesz/Polarization` | an antitone function on `[0, ∞)`, extended by its value at `0`, is antitone |
| `measurePreserving_reflect`, `dist_le_dist_reflect`, `exists_reflect_eq` | `Riesz/Polarization` | reflections of the sphere |
| `isUnifLocDoublingMeasure_normSphereMeasure` (p) | `Riesz/Polarization` | the area of `𝕊^n`, `n ≥ 1`, is a doubling measure |
| `integral_le_integral_polarize` | `Riesz/Polarization` | two-point inequality for the Riesz functional |
| `normSphereMeasure_dist_eq` | `Riesz/Spheres` | the spheres of `𝕊^n`, `n ≥ 1`, are null |
| `map_eq_iff_superlevel` | `Riesz/Compactness` | two real functions on the sphere have the same law if and only if their superlevel sets have the same measure (the proof works on every probability space) |
| `exists_lipschitz_approx` (p) | `Riesz/Main` | indicators of measurable sets of the sphere are approximated in `L¹` by Lipschitz functions with values in `[0, 1]` |
| `exists_isSymmRearrangement`, `theorem7_1` | `Riesz/Main` | symmetric decreasing rearrangements on the sphere and the Riesz rearrangement inequality |
| `setOf_lt_indicator_one` | `Riesz/Main` | the superlevel sets of `S.indicator 1` with values in `ℝ≥0∞` |
