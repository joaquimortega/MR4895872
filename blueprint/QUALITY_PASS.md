# Quality pass (Tau Ceti filters)

One pass (2026-12-25) by two agents that had not written the proofs, each on half of the modules of `ConcStab/`, and a last step by the coordinator for what was in both halves. `Defs.lean` and `Monotonicity/` were not edited.

## Mechanical checks on the final tree
* `scripts/lbuild ConcStab ConcStabSolution`: success, no warning (Mathlib standard linter set).
* `#lint` (14 linters): 907 declarations of `ConcStab` and 226 of `Monotonicity`, plus the generated ones, no error.
* Axioms of all the 1623 theorems of `ConcStab/` and `Monotonicity/`, private and generated ones included: `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py formalized .`: three public helpers less (`MZFock.ofL2_injective`, `volume_image_critical_eq_zero`, `norm_sq_eq_of_superlevel_eq_aux`, now `norm_sq_eq_of_superlevel_eqOn`); no other public statement changed.
* `scripts/KernelProfile.lean`: 3442 constants in 30 s, no proof that is expensive for the kernel.
* No `sorry`, `axiom`, `native_decide` or `set_option` in `ConcStab/`. 31 files, about 15900 lines. No declaration above 60 lines.

## Last step: what was in both halves
* New lowest module `ChordalDiscs` (before: `AsymmetryDiscs`), below `Basic`, with the facts on the chordal measure and the discs.
* `famSup_single`, `famSuperlevel_single`, `density_C_mul`, `polyNorm_one`, `integrable_famDensity` are now in `Basic`, each proved once.
* The elementary Sard lemma (a file of about 150 lines) is replaced by the Morse-Sard theorem of Tau Ceti, `TauCeti.addHaar_image_criticalPoints_eq_zero`.

## First half
`Basic`, `Profile`, `Concentration`, `Entropy`, `Main`, `PolySpaceInner`, `Operators`, `Localization`, `Riesz/*`.

### A1. Library duplicates: changed
* `finrank_polySpace`: `Polynomial.degreeLT_succ_eq_degreeLE` and `degreeLTEquiv`.
* The points of the sphere are null: `MeasureTheory.Measure.toSphere_singleton` (Tau Ceti).
* The area of the caps is continuous in the radius: `continuous_measure_ball_of_measure_sphere_eq_zero` (Tau Ceti), instead of the continuity from below and from above by sequences.
* `chordalMeasure.map sphereOfComplex = normSphereMeasure 2`: `AnalysisToolkit.map_sphereOfComplex_eq_normSphereMeasure`.
* `1 / N ≤ 1`: `Nat.cast_inv_le_one`. Bounds of continuous functions on the sphere: `Continuous.bounded_above_of_compact_support`.

### A2. Project duplicates: changed
* `Basic` now has: `natDegree_reprKernel_le`, `polyNorm_eq_one_of_polyInner_self`, `polyNorm_C_mul` (was in `Concentration`), `polyNorm_one`, `integrable_famDensity`, `antitone_famSuperlevel`, `continuous_chordalDist_zero_sq`, `chordalMeasure_real_mem_Ioo`, `volume_absolutelyContinuous_chordalMeasure`.
* `Profile`: `continuous_modelSuperlevel`, `one_div_natCast_pos`, `one_sub_div_le_modelSuperlevel`, `IsProfile.integral_sub_modelSuperlevel`, `IsProfile.integral_modelSuperlevel_sub_nonneg`, `IsProfile.sq_div_le_integral_sub` (the tail bound, proved in `Profile` and in `Concentration`).
* `PolySpaceInner`: the calculus of `polyInner` on `𝒫_N` (was private in `Operators`, and repeated inline), Parseval, `IsOrthoBasis.polyNorm_sq_eq_sum`, `IsOrthoBasis.polyNorm_eq_one`, `schattenNorm_nonneg`; the orthonormal basis of the two proofs `sum_eq`, `trace_eq` is built once.
* `Riesz`: `integrable_pairing` also in `Polarization`; `antitone_comp_max_zero` (three copies); `setOf_lt_indicator_one` (three copies); `measurable_and_bounded_of_anti` and `measurable_of_ofReal`.

### A3. Imports and helpers: changed
Each import was removed in turn and the file elaborated: the two Mathlib imports of `PolySpaceInner`, `ConcStab.Defs` in `Riesz/Polarization` (now imported by `Riesz/Main`), two imports of `Riesz/Spheres` and one of `Riesz/Compactness` are gone. No helper is unused; the linter of unused arguments reports nothing in these files. It was not checked systematically whether hypotheses can be weakened.

### A4. Proofs: changed
14 declarations had more than 60 lines (the longest 99); none has now:
`exists_gap` (72), `exists_le_rightMass` (79), `IsEntropyFunction.integral_comp_eq` (93), `le_integral_mul_of_crossing` (99), `IsEntropyFunction.exists_one_sub_famSup_le` (85), `IsLocalizationOp.exists_max` (73), `IsLocalizationOp.schattenNorm_two_sq` (63), `lintegral_kernel_le` (69), `schattenNorm_pure_sub` (73), `IsDensityOperator.schattenNorm_sub_le` (93), `IsProfile.rightMass_mul_le_of_le` (83), `IsProfile.rightMass_mul_le_of_lt` (73), `IsProfile.mul_rightMass_le` (86), `riesz_lipschitz` (76).

Detour removed: the two cases of Lemma 2.4 used the same mean inequality twice with their own setup; it is now `IsProfile.integral_invGap_mul_le`. The arguments are the same.

### A5. Names and docstrings: changed
Docstrings for the helpers that had none; `(★)` replaced by words; "rightSlope of `Φ`" repaired. Private names that did not say what they state were renamed. The equation numbers (1), (4), (5), (26), (27), (43), (44) were compared with the published PDF; (5) at `integral_sub_eq` is right.


### A6. Blueprint: changed
The implementation notes of A, C, E, G, K, L, M and H2 describe the final proofs. Notes on unused hypotheses that are gone and references to scratch files were removed. `check_names.py` on these documents and files only reports mathematical notation (`P_j`, `r_m`, …) and a Mathlib name in the H1 notes.

Left: `integral_comp_self` (`Riesz/Polarization`), because `MeasurePreserving.integral_comp` needs a measurable embedding and this lemma does not; `lintegral_Ioi_indicator_lt` (`Riesz/Main`), a copy with its provenance line; the public names `exists_radius`, `map_eq_iff_superlevel`, `normSphereMeasure_dist_eq` could follow the conventions better.

## Second half
`Isoperimetry*`, `Rigidity*`, `HarmonicEstimates`, `RadialTaylor*`, `LevelSetBound`, `Asymmetry`, `ChordalDiscs`, `Fock/*`, `Sharpness`.

### B1. Library duplicates: changed
* Gronwall's inequality was proved twice by hand; `le_exp_mul_of_deriv_le` now follows from
  `le_gronwallBound_of_liminf_deriv_right_le` (Mathlib).
* `TauCeti.integral_pow_mul_log_pow` for `∫_0^1 yⁿ log y`.
* `ContDiffAt.deriv_deriv_comp_add_smul` (Tau Ceti) in `iteratedFDeriv_two_eq_of_line`.
* `Integrable.of_bound`, `Finset.Icc_eq_empty` for two private lemmas; `chordalDist_sq_eq` (AnalysisToolkit)
  for the distance to `0`.

Left:
* `TauCeti.ae_eq_of_lintegral_mul_eq` is close to `lintegral_sq_sub_eq_zero` (`LevelSets`), but its module is not
  compiled in the store.

### B2. Project duplicates: changed
* `ChordalDiscs` is now the lowest module of these files, with the facts on the chordal measure and the discs
  that several files proved: it charges open sets and has no atoms (two instances, five local proofs removed),
  `setIntegral_chordalMeasure` (`Fock/Limits`, `Sharpness`), `chordalDist_zero_sq`, `measurableSet_centredDisc`,
  the measure of a disc and `asymmetry_le_setDist` (`Asymmetry`).
* `Isoperimetry/Sphere`: one lemma for the continuity at the north pole (`continuous_ite_stereoSphere`), one for
  the smoothness of the lift (`contDiffAt_liftAmbient_of_contDiffAt`, any order), one for the null pole
  (`ae_sphere_apply_two_ne_one`), one for the homogeneity of the lift, one for the derivative of the
  stereographic coordinate along a line.
* `Fock`: `density_C_mul`, `polyNorm_inv_polyNorm_mul` (from `polyNorm_C_mul` of `Concentration`),
  `measurableSet_rescaleSet`, `tendsto_chordalMeasure_rescaleSet`, `eventually_chordalMeasure_rescaleSet_mem`,
  `fockDensity_nonneg`, each proved once.

### B3. Imports, unused helpers, hypotheses: changed
* Every import of these files was removed in turn and the file elaborated. Removed: `ConcStab.Basic` (4 files),
  `ConcStab.Isoperimetry` (2), `Mathlib.Analysis.SpecialFunctions.PolarCoord` (1). Two imports of
  `Isoperimetry/Sphere` were not needed there but are used by the files above and stay.
* Removed private lemmas that nobody used: `asymmetry_le_two`, `measurable_halfLog`.
* Removed hypotheses of private lemmas: `0 < m(Ω)` in `asymmetry_le_disc_infty` (and with it the case `σ = 0` of
  `asymmetry_le_of_rotation`), `n ≠ 0` in `integral_pow_mul_log`.
* Public helpers used in one file only were made private in `LevelSets`, `Curve` and `Implicit`.

The internal lemmas of the copied files `Fock/MZ*` are still public. Weaker hypotheses were not searched for systematically.

### B4. Long proofs: changed
Before, 24 declarations of these files had 61 to 100 lines; now none has more than 60. They were split into
lemmas with a statement of their own; the arguments are the same. Examples: the two bounds of the level of the
superlevel set and the choice of `λ` (`Asymmetry`); the two derivatives of the stereographic coordinate
(`Sphere`); the Green step, the law step and the density of the regular points (`LevelSets`); the estimate on a
ray and the constants of Step 5 (`LevelSetBound`, with the private abbreviation `RadialTaylorBound` for the
conclusion of `exists_radial_taylor`).

### B5. Names and docstrings: changed
* Docstrings for the private declarations that had none. Equation numbers checked against the published PDF for
  (4), (13)-(15), (26), (27), (33); "(36')", a label of the blueprint, is now (34) in the code; the numbers (1),
  (5), (6) of the source of `Fock/MZ*` were removed.
* Private renames: `volume_le_powSphere` to `volumeMeasure_setOf_le_powSphere`, `volume_setOf_eq` to
  `ae_pi_mul_norm_sub_sq_ne`, `measureReal_le_density` to `measureReal_setOf_le_density`.

### B6. Blueprint: changed
Implementation notes of B, D, F, H1 and I; names that no longer exist in B, D, H and I. J needed no change. The
names that `check_names.py` still lists in these documents are mathematical symbols.

## Candidates for the library
General lemmas; (p) marks private ones. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was checked by name and keyword only.

| Name | File | Statement |
|---|---|---|
| `volume_absolutelyContinuous_chordalMeasure` | `ChordalDiscs` | the Lebesgue measure of `ℂ` is absolutely continuous with respect to `chordalMeasure` |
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
| `isOpenPosMeasure_chordalMeasure`, `nullSingletonClass_chordalMeasure` | `ChordalDiscs` | the chordal measure charges open sets and has no atoms |
| `setIntegral_chordalMeasure` | `ChordalDiscs` | integrals for the chordal measure as integrals with the density `1/(π(1+\|z\|²)²)` |
| `measurableSet_setOf_chordalDist_le`, `chordalMeasure_setOf_chordalDist_le_sqrt` | `ChordalDiscs` | the closed chordal discs are measurable; the disc of radius `√σ` has measure `σ` |
| `continuous_ite_stereoSphere` | `Isoperimetry/Sphere` | a continuous function of the plane that tends to `0` at infinity, extended by `0`, is continuous on the sphere |
| `laplaceBeltrami_liftAmbient`, `norm_mgradient_liftAmbient_sq` | `Isoperimetry/Sphere` | Laplacian and gradient on the sphere of `G(z) - a log(1+\|z\|²)` in the stereographic coordinate |
| `le_exp_mul_of_deriv_le` | `RadialTaylor/Implicit` | `G' ≤ c G` on `[0, x]` implies `G x ≤ e^(cx) G 0` |
| `continuousAt_implicit` (p), `exists_implicit_curve` | `RadialTaylor/Implicit` | the solution of `f r - B s h r = 1` is differentiable in `s` if the left side increases in `r` |
| `lintegral_sq_sub_eq_zero` (p) | `Rigidity/LevelSets` | `∫f², ∫g² ≤ K ≤ ∫fg`, `K < ∞`, `f, g ≥ 0` imply `f = g` a.e. |
| `tendsto_volume_superlevel` (p) | `Fock/Main` | `L¹` convergence gives convergence of the distribution functions at the levels with null level set |
| `IsNormalizedFamily.measure_level_eq_zero` | `Asymmetry` | the level sets of `∑\|P_j\|²/(1+\|z\|²)^N` are null unless it is constant |
| `MZFock.fockSq_of_hasSum`, `MZFock.integral_mul_conj_fockKernel` | `Fock/MZFockNorm`, `Fock/MZFockHilbert` | the norm of the Fock space in terms of the Taylor coefficients; the reproducing formula (copied from MR4492500) |
