# Review rv4: K, L, M (`Operators`, `Riesz/*`, `Localization`) and their definitions

Read: PDF pp. 2-5, 16-20, 28-34; blueprint A, E, F, G, K, L, M; `Defs`, `Basic`, `Main`, `Concentration`, `Asymmetry`, `Entropy`, and the four files in scope (they elaborate, only `sorry`).
Scripts: `scratch/rv4/T.lean`, `N.lean` (elaborate without errors), `num.py`.

| Module | Statements | Written proof |
|---|---|---|
| Defs, "Operators", "Localization operators and rearrangements" | correct, faithful | - |
| K `Operators` | all true, faithful (corrected exponent and `Π_1`) | correct; accept after finding 1 |
| L1 `Riesz/Polarization` | all true; one unused hypothesis (3) | correct; accept after 3, 5 |
| L2 `Riesz/Main` | all true; one unused hypothesis (3) | correct, one step without a reason (4) |
| M `Localization` | all true; unused `hΩ` (2) | correct; accept after 1, 2 |
| Errata 9, 19-23 | correct | two are missing (6, 7) |

No blocker. No statement in scope is false.

## Majors

1. **K1, K3 / M3-M5, interface.** K1 puts the inner product in a *private* `def` of `Operators.lean`; M uses "helpers of K1, K3" from `Localization.lean`, which cannot see it. The helpers of K3 are not declared either. "Or transport to `EuclideanSpace`" leaves two incompatible choices.
   Fix: a new file `ConcStab/PolySpaceInner.lean` (imports `Basic`), used by both, with public declarations:
   - `polyCore N : InnerProductSpace.Core ℂ (PolySpace N)`, a reducible `def`, not an instance, with `inner x y := polyInner N y x`. Say the order: Mathlib's inner product is conjugate linear in the *first* variable, `polyInner` in the second;
   - the orthonormal basis `e_n`, indexed by `Fin (N + 1)` (A1);
   - `IsSymmetric` from `(polyInner N (A q) q).im = 0` for all `q`;
   - for symmetric `A` with eigenvalues `λ`: `A.charpoly.roots = univ.val.map (↑λ)` (`LinearMap.IsSymmetric.roots_charpoly_eq_eigenvalues`), so `schattenNorm p A = (∑ |λ_j|^p)^(1/p)`.
   Useful in Mathlib: `LinearMap.IsSymmetric.eigenvectorBasis`, `LinearMap.trace_eq_sum_inner`, `LinearMap.IsSymmetric.trace_eq_sum_eigenvalues`, `InnerProductSpace.trace_rankOne`.

2. **`hΩ : MeasurableSet Ω` is not used by the written proofs of M**, in `polyInner_apply`, `eigenvalue_pos`, `opNorm_eq`, `isGreatest_opNorm`, `opNorm_le`, `schattenNorm_one`, `schattenNorm_two_sq`. Fubini and the integrals only see `chordalMeasure.restrict Ω`, `setIntegral_const` gives `chordalMeasure.real Ω` for every `Ω`, the zero set of `p` is measurable, and `concentration_le` has no measurability hypothesis. By `GUIDE_impl` the implementer has to stop there.
   Fix: delete `hΩ` in these seven. In `schattenNorm_two_le` it is used (Theorem 7.1 for the indicator); keep it, or delete it as well and replace `Ω` by `toMeasurable chordalMeasure Ω` (`Measure.restrict_toMeasurable`: same operator, same measure; first part checked in `T.lean`).

3. **`hφ0 : ∀ t, 0 ≤ φ t` is not needed** in `integral_le_integral_polarize` and `riesz_lipschitz`. The two-point inequality is `(K₁-K₂)·(…) ≥ 0`; on `[0,2]`, `φ(2) ≤ φ ≤ φ(0)` gives the bound; and `φ + c` adds `c∫f∫g` to both sides. It is also asked at negative `t`, where `φ` is never evaluated.
   Fix: delete it in both. In L1 write "`|φ| ≤ max |φ 0| |φ 2|` on `[0,2]`; for measurability replace `φ` by `t ↦ φ (max t 0)`, which is antitone".

4. **L2, `exists_isSymmRearrangement`: "spheres `|x-e| = r` are null" has no proof.** The lemma that one finds, `IsUnifLocDoublingMeasure.measure_sphere_eq_zero`, does not apply: it needs `BallGeometry`, which is false for a compact space (`exists_far`).
   Fix: for `r > 0` use `exists_sphereMeasure_cap_diff_le` (`Sphere.Euclidean.Annulus`): `{geoDist e x = r} ⊆ cap δ \ cap ((1-t)δ)` for `r < δ < r/(1-t)`, of measure `≤ η σ(S)`. Complete proof in `scratch/rv4/N.lean` (`geo_null`, 25 lines). Pass to the chordal distance with `sphere_dist_eq_two_mul_sin`. For `r = 0`: `exists_sphereMeasure_ball_le`.
   Add also: for `0 < m ≤ 1` let `r_m` be the least `r` with `F(r) ≥ m`; then `{F(|x-e|) < m} = {|x-e| < r_m}` and `F(r_m) = m`.

5. **L1 repeats results that are already in this repository.** `Monotonicity/Isoperimetric/Polarization.lean` (vendored, public) has `IsReflection`, `polarization` of sets, `IsReflection.measure_polarization`, `IsReflection.apply_eq_self`, `inner_reflection_orthogonal_singleton`, `inner_reflection_orthogonal_singleton_le`; its private `exists_reflection_density` is the density argument of `exists_integral_sub_sq_polarize_lt`, for a compact set and a ball. `exists_isReflection_sphere` in `Sphere.lean` is private and for the angle on `𝕊²`, but the proof is the one needed here.
   Fix: say in L1: prove `IsReflection (normSphereMeasure n) (reflect v) (⟨·, v⟩)`; then `measure_lt_polarize` is `measure_polarization` for `{f > t}`, since `{t < polarize v f} = polarization (reflect v) ⟨·,v⟩ {t < f}`; copy the density step with a provenance line (`A = {fs > t ≥ f}`, `B = {f > t ≥ fs}` instead of `B \ C`, `C \ B`).
   Other names for L1: `measurePreserving_normSphereMeasure_smul`, `Submodule.reflection_sub`; doubling from `exists_sphereMeasure_ball_two_mul_le` and `isUnifLocDoublingMeasure_of_measure_ball_two_mul_le`; `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`.

6. **NOTEBOOK, missing erratum, p. 32 (Prop. 1.1 for operators).** The step `2√T ∑√w_j a_j ≤ 2(∑ w_j a_j²)^{1/2}`, `a_j = |p_{j,0}-P_j(z)|/(1+|z|²)^{N/2}`, is false for more than one `j`. Example: `N = 2`, `w = (0.99, 0.01)`, `P_1 = c + s z²`, `P_2 = -s + c z²`, `s = 0.1`: the supremum is at `0`, `T = 0.9802`, and at `|z| = 50` the left side is `0.394`, the right side `0.281`. The conclusion is right.
   Correction: Cauchy-Schwarz before the bound, `∑ w_j a_j b_j ≤ (∑ w_j a_j²)^{1/2}(∑ w_j b_j²)^{1/2}` and `(∑ w_j b_j²)^{1/2} ≤ √T + √u ≤ 2√T`. F2 already does it. Correct it in `fixed/` too.

7. **NOTEBOOK, erratum 10 must include Theorem 6.1**: it is stated for every `Ω` of positive measure, and with the corrected exponent both parts need `m(Ω) < 1` (the Lean statement has it).

## Minors

8. **K4, shorter.** With `A = ⟨·,P⟩P - ⟨·,κ⟩κ` and `s² = 1-|⟨P,κ⟩|²`, `A³ = s²A`. So every eigenvalue is `0` or `±s`, and `∑λ_j² = trace A² = 2s²` gives `s∑|λ_j| = 2s²`. No rank count, no separate case `N = 0` (`s = 0` gives `λ = 0`). Checked numerically.
9. **K3, shorter.** The formula with two bases is not needed. For `A` symmetric and any orthonormal basis `f`, `∑_j |⟨A f_j, f_j⟩| ≤ schattenNorm 1 A`, with equality for the eigenbasis of `A`. Take for `f` the eigenbasis of `ρ - Π = ∑ w_j(⟨·,P_j⟩P_j - Π)`.
10. **K5.** `exists_family` returns `R_j = √w_j P_j`. Say how to recover `w_j`, `P_j`: `w_j = ‖R_j‖²`, `P_j = R_j/‖R_j‖`, only for `R_j ≠ 0`.
11. **`integral_sub_sq_polarize_le`, `exists_integral_sub_sq_polarize_lt`**: `hB` follows from `hanti`, since `fs(-e) ≤ fs x ≤ fs e` (proved in `T.lean`), and `hfs` too (the sets `{fs > t}` are balls about `e`). Delete `B`, `hB` at least; `riesz_lipschitz` then does not have to produce them. For the same reason the field `IsSymmRearrangement.measurable` is redundant; it can stay.
12. **`integral_le_integral_polarize`, shorter.** Do not split the sphere. By `measurePreserving_reflect`, `4J` is the integral of `F(x,y)+F(x',y)+F(x,y')+F(x',y')`, and the inequality holds for all `(x,y)`; on opposite sides `K₁ ≤ K₂` and the pairs are ordered in opposite ways. The mirror `⟨x,v⟩ = 0` needs no care. Checked on 20000 random cases. If the integral is split, the mirror must be mentioned.
13. **L2, `riesz_lipschitz`.** Add `0 ≤ h ≤ max f`, `0 ≤ k ≤ max g` to the definition of `𝒞` (kept by `polarize`): this is the compact range for `BoundedContinuousFunction.arzela_ascoli₂`.
14. **L2, `theorem7_1`(a).** (i) A rearrangement of `f_j ≤ 1` can be `+∞` at `e`: use `min fs_j 1`, again a rearrangement, before `toReal`. (ii) Name the approximation: `F ⊆ A` closed with `σ(A \ F)` small (inner regularity), then `thickenedIndicator`, which is Lipschitz.
15. **`opNorm_le`**: `hN` is not necessary (for `N = 0` both sides are `m(Ω)`). Delete it, with the case `N = 0` apart, or leave it for uniformity. The same for `theorem6_2`. In `theorem6_1` `N ≠ 0` is necessary (`N = 0`: deficit `0`, any `Ω`).
16. **`opDeficit_nonneg`**: `h0` is not necessary (`m(Ω) = 0` gives `1 - 0/0 = 1`); harmless.
17. **M5.** Say: `trace(A²) = ∑_n ⟨A(A e_n), e_n⟩`, then `polyInner_apply` once and the definition of `localizationFun` once. This gives the integral of the statement in the same order, without Fubini.
18. **M6.** Names: `Continuous.measurableEmbedding` with `injective_sphereOfComplex` (measurable image, change of variables), `toSphere_univ_fin_three` (`normSphereMeasure 2 = chordalMeasure.map sphereOfComplex`, checked in `T.lean`), `range_sphereOfComplex`. The pole is `e = sphereOfComplex 0`. The image of `centredDisc ℓ` omits the north pole; for `ℓ = 1` the cap is the whole sphere, equal to the image up to a null set.
19. **Name.** `ConcStab.IsLocalization` clashes with Mathlib's `IsLocalization`: ambiguous in every file that opens `ConcStab`. Rename it `IsLocalizationOp`.
20. **Theorem 6.1, second part**, repeats F6. Put the step `K(1+1/((N+1)σ)) ≤ 2K^{3/2}/σ` in a lemma of `Asymmetry`, used by `proposition1_1` and `theorem6_1`.
21. **Further misprints for NOTEBOOK.** p. 30: `∑P_j(0)P_j'(0) = 0` lacks `w_j`. p. 31: `|∂_r h̃|` lacks the factor `√2` of erratum 1; entry (2,1) of the matrix must be `-⟨P^⊥,κ⟩⟨κ,P⟩` (printed `⟨κ,P^⊥⟩`). p. 32: `min` for `inf` in `D_N[ρ] ≤ min{…}` (as erratum 9). p. 33: `∑_{i=0}^n` for `∑_{i=0}^N`; `0 < λ_0` needs `m(Ω) > 0`. p. 34: `φ(t) = (1-t²)^N` against `(1-πt²)^N` for the same `d`; `K = (N+1)²` is not defined; `φ` must be extended by `0` after `1/√π`.

## Errata checked against the PDF
9 (pp. 3, 28), 19 (p. 29), 20 (p. 28), 21 (pp. 16, 30), 22 (p. 20) and 23 (p. 31) are right, also the remark in 23 that `P_j(z)²` is correct. In 20 add that `C_{Ω*}[1]` and `S_{N,Φ}[1]` in Theorems 6.1, 6.2 (p. 29) have the same mistake.

## Search
Mathlib and Tau Ceti have no trace norm for these operators and no Riesz inequality on the sphere. `TauCeti.schwarzRearrangement` is for normed spaces with balls at `0`: not usable on `Sph n`, but `lt_schwarzProfile_iff` is the pattern for L2. MR3742810 (`PeriodicRiesz/Rearrangement/Riesz.lean`, `theorem2`) has the layer cake reduction (b), (c) for `ℝ^d` in the same form: copy its structure. MR2726443 and MR2418285 have nothing more than the library, except an example of `arzela_ascoli` (`EquivalentNorms/BlowUp.lean`).

## Numerics
`num.py`: `‖ρ-Π_a‖₁ ≤ 2√(1-u(a))` and equality for pure states, `N = 0,1,2,3,6`, 1500 random `ρ`; trace, Hilbert-Schmidt formula and the comparison with the disc for two sets `Ω`, `N = 0,1,3,6`; the two-point inequality with `φ`, `f`, `g` of any sign.

## Not checked
Modules B, C, D, H, I, J; the proofs of A, E, F, G (only their statements as used here); errata other than 9, 10, 19-23; Theorem 7.1 numerically; Baernstein's book.
