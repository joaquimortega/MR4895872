# A. `Basic`: the space 𝒫_N, families, normal form (Section 1, start of Section 2)
Imports `Defs`. Library: `AnalysisToolkit.Sphere.PolynomialKernel` (`integral_pow_mul_conj_pow_of_ne`, `integral_norm_pow_div_one_add_pow`, `integral_reproducing_polynomial`, `norm_eval_sq_div_le`, `rotatePolynomial` and its lemmas), `Rotations`.
Notation: `m = chordalMeasure`, `x(z) = chordalDist z 0 ^ 2 = |z|²/(1+|z|²)`, `e_n = √C(N,n) zⁿ`.

0. `polyInner_self`: `(N+1)∫ density` and `z z̄ = |z|²`. `polyNorm_eq_zero_iff`: item 1 (all coefficients vanish). `polyNorm_sub_sq`: expand `polyInner (P-Q) (P-Q)`; integrability from the degrees.
1. **`polyInner_eq_sum`, `polyNorm_sq_eq_sum`, `polyInner_basis`.** Expand `P.eval z = ∑_{n≤N} P.coeff n zⁿ` (`eval_eq_sum_range'`). Monomials of different degree are orthogonal; `(N+1)∫|z|^{2n}/(1+|z|²)^N dm = 1/C(N,n)`. All integrands are bounded and continuous, so integrable (`m` is a probability). `polyNorm² = (N+1)∫ density` since the integral is ≥ 0.
2. **`polyInner_reprKernel`.** Either the library's reproducing formula, or 1 with `(reprKernel N a).coeff n = C(N,n) ā^n`. `polyNorm (normKernel N a) = 1`: `‖k_a‖² = k_a(a) = (1+|a|²)^N`.
3. **`density_le`.** `|P(z)|² = |⟨P,k_z⟩|² ≤ ‖P‖² (1+|z|²)^N`; or `norm_eval_sq_div_le`.
4. **Families.** `famDensity ≤ ∑‖P_j‖² = 1`; hence the range is bounded above and `le_ciSup` applies. `famSup > 0`: otherwise `u = 0`, against `∫u dm = 1/(N+1)`. `setIntegral_density`: layer cake for `m.restrict Ω` (`Integrable.integral_eq_integral_meas_lt`), cut at `1` since `{u > t} = ∅` for `t ≥ 1`; `Ω` need not be measurable, because `{u > t}` is (`Measure.restrict_apply`).
5. **Constant 1.** `density N 1 z = (1+|z|²)^{-N} = (1-x)^N`. The function `x` is uniform on `[0,1]` for `m` (`lintegral_comp_chordalDist_sq`, `chordalMeasure_setOf_chordalDist_le`). Hence `(N+1)∫_{x≤ℓ}(1-x)^N dm = 1-(1-ℓ)^{N+1}`, and `{(1-x)^N > t} = {x < 1-t^{1/N}}` has measure `1-t^{1/N}`.
6. **`exists_normalForm`.** For `|a|²+|b|²=1`, `rotatePolynomial a b N P` is in 𝒫_N, has the same norm (`integral_rotatePolynomial`), and `density (rotate P) z = density P (chordalRotation a b z)` off the pole (`norm_eval_rotatePolynomial_sq_div`, `ae_ne_pole_chordalRotation`). Put `G(a,b) = ∑_j |(rotatePolynomial a b N (P_j)).eval 0|² = ∑_j |∑_n P_j.coeff n · bⁿ āᴺ⁻ⁿ|²` (`0⁰ = 1`). `G` is continuous on the compact set `|a|²+|b|²=1`, so it has a maximum at some `(a,b)`. If `a ≠ 0`, `G(a,b) = u(b/ā)`; the points with `a = 0` are limits of points with `a ≠ 0`, so `max G = sup u = T`. For the chosen `(a,b)` the new density at `0` is `T`; it equals `u∘rotation` off one point, hence is `≤ T` a.e. and by continuity everywhere: the new supremum is `T`.
   The facts for every `(a,b)` are the lemmas `IsNormalizedFamily.rotate`, `famDensity_rotate`, `famSup_rotate` (also used in F and H1).
7. **`famSuperlevel_congr`.** `measurePreserving_chordalRotation`.

## Implementation notes

- Item 6: the limit of the points with `a = 0` is not needed. Every `z` is `chordalRotation a b 0` with `a = 1/√(1+|z|²)`, `b = z a`, so `u(z) ≤ G(a,b) ≤ max G`.
- Public lemmas beyond the list above, also used by later modules: `conj_polyInner`, `polyInner_C_mul_left`, `polyInner_C_mul_right`, `natDegree_reprKernel_le`, `polyNorm_eq_one_of_polyInner_self`, `polyNorm_C_mul`, `polyNorm_one`, `integrable_famDensity`, `antitone_famSuperlevel`, `continuous_chordalDist_zero_sq`, `chordalMeasure_real_mem_Ioo`, `volume_absolutelyContinuous_chordalMeasure`.
- `ConcStab/ChordalDiscs.lean`, below `Basic`: the chordal measure charges open sets and has no atoms, integrals with its density, the measure of the discs, first facts on the asymmetry.
