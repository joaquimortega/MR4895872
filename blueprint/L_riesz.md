# L. `Riesz/*`: Theorem 7.1 (quoted in the paper from Baernstein's book)
Everything on `Sph n ⊂ ℝ^{n+1}`, normalized measure `σ`, chordal distance. `H⁺ = {⟨x,v⟩ ≥ 0}`, `x' = reflect v x`.
## L1 `Polarization`
- **Reuse `Monotonicity/Isoperimetric/Polarization.lean`** (vendored): prove `IsReflection (normSphereMeasure n) (reflect v) (⟨·,v⟩)`; `measure_lt_polarize` is `IsReflection.measure_polarization` for `{f>t}`; `inner_reflection_orthogonal_singleton(_le)`; copy the density step from the private `exists_reflection_density` with a provenance line. Also `measurePreserving_normSphereMeasure_smul`, `Submodule.reflection_sub`, `exists_sphereMeasure_ball_two_mul_le`, `isUnifLocDoublingMeasure_of_measure_ball_two_mul_le`, `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`.
- Isometry, involution, measure: orthogonal map; `normSphereMeasure` is invariant under linear isometries (search the library and MR2726443, MR2418285). `|x-y'|²-|x-y|² = 4⟨x,v⟩⟨y,v⟩ ≥ 0`. `v = (x-y)/|x-y|` exchanges `x,y`, and `⟨e,v⟩ > 0 ⟺ |x-e| < |y-e|`.
- `measure_lt_polarize`: split into `H⁺` and its image. `lipschitzWith_polarize`: `max`/`min` for two points on the same side; on different sides use `|x-y| ≥ |x-y'|` and the previous item.
- **`integral_le_integral_polarize`**: `4J` is the integral of `F(x,y)+F(x',y)+F(x,y')+F(x',y')` (`measurePreserving_reflect`), and the inequality holds for all `(x,y)`: with `K₁ = φ(|x-y|)`, `K₂ = φ(|x-y'|)`, `(K₁-K₂)·(…) ≥ 0`; on opposite sides `K₁ ≤ K₂` and the pairs are ordered in opposite ways. `|φ| ≤ max|φ 0||φ 2|` on `[0,2]`; for measurability replace `φ` by `t ↦ φ(max t 0)`, antitone. The sign of `φ` does not matter.
- `integral_sub_sq_polarize_le`: on `H⁺`, `|x-e| ≤ |x'-e|`, so `fs(x) ≥ fs(x')`, and ordering `(f,f')` in the same way decreases `(f-fs)²+(f'-fs')²`. `fs` is bounded, `fs(-e) ≤ fs ≤ fs(e)`, and measurable (`{fs>t}` are balls about `e`).
- **strict version**: if `f ≠ fs` on a positive set there is `t` with `A = {fs>t≥f}`, `B = {f>t≥fs}`, `σ(A) = σ(B) > 0` (equimeasurable). Take density points `x∈A`, `y∈B`: `|x-e| < |y-e|`. The reflection that exchanges them has `⟨e,v⟩ > 0`, and by density a positive set of `w∈A` near `x` has `w'∈B`. There the inequality is strict.
## L2 `Main`
- **`exists_isSymmRearrangement`**: `F(r) = σ{|x-e| < r}` is continuous for `n ≥ 1` (spheres `|x-e| = r` are null: for the geodesic distance and `r > 0` by the estimate of the thin annuli, `exists_sphereMeasure_cap_diff_le`; `sphere_dist_eq_two_mul_sin` passes to the chordal distance; `r = 0`: points are null; `IsUnifLocDoublingMeasure.measure_sphere_eq_zero` does not apply). For `0 < m ≤ 1` let `r_m` be the least `r` with `F(r) ≥ m`: `{F(|x-e|) < m} = {|x-e| < r_m}`, `F(r_m) = m`. `fs(x) = sup{t : σ{f>t} > F(|x-e|)}`; then `{fs>t} = {F(|x-e|) < σ{f>t}}`, of measure `σ{f>t}`.
- **`riesz_lipschitz`**: `𝒞` = pairs `(h,k)`, `K`-Lipschitz, equimeasurable with `f`, `g`, `0 ≤ h ≤ max f`, `0 ≤ k ≤ max g`, with `J(h,k) ≥ J(f,g)`. Bounded, equicontinuous and closed in `C(S)²` (uniform limits keep the law): compact (`BoundedContinuousFunction.arzela_ascoli₂`). Minimize `‖h-fs‖²+‖k-gs‖²`. If the minimum is positive, polarize with the strict version for one of them: the other does not increase, `J` does not decrease: contradiction. So `h = fs`, `k = gs` a.e.
- **`theorem7_1`**: (a) `φ` bounded, `f = 1_A`, `g = 1_B`: closed `F ⊆ A` with small `σ(A\F)`, then `thickenedIndicator`: Lipschitz `0 ≤ f_j ≤ 1`; use `min(f_j^s,1)`, again a rearrangement (it can be `+∞` at `e`); `f_j → 1_A` in `L¹`; rearrangement is an `L¹` contraction (`‖f_j^s-1_{A^s}‖₁ ≤ ‖f_j-1_A‖₁`, from `∫|σ{f_j>t}-σ{f>t}|dt`, since superlevel sets of rearrangements are nested); pass to the limit. (b) general `f`, `g`: layer cake in `s`, `t`; `{fs>t}` is a rearrangement of `{f>t}`. (c) `φ` with values in `[0,∞]`: `min(φ,j) ↑ φ`, monotone convergence.
- MR3742810, `PeriodicRiesz/Rearrangement/Riesz.lean`, `theorem2`: (b), (c) for `ℝ^d` in the same form; copy the structure.

## Implementation notes

- `exists_isSymmRearrangement` needs no measurability of `f`: the superlevel sets are measured with the
  outer measure.
- Null spheres and the radius `r_m` are in `Riesz/Spheres.lean` (the area of the cap is continuous in the radius by
  `MeasureTheory.Measure.continuous_measure_ball_of_measure_sphere_eq_zero`; the points are null by
  `MeasureTheory.Measure.toSphere_singleton`); the compact class `lawClass` and the bilinear form `pairing`
  are in `Riesz/Compactness.lean`.
- `lawClass` states equimeasurability by `∫ φ (h x) = ∫ φ (f x)` for all bounded continuous `φ`, which
  is visibly closed; it is equivalent to equality of the superlevel areas (`map_eq_iff_superlevel`).
- `riesz_lipschitz`: the minimization is `exists_lawClass_ae_eq`.
- `theorem7_1`(a): the `L¹` contraction is proved from
  `∫ |h - 1_A| = σ(A) + ∫ h - 2 ∫_A h` and the Hardy–Littlewood inequality `∫_A h ≤ ∫_{A^s} h^s`
  (layer cake and nestedness), instead of through `∫ |σ{f_j > t} - σ{f > t}| dt`. No limit `j → ∞`
  is taken: one estimate for each `ε`.
- Order in (b), (c): indicators with any kernel (monotone convergence), then layer cake in `s`, `t`.
