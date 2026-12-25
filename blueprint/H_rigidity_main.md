# H. `Rigidity` and `Main`
## H1 `Rigidity` (uniqueness in Lemma 2.3)
The paper quotes the case of equality in the isoperimetric inequality, which is not available. Substitute: equality in Cauchy-Schwarz.
1. **`inv_lt_supDensity`.** Else `u ≤ 1/(N+1) = ∫u`, so `u ≡ 1/(N+1)`, `P` has no zeros, `P` is constant, `|P|² = (1+|z|²)^N/(N+1)` is false for `N ≥ 1`.
2. **`continuous_superlevel`**: F1 (family with one element) and 1; `μ` is right-continuous always, left-continuous if `m{u = t} = 0`.
3. **`norm_sq_eq_of_superlevel_eq`.** `v = ½log u` on the sphere, `c = N/2`, `M`-gradient `|∇v|² = ¼|(1+|z|²)P'/P - N z̄|²`. `deg P < N`, so the sets `{v ≥ τ}`, `τ > -∞`, are compact and avoid the pole and the zeros; `Δ_M v = -N/2` there. Let `V(τ)` be the area of `{v>τ}`; by hypothesis `V(τ) = ν(τ) = 4π(1-e^{2τ/N})` on `I = (½log t₁, ½log t₂)`. With `h(x) = x(4π-x)` and `g = cν/√h(ν)`, `g² = (N²/4)(u^{-1/N}-1)` at `τ = v`. For `φ ≥ 0` smooth with compact support in `I`:
   *Critical values.* Read `v` in the coordinate `z` (all of `{v ≥ τ}` is in the plane). `Δv = -2N/(1+|z|²)² ≠ 0`, so at each point `v_xx ≠ 0` or `v_yy ≠ 0`. Near a critical point with `v_xx ≠ 0` the set `{v_x = 0}` is a `C¹` graph `x = γ(y)`, and `f(y) = v(γ(y),y)` has `f' = 0` at the critical points: `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` in dimension 1 and a countable cover show that the critical values are a null set. The critical set has empty interior (`Δv ≠ 0`): the regular set `Reg` is dense in `{v∈I}`. No approximation by Morse functions (`exists_isMorseC2On_near` says nothing of the gradients).
   (i) `D(r) = ∫_{v=r}|∇v| ≤ c V(r)` for a.e. `r∈I`: `ae_levelGrad_le_of_lt` in `Morse.lean` (private, no Morse hypothesis) gives `D(r) ≤ c·vol{v ≥ r₀}` for a.e. `r > r₀`; take rational `r₀ ↑ r`, `V = ν` is continuous. (`setLIntegral_comp_mul_sq_le` has another right side: not enough.) By coarea on `Reg`, `∫_Reg φ(v)|∇v|² ≤ c∫φV`.
   (ii) On `Reg`, `lintegral_mul_enorm_mgradient_eq` (needs `C¹` and no critical points) applies to `v`. For a.e. `τ∈I`, `hasSmoothBoundary_superlevel` and the isoperimetric inequality give `h(V(τ)) ≤ ℋ¹({v=τ})²`: `∫_Reg φ(v)g(v)|∇v| ≥ ∫φ g√h(ν)`.
   (iii) `∫φ(v)g(v)² = ∫φg²(-ν')dτ` (law of `v` on `{v∈I}`), `-ν' = h(ν)/(cν)`.
   Sum: `∫_Reg φ(v)(|∇v|-g(v))² ≤ ∫φ(cν-2cν+cν) = 0`. By continuity and density `|∇v| = g(v)` on `{v∈I}`.
   In `Morse.lean` make public (and say it in the README of `Monotonicity/`): `regularSet`, `levelGrad`, `levelInv`, `ae_levelGrad_le_of_lt`, `lintegral_comp_mul_sq_enorm_mgradient`, `hasSmoothBoundary_superlevel` and the measurability lemmas that are needed. `|∇_M v|² = ¼|(1+|z|²)P'/P-Nz̄|²`: `TauCeti.norm_mgradient_comp_coe_sphere_sq` with the extension homogeneous of degree `0`. If `t₁ ≥ t₂` the statement is empty; `t ≤ 1` on `(t₁,t₂)` as `μ ≥ 0`.
4. **`supDensity_eq_one_of_norm_sq_eq`.** On a ball in `V`, `P ≠ 0`: holomorphic `S` with `S^N = P`, `S'/S = P'/(NP)`. The hypothesis becomes `|(1+|z|²)S' - z̄S|² = (1+|z|²)-|S|²`; expand and divide by `1+|z|²`: `|S-zS'|²+|S'|² = 1`. Two holomorphic functions with `|F|²+|G|²` constant are constant (Laplacian `4(|F'|²+|G'|²) = 0`; or maximum principle). So `S'' = 0`, `S = α+βz`, `|α|²+|β|² = 1`, `P = (α+βz)^N` everywhere (identity theorem) and `sup u = 1` (at infinity if `α = 0`).
5. **`exists_superlevel_ne`.** Suppose equality on `(t₁,t₂)`. For `t ≥ T`, `μ(t) = 0 ≠ μ₀(t)` unless `t = 1`: so `t₂ ≤ T`. `P` has `N` zeros on the sphere: rotate one to infinity. The coefficient of `z^N` in `rotatePolynomial a b N P` is `(-b̄)^N P(-a/b̄)` for `b ≠ 0`; take `-a/b̄` a zero of `P` (if `P` is constant take the point at infinity: `deg P < N` already). `T` and `μ` do not change (`famSup_rotate`, `famDensity_rotate`, A7). `{t₁<u<t₂}` is open and nonempty (`u` continuous, tends to `0`, `sup u = T ≥ t₂`). 3 and 4 give `T = 1`.

### Implementation notes (H1)
- Files: `ConcStab/Rigidity.lean` (steps 1, 2, 4, 5), `ConcStab/Rigidity/LevelSets.lean` (step 3).
- The critical values are a null set by the Morse-Sard theorem of Tau Ceti, `TauCeti.addHaar_image_criticalPoints_eq_zero`, instead of the elementary argument of step 3.
- Step 3 (i)-(iii) is done with `φ` the indicator of `[a, b) ⊂ I`, not a smooth `φ`; (iii) identifies the law of `v` on `{a ≤ v < b}` with `-ν' dτ`.
- Step 3, end: the set of the regular points where `|∇v| ≠ g(v)` is open and null in the plane, hence empty.
- Step 4: instead of the Laplacian of `|F|²+|G|²`, the maximum principle for `F conj F(z₀) + G conj G(z₀)`.
- Step 5: the point of `{t₁<u<t₂}` comes from the intermediate value theorem; the rotation is `a = -w b`, `b = (1+|w|²)^{-1/2}` for a zero `w` of `P`.

## H2 `Main`
Single polynomial = family `![P]`: `famDensity_single`, `famSup = supDensity`, `famSuperlevel = superlevel`.
- `concentration_le`: if `P = 0` or `m(Ω) = 0` the left side is `0`; else normalize `P` (`concentration` is invariant under scaling), E5. `integral_sub_eq`: total integrals. `lemma2_1`: D3.
- `lemma2_2`: `μ` is monotone, so differentiable a.e.; where it is, `ψ' ≥ 0` is (26). The other two parts: C.
- `lemma2_3`: `ts = crossing`; `ts < T` because `μ` is continuous (H2), `μ(T) = 0 < μ₀(T)`. The inequalities at `ts`: continuity. Uniqueness: two crossing points `ts < ts'` give `μ = μ₀` on `[ts,ts']`, against H5. `lemma2_3_bound`: a crossing point is in the set of `crossing`; E2.
- `lemma2_4`: `σ = μ(t₀)`; `σ > 0` as `t₀ < T`; `σ < 1`: `u` takes values `< t₀` on an open set, because `P` has a zero or degree `< N` (or by H4: if `u ≥ t₀` everywhere then `P` has no zeros, so it is constant and `u → 0` at infinity). `∫_{u>t₀}u = ∫₀¹min(μ,σ)`. `∫_{ts}^1 = ∫_{crossing}^1` by uniqueness.
- `theorem1_1`: E5, `D² = 2(1-√T) ≤ 2(1-T)`. If `m(Ω) = 1` the factor is `0` and it is (1). `proposition1_1`: F5. `theorem1_2`: G4. `proposition1_1_refined`: F5 with `famDeficit_single`; `proposition1_1`: F6.
- `lemma2_5`: a crossing point equals `crossing` (uniqueness), then E3.
## Implementation notes (H2)
- `lemma2_4`: `σ > 0` follows from the monotonicity of `(1-μ)/t^{1/N}`; `σ < 1` as in the document.
- `integral_sub_eq` holds for every real `t`, and `concentration_le` for every `N`, also `N = 0`.
