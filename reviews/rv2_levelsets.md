# Review rv2: B, D, F, H1 (`Isoperimetry`, `HarmonicEstimates`, `RadialTaylor`, `LevelSetBound`, `Asymmetry`, `Rigidity`)

Reviewed at commit 2116feb, against the PDF (pages 1-24 read). No statement is false. All constants were recomputed by hand and are independent of `N`.
Severity: *blocker* = false or unusable statement; *major* = the written proof does not work as written, or a statement must change before the freeze; *minor* = the rest.

| Module | Statements | Written proof |
|---|---|---|
| B `Isoperimetry` | true, faithful | correct; step 3 is in the wrong direction for the library theorem (B1) |
| D1 `HarmonicEstimates` | true | correct |
| D2 `RadialTaylor` | true | correct up to one exponent (D2); two hypotheses to remove |
| D3 `LevelSetBound` | true, faithful | correct; the sign of `Z` is left open, it is easy (D3) |
| F `Asymmetry` | true, stronger than the paper | correct and complete; small constants (F2) |
| H1 `Rigidity` | true | **step 3 does not work with the lemmas that it names** (H1, H2); the rest is correct |

## Blockers
None.

## Majors
**H1. `norm_sq_eq_of_superlevel_eq`, step 3 (ii): `exists_isMorseC2On_near` does not give `C²` closeness.** Its conclusion is only `|w - u| < δ` on `W` and `IsSuperlevelAdmissible I w W (a+δ) (c+δ)` (a lower bound of `Δw`).
Nothing is said of the gradients, so "gradients converge uniformly" has no source. *Fix (recommended): no approximation, work with `v` itself.*
 - Critical values are null, by an elementary Sard lemma. In the coordinate `z`, `ΔV = -2N/(1+|z|²)² ≠ 0`, so at each point `V_xx ≠ 0` or `V_yy ≠ 0`. Near a critical point with `V_xx ≠ 0`, `{V_x = 0}` is a `C¹` graph `x = γ(y)`,
   and `f(y) = V(γ(y),y)` has `f' = 0` at the critical points; use `MeasureTheory.addHaar_image_eq_zero_of_det_fderiv_eq_zero` in dimension 1 and a countable cover.
 - The critical set has empty interior (`ΔV ≠ 0`), so the regular points are dense in `{v ∈ I}`.
 - On the regular set the coarea theorem `lintegral_mul_enorm_mgradient_eq` applies to `v` (it needs `C¹` and no critical points, not Morse). For a.e. `τ ∈ I`, `hasSmoothBoundary_superlevel` and the isoperimetric inequality give `h(V(τ)) ≤ ℋ¹({v=τ})²`.
 - Then `∫_{reg} φ(v)(|∇v|-g(v))² ≤ ∫ φ (cν - 2g√h(ν) + cν) = 0`, since `g√h(ν) = cν`; by continuity and density `|∇v| = g(v)` on `{v ∈ I}`.
 *Alternative:* add to `exists_isMorseC2On_near` the conclusion `‖∇(w-u)‖ < δ` on `W`. The proof chooses `w` in a `C²` neighbourhood, but `eventually_nhds_zero_abs_laplaceBeltrami_lt` would need a version for the gradient.

**H2. Step 3 (i): `setLIntegral_comp_mul_sq_le` is not the inequality needed.** Its right side is `c (∫ψ)·vol{u ≥ r₀}`, one volume for the whole support of `ψ`, and not `c∫φ(τ)V(τ)dτ`.
*Fix:* use `ae_levelGrad_le_of_lt` (`Morse.lean`, private, no Morse hypothesis): `∫_{v=r}|∇v| ≤ c·vol{v ≥ r₀}` for a.e. `r > r₀`; let rational `r₀ ↑ r` and use that `V = ν` is continuous on `I`. This is the proof of `ae_levelGrad_le`, where the Morse hypothesis is used only for the continuity.
To make public in `Morse.lean` (and say in its README): `regularSet`, `levelGrad`, `levelInv`, `ae_levelGrad_le_of_lt`, `lintegral_comp_mul_sq_enorm_mgradient`, `hasSmoothBoundary_superlevel`, and the measurability lemmas.
Also missing in the document: `|∇_M v|² = ¼|(1+|z|²)P'/P - N z̄|²` on the sphere; use `TauCeti.norm_mgradient_comp_coe_sphere_sq` with the extension homogeneous of degree 0 (then `⟪∇F(p), p⟫ = 0`).

**B1. Step 3: the comparison goes the other way.** `isODESolution_le` assumes `g(t₂) ≤ μ(t₂)` at the *upper* level and gives `g(t₁) ≤ μ(t₁)`. The document starts "from the value at `τ₁`".
*Fix:* choose `κ` with `ν(τ₂) = vol{v_s ≥ τ₂}`; then `ν(τ₁) ≤ vol{v_s ≥ τ₁}`, which is the same final inequality. Say also:
 (a) `ν(τ) ∈ (0, 4π)` on `[τ₁,τ₂]` is a hypothesis: `vol > 0` since `τ₂ < sup v_s`; `vol < 4π` since `{v_s ≥ τ₂}` is compact and avoids the pole, so its complement is open and not empty;
 (b) `superlevelVolume` is for `{v ≥ τ}` and `μ` for `{u > t}`: get the result for `≥` first, then let `t' ↓ t` (`{u_s > t} = ⋃{u_s ≥ t + 1/n}`).

**S1. Hypotheses that the proofs do not need.** `GUIDE_impl` tells the implementer to stop on them, so remove them before the freeze:
 | Declaration | Remove | Reason |
 |---|---|---|
 | `supDensity_eq_one_of_norm_sq_eq` | `hP`, `h1` | the equation gives `P = (α+βz)^N` with `|α|²+|β|² = 1`; degree and norm follow |
 | `norm_sq_eq_of_superlevel_eq` | `h1`, `h12`, `h2` | if `t₁ ≥ t₂` it is vacuous; `t < 1` on `(t₁,t₂)` follows from `0 ≤ μ(t) = 1 - t^{1/N}`; nothing else uses the norm |
 | `exists_superlevel_ne` | `h1`, `h2` | the same; for `t > T`, `μ(t) = 0 ≠ μ₀(t)` unless `t = 1` |
 | `asymmetry_le_inv` | `hΩ`, `h0` | `m(Ω\D)+m(D\Ω) ≤ m(Dᶜ)+m(D) = 1` for every `Ω` (checked in Lean); for `m(Ω) = 0` it is `0 ≤ 0` |
 | `asymmetry_le_of_rotation` | `h0` | with `x/0 = 0` the proof does not see it |
 | `exists_radial_taylor` | `A < 1`, `Continuous h''` | `A(1+r₀²)^N = 1` and `r₀ > 0` give `A < 1` (checked in Lean); Taylor with Lagrange remainder needs only that `ζ''` exists |
 | `abs_harmPartDeriv2_le` | `hN` | for `N < 2` the sum is empty (checked in Lean) |
 | `one_sub_div_rpow_le` | `hN` | for `N = 0` it is `0 ≤ 0` (checked in Lean) |
 | `monotoneOn_one_sub_div` | `hN` | for `N = 0` it says that `1-μ` is monotone; optional, it costs a case |
 The first five are really unused; the others are used by the natural proof but are not necessary.

## Minors
**B2.** `Crossing.lean` is not vendored: `SingleCrossing.transfer` and `IsSuperlevelAdmissible.singleCrossing`, used at the end of the model, do not exist here. Copy only up to `isSuperlevelAdmissible_blochAmbient` and the computation of `vol (stereoSphere ⁻¹' A)`.
Say that `Monotonicity.sphericalMeasure = chordalMeasure` (densities `(π(1+|z|²)²)⁻¹` and `1/(π(1+|z|²)²)`), and that `TauCeti…Sphere.Laplacian` and `Monotonicity.Geometry.Bridge` must be imported.
**B3.** Step 2: the model does not give a "very negative real" at the pole and at the zeros; it excludes them with `U = {x₂ ≠ 1, f ≠ 0}` and `τ = ⊥`. Do the same with `U = {x₂ ≠ 1, F ≠ 0}`.
**D1.** (13): delete the first display `… ≤ (N²/2) r⁴(1+r²)^{N-2}·…`, it is unfinished. The rest is correct.
**D2.** `|∂_rr g| ≤ 8N(1+Nr²)(1+r²)^{N-1}` must have the exponent `N-2` (true: `4+2√2 < 8` and `N/2-1 ≤ N-2`). With `N-1` one gets only `|r''| ≤ C B² r(1+r²)/τ³`, not the bound that follows.
Say also what happens at `s = 0, 1`: the implicit function theorem needs a neighbourhood. Take `s ∈ (-η, 1+η)` with `A - (1+η)B/√2 ≥ τ/2`, or one-sided derivatives.
**D3.** Step 4, `Z(θ) ≥ 0`: no `max` is needed (with `max` the mean of `Z` could not be computed). The hypotheses of D2 give it: `g(r,1) → A < 1` as `r ↓ 0`, so the conclusion of D2 for small `r` gives `Z(θ) ≥ r²/(1+r²) > 0`.
Directly: `|ζ'(0)| ≤ (B/√(2A)) ζ₀ < ζ₀`, because `B < √2 A ≤ √2 √A`.
**D4.** `chordalMeasure_le_of_radial`: `Z` is not assumed periodic and `Complex.polarCoord` uses `(-π, π)`. Use the hypothesis at `θ + 2π` for `θ < 0`; or state this lemma and `integral_harmPart_circle` on `-π..π`.
**F1.** `measure_level_eq_zero`: `MvPolynomial.volume_setOfPred_eval_eq_zero` (`TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus`, compiled) gives the null set for a nonzero real polynomial in two variables; Fubini is not needed.
**F2.** Step 1: state the ring bound for `y ≤ 3/4`. In Step 3 `y = λ + Cη` with `λ < 1/2` and `Cη ≤ λ/4`, so `y ≤ 5/8`, not `≤ 1/2`.
**F3.** `f_-(√b) ≤ t_Ω ≤ f_+(√b)`: write the argument. If `t_Ω < f_-(√b)`, then `{u₀ > b-κ} ⊆ A` for some `κ > 0`, of measure `> σ`. The other side is the same; it uses `0 < σ < 1`.
**H3.** Step 5 rotates with an `(a,b)` that `exists_normalForm` does not provide. A needs public lemmas for *every* `(a,b)` with `|a|²+|b|² = 1`: `famDensity (rotate R) =ᵐ famDensity R ∘ chordalRotation a b` and `famSup (rotate R) = famSup R`.
The coefficient of `z^N` in `rotatePolynomial a b N P` is `(-b̄)^N P(-a/b̄)`: take `-a/b̄` a zero of `P`. (`exists_natDegree_blochShift_lt` has another sign convention.)

## Verified (no finding)
- **Sphere.** `Δ_M log(1+|z|²) = 1`, `c = s/2`, `h(x) = 4πx-x²`, `ν = 4π(1-κe^{2τ/s})` solves (1.3). The names in B exist with the hypotheses stated, except as in B1 and B2.
- **(13)-(15)** with `N/√2`, `√2 N`, `2N(1+Nr²)`; also numerically. The factor `√2` in (14) is approached: the ratio to the printed bound is 1.15 for `N = 3` and 1.41 for `N = 200`.
- **D2.** Formulas for `r'`, `r''`, `ζ'(0)`. Numerically (`N ≤ 200`, 60 samples for each case) the least `K` stays bounded in `N`: about 1, 2.5, 8 for `τ = 0.5, 0.2, 0.05`.
- **D3.** `ε²+√2√Tε ≤ t₀/2` gives `A - B/√2 ≥ t₀/2`. `G' /G ≤ 2/t`, `e^y ≤ 1+2y` on `[0,1]`. `hN` is necessary in `exists_famSuperlevel_le` (`N = 0`: `μ = 1`, right side `0`).
- **F.** Every step of 5, with `C` independent of `N` and `k`; `Kb ≥ 1` is what makes `δ/(λb) ≤ Cδ^{1/2}`. The case `δ = 0`. The refined form implies Prop. 1.1.
- **H1, steps 1, 2, 4.** `|S-zS'|²+|S'|² = 1`; checked numerically on kernels. `hN` and `h1` are necessary in `inv_lt_supDensity` and `continuous_superlevel` (`P = 0` jumps at `t = 0`).

## Errata of NOTEBOOK.md against the PDF
1, 2, 3, 4, 5, 12, 25: confirmed. 22: confirmed; write "the paper prints `t₀ > T`", since "(`t₀ > T` there)" can be read as a true statement.
25, arithmetic: `1+x ≤ 2e^{x/2}` gives the last inequality. The loss of the paper is only in the term `C_Ωγ` (Step 2); the terms `m(B)` and `C_εK/N` already have the factor `1/N`.

Missing in the version reviewed (NOTEBOOK.md was edited meanwhile: the first three are now its 28, 5 and 27, and I confirm them; the last two are still missing):
- **p. 8, after (16):** "`E_s ⊂ E_{s'}` for `s < s'`" is false: where `h(re^{iθ}) < 0`, `r_s(θ)` decreases in `s` (and `h` has mean 0 on circles). It is not used.
- **p. 10, `M'(0)`:** the exponent is `N+1`, not `N+2`: `r₀∂_s r/(1+r₀²)²` with `∂_s r = B h/(2NA r₀(1+r₀²)^{N-1})`. Harmless, the integral is 0.
- **p. 7, bound of `Q''`:** the term `N²∑C(N-2,n-4)|z|^{2(n-2)}` lacks a constant (`n²/((n-2)(n-3)) = 8` for `n = 4`). Harmless, the result has a `C`.
- **p. 16, (33):** only `Tu₀-u ≤ 2ε` is proved; the second inclusion on p. 17 and (37) need `|Tu₀-u| ≤ 2ε` (the same proof).
- **p. 9:** for `N = 2` the maximum of `(1+x)^{1-N}(1+Nx)` is not attained (supremum 2). Harmless.

## Not checked
The proofs inside `Monotonicity/` (only statements, and the proofs of the lemmas named above); documents A, C, E beyond their use here; pages 25-35 of the PDF; the files that appeared in `fixed/` during this review. `exists_asymmetry_le` and `exists_famSuperlevel_le` were checked by hand only, not numerically.
