# D. `HarmonicEstimates`, `RadialTaylor`, `LevelSetBound`: Lemma 2.1
## D1 `HarmonicEstimates`
All three bounds: Cauchy-Schwarz in `n`, with `∑|q_n|² ≤ 1`.
- (13) `C(N,n) = N(N-1)/(n(n-1))·C(N-2,n-2) ≤ (N²/2)C(N-2,n-2)`, so the sum is `≤ (N²/2)r⁴(1+r²)^{N-2} ≤ (N²/2)r⁴(1+r²)^N`.
- (14) `n²C(N,n) = N(N-1)·n/(n-1)·C(N-2,n-2) ≤ 2N²C(N-2,n-2)`: `∑n²C(N,n)r^{2n-2} ≤ 2N²r²(1+r²)^{N-2}`.
- (15) `n²(n-1)²C(N,n) = N(N-1)·n(n-1)C(N-2,n-2)`. With `k = n-2`, `(k+2)(k+1) = k(k-1)+4k+2`, so `∑_k (k+2)(k+1)C(M,k)y^k = M(M-1)y²(1+y)^{M-2}+4My(1+y)^{M-1}+2(1+y)^M`, `M = N-2`, `y = r²`, which is `≤ (M²y²+4My+2)(1+y)^M ≤ 4(1+Ny)²(1+y)^M`. Hence `|h''|² ≤ 4N²(1+Nr²)²(1+r²)^{N-2}`.
- Mean value: every term has `n ≥ 2`, `∫₀^{2π}e^{inθ}dθ = 0`. If `N < 2` the sum is empty.
## D2 `exists_radial_taylor` (Steps 3, 4)
`g(r,s) = A(1+r²)^N - B s h(r)`, `0 ≤ s ≤ 1`. By the bound of `h'`: `∂_r g ≥ 2Nr(1+r²)^{N-1}(A - B/√2) ≥ 2τNr(1+r²)^{N-1}` (`N ≥ 2`). `g(0,s) = A < 1` (`h(0) = 0`), `g → ∞`: unique `r_s > 0` with `g(r_s,s) = 1`; `g(r,1) < 1 ⇒ r < r_1`; `ζ` increases with `r`. `r_s` is `C²` in `s` (implicit function theorem, `∂_r g > 0`; continuity of `s ↦ r_s` from monotonicity in `r`).
- `r' = B h/∂_r g`, `|r'| ≤ (B/(2√2τ)) r (1+r²)^{1-N/2} ≤ (B/(2√2τ)) r`. Note `B ≤ √2`, `τ ≤ 1`.
- `∂_r g·r'' = 2B h' r' - ∂_rr g·r'²`, `|∂_rr g| ≤ 8N(1+Nr²)(1+r²)^{N-2}` (as `A ≤ 1`, `B ≤ √2`), and `(1+Nr²) ≤ 2(1+r²)^{N-1}`, `N ≥ 2`. Hence `|r''| ≤ C B² r/τ³`, `C` absolute.
- `ζ = r²/(1+r²)`: `|ζ'| ≤ (B/(√2τ))ζ`, so `ζ(s) ≤ e^{1/τ}ζ(0)`; `|ζ''| ≤ C B²τ⁻³ζ(s)`. `ζ'(0) = B h(r₀)/(N A(1+r₀²)^{N+1})`. Taylor: `ζ(1) ≤ ζ(0)+ζ'(0)+½ sup|ζ''|`, `K = C τ⁻³e^{1/τ}`.
**(24) of the paper has an extra factor `N`; it must not be there (NOTEBOOK 3).** The implicit function theorem needs a neighbourhood of `[0,1]`: take `s ∈ (-η,1+η)` with `A-(1+η)B/√2 ≥ τ/2`, or one-sided derivatives. `A < 1` follows from `A(1+r₀²)^N = 1`, `r₀ > 0`.
## D3 `LevelSetBound`
1. **`exists_density_le`** (Step 1). `P_j = ∑ p_{jn}e_n`, `∑_{j,n}|p_{jn}|² = 1`, `∑_j|p_{j0}|² = u(0) = T`, `ε² = 1-T = ∑_j∑_{n≥1}|p_{jn}|²`. `0` is a maximum of `u`, so the linear term vanishes: `q̃_1 = ∑_j p̄_{j0}p_{j1} = 0`. With `R_j = ∑_{n≥1}p_{jn}e_n`: `(1+r²)^N u = T + 2Re∑_j p̄_{j0}R_j + ∑|R_j|²`, `∑_j|R_j|² ≤ ε²((1+r²)^N-1)`, `2Re∑p̄_{j0}R_j = 2Re∑_{n≥2}q̃_n e_n`, `∑|q̃_n|² ≤ Tε²`. Take `q_n = q̃_n/(√Tε)` (or `0` if `ε = 0`).
2. **`chordalMeasure_le_of_radial`**: polar coordinates (`Complex.polarCoord`, angles in `(-π,π)`); `dm = (2π)⁻¹ dζ dθ` for `ζ = r²/(1+r²)`. If `Z(θ) ≥ 1` the inner measure is `1 ≤ Z(θ)`. `{0}` is null.
3. **`one_sub_div_rpow_le`**: `q(x) = (t-x)/(T-x)`, `G = 1-q^{1/N}`; `(log G)' = q^{1/N}(1-q)/(N(1-q^{1/N})(t-x)) ≤ 1/(t-x) ≤ 2/t`, because `w(1+w+…+w^{N-1}) ≤ N` for `w = q^{1/N} ≤ 1`. So `G(x) ≤ e^{2x/t}G(0)` and `e^y ≤ 1+2y` on `[0,1]`. `t = T`: both sides are `0`.
4. **`exists_famSuperlevel_le`.** Normal form (A6, A7). Choose `T₀` with `ε² ≤ t₀/2`, `T-ε² ≥ 1/2`, and (18) corrected, so that for `A = (t-ε²)/(T-ε²)`, `B = 2√Tε/(T-ε²)`: `A - B/√2 ≥ τ := t₀/4`. If `t = T`, `μ(T) = 0`. If `t₀ ≤ t < T`: `A < 1`; `u(re^{iθ}) > t` implies `A(1+r²)^N - B h < 1`; D2 (if `N = 1`, `h = 0` and it is direct) bounds `ζ` by `Z(θ) = ζ₀ + c h(r₀e^{iθ}) + KB²ζ₀` (`Z ≥ 0`: as `r ↓ 0`, `g(r,1) → A < 1`, so D2 for small `r` gives `Z(θ) ≥ r²/(1+r²) > 0`). Mean value `0`: `μ(t) ≤ (1+KB²)ζ₀`, `B² ≤ 16ε²`, `ζ₀ = 1-A^{1/N}`; finish with 3 (`x = ε²`). Constants depend only on `t₀`.

## Implementation notes
- D1: the generating identity of (15) is obtained by differentiating `x² (1+x)^M` twice.
- D2: no implicit function theorem. `ρ(s)` is chosen for `s ∈ (-τ/2, 1+τ/2)`, is continuous by the monotonicity in `r`,
  and is differentiable by the continuity of `dslope` (`RadialTaylor/Implicit.lean`). The estimates are in `Implicit.lean`
  and `Curve.lean`; Taylor's formula is proved by two monotonicity arguments. `|ζ''| ≤ 4 B² ζ / τ³`, `K = 2 e^(1/τ) / τ³`.
- Gronwall's inequality (`le_exp_mul_of_deriv_le`, from `le_gronwallBound_of_liminf_deriv_right_le` of Mathlib) serves D2 and D3.
- D3: (step 3) Gronwall for `G' ≤ (2/t) G`; (step 4) `T₀ = max (1 - t₀²/128) ((1+t₀)/2)`, `C₀ = 48 K + 4/t₀`.
  The expansion of `u` around `0` is public (`tailEval`, `IsNormalizedFamily.famDensity_eq_tail`, ...), for F2.
