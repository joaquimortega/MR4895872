# H. `Rigidity` and `Main`
## H1 `Rigidity` (uniqueness in Lemma 2.3)
The paper quotes the case of equality in the isoperimetric inequality, which is not available. Substitute: equality in Cauchy-Schwarz.
1. **`inv_lt_supDensity`.** Else `u ≤ 1/(N+1) = ∫u`, so `u ≡ 1/(N+1)`, `P` has no zeros, `P` is constant, `|P|² = (1+|z|²)^N/(N+1)` is false for `N ≥ 1`.
2. **`continuous_superlevel`**: F1 (family with one element) and 1; `μ` is right-continuous always, left-continuous if `m{u = t} = 0`.
3. **`norm_sq_eq_of_superlevel_eq`.** `v = ½log u` on the sphere, `c = N/2`, `M`-gradient `|∇v|² = ¼|(1+|z|²)P'/P - N z̄|²`. `deg P < N`, so the sets `{v ≥ τ}`, `τ > -∞`, are compact and avoid the pole and the zeros; `Δ_M v = -N/2` there. Let `V(τ)` be the area of `{v>τ}`; by hypothesis `V(τ) = ν(τ) = 4π(1-e^{2τ/N})` on `I = (½log t₁, ½log t₂)`. With `h(x) = x(4π-x)` and `g = cν/√h(ν)`, `g² = (N²/4)(u^{-1/N}-1)` at `τ = v`. For `φ ≥ 0` smooth with compact support in `I`:
   (i) `∫φ(v)|∇v|² = c∫φ(τ)V(τ)dτ` (Green with `Φ(v)`, `Φ' = φ`, `Φ = 0` below `I`; `setLIntegral_comp_mul_sq_le` in `Monotonicity/Geometry/Morse.lean` is the inequality `≤`, enough; no Sard).
   (ii) `∫φ(v)g(v)|∇v| ≥ ∫φ(τ)g(τ)√h(V(τ))dτ`: coarea and the isoperimetric inequality. For Morse functions it is in `Morse.lean` (`lintegral_mul_enorm_mgradient_eq`, `hasSmoothBoundary_superlevel`); for `v` take the Morse approximations of `exists_isMorseC2On_near` (`C²` close) and pass to the limit: gradients converge uniformly on the compact set, areas at a.e. `τ`.
   (iii) `∫φ(v)g(v)² = ∫φ g²(-ν')dτ` (law of `v` on `{v∈I}`), `-ν' = h(ν)/(cν)`.
   Sum: `∫φ(v)(|∇v|-g(v))² ≤ ∫φ(cν - 2cν + cν) = 0`. By continuity `|∇v| = g(v)` on `{v∈I}`.
   The lemmas of `Morse.lean` are private: copy the needed ones into a new file of ConcStab with a provenance line, or make them public in `Monotonicity/` (say it in its README).
4. **`supDensity_eq_one_of_norm_sq_eq`.** On a ball in `V`, `P ≠ 0`: holomorphic `S` with `S^N = P`, `S'/S = P'/(NP)`. The hypothesis becomes `|(1+|z|²)S' - z̄S|² = (1+|z|²)-|S|²`; expand and divide by `1+|z|²`: `|S-zS'|²+|S'|² = 1`. Two holomorphic functions with `|F|²+|G|²` constant are constant (Laplacian `4(|F'|²+|G'|²) = 0`; or maximum principle). So `S'' = 0`, `S = α+βz`, `|α|²+|β|² = 1`, `P = (α+βz)^N` everywhere (identity theorem) and `sup u = 1` (at infinity if `α = 0`).
5. **`exists_superlevel_ne`.** Suppose equality on `(t₁,t₂)`. `P` has `N` zeros on the sphere: rotate one to infinity, so that the new polynomial has degree `< N` (`exists_natDegree_blochShift_lt` in MR4929479's BlochModel, for the library's `rotatePolynomial`); `T` and `μ` do not change. `{t₁<u<t₂}` is open and nonempty (`u` continuous, tends to `0`, `sup u = T ≥ t₂`). 3 and 4 give `T = 1`.
## H2 `Main`
Single polynomial = family `![P]`: `famDensity_single`, `famSup = supDensity`, `famSuperlevel = superlevel`.
- `concentration_le`: normalize `P` (`concentration` is invariant under scaling), E5. `integral_sub_eq`: total integrals. `lemma2_1`: D3.
- `lemma2_2`: `μ` is monotone, so differentiable a.e.; where it is, `ψ' ≥ 0` is (26). The other two parts: C.
- `lemma2_3`: `ts = crossing`; `ts < T` because `μ` is continuous (H2), `μ(T) = 0 < μ₀(T)`. The inequalities at `ts`: continuity. Uniqueness: two crossing points `ts < ts'` give `μ = μ₀` on `[ts,ts']`, against H5. `lemma2_3_bound`: a crossing point is in the set of `crossing`; E2.
- `lemma2_4`: `σ = μ(t₀)`; `σ > 0` as `t₀ < T`; `σ < 1`: `u` takes values `< t₀` on an open set, because `P` has a zero or degree `< N` (or by H4: if `u ≥ t₀` everywhere then `P` has no zeros, so it is constant and `u → 0` at infinity). `∫_{u>t₀}u = ∫₀¹min(μ,σ)`. `∫_{ts}^1 = ∫_{crossing}^1` by uniqueness.
- `theorem1_1`: E5, `D² = 2(1-√T) ≤ 2(1-T)`. If `m(Ω) = 1` the factor is `0` and it is (1). `proposition1_1`: F5. `theorem1_2`: G4.
