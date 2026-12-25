# E. `Concentration`: Lemmas 2.3 (bound), 2.5, 3.1, Theorem 1.1
`ε² = 1-T`. Constants from D3 with `t₀ = 1/4`: `T₀`, `C₀`.
1. **Basic estimate (★).** If `T ≥ T₀`, `t∈[1/4,T]`: `T^{-1/N} ≥ 1+ε²/N`, so `μ(t) ≤ (1+C₀ε²)(μ₀(t) - t^{1/N}ε²/N)` and, as `μ₀(t) ≤ log(1/t)/N`, `t^{1/N} ≥ t`: `μ₀(t)-μ(t) ≥ (ε²/N)(t - C₀log(1/t))`. (For the paper's `γ` this lower bound is uniform in `N`.)
2. **`exists_crossing_le`.** Choose `T₁∈(1/4,1)` with `t > C₀log(1/t)` for `t ≥ T₁`; `Ts = max(T₀,T₁)`. If `T < T₀`, `t* ≤ T`. Else `μ < μ₀` on `(T₁,T)` and on `[T,1)`. (The paper solves the inequality of Lemma 2.1 at `t = t*` and gets `t* ≤ C₀/(1+C₀)`. That is correct; (★) is used here because it also serves for Lemma 2.5.)
3. **`exists_le_rightMass`.** Choose `T₂∈(Ts,1)` with `t - C₀log(1/t) ≥ 1/2` on `[T₂,1]`, `T₃ = (1+T₂)/2`. The integrand of `rightMass` is ≥ 0. `T ≥ T₃`: `∫_{T₂}^T ≥ (ε²/2N)(1-T₂)/2`. `T < T₃`: `∫_T^1μ₀ ≥ (1-T)²/(2N) ≥ (1-T₃)(1-T)/(2N)`. `T = 1` is trivial.
4. **`setIntegral_le`**: A4 and `m(Ω∩{u>t}) ≤ min(μ(t), m(Ω))`.
5. **`famDeficit_nonneg`, `exists_one_sub_famSup_le`** (Theorem 1.1): C4 with `σ = m(Ω)`, E3, E4: `(C/N)(1-T) ≤ rightMass ≤ (1-σ)^{-(N+1)}(N+1)^{-1}·famDeficit`. For `(1)`: `D(σ) ≥ 0` (C4: if `σ<1` from `0 ≤ rightMass ≤ …`; `σ = 1`: `I ≤ 1/(N+1)`).
6. **`famDeficit_single`**: A5 and `polyNorm = 1`.
7. **`kernelDist_sq`** (Lemma 3.1): `‖P-e^{iθ}κ_a‖² = 2-2Re(e^{-iθ}⟨P,κ_a⟩)` and `|⟨P,κ_a⟩| = √u(a)`; the best `θ` gives `2-2√u(a)`; then the infimum over `a`.
## Implementation notes

- One level `Ts = max(T₀, 3/4, 1 - 1/(8C₀))` replaces `T₁, T₂`: for `t ∈ [Ts, T]` and `Ts < T`,
  `μ₀(t) - μ(t) ≥ (1-T)/(2N)` (`exists_div_le_modelSuperlevel_sub`). The constant of E3 is `(1-S)/4` with
  `S = max(Ts, bound of E2)`, and the two cases are `T ≥ (1+S)/2` (`le_rightMass_of_le_sup`) and
  `T < (1+S)/2` (`le_rightMass_of_sup_le`).
- `famDeficit_single` does not assume `P.natDegree ≤ N`.
