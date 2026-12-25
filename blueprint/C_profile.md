# C. `Profile`: one-dimensional facts (Lemmas 2.2-2.4, key estimate of Theorem 1.2)
Only real analysis. `ψ(t) = (1-μ(t))/t^{1/N}` is nondecreasing on `(0,T)`; `(μ-μ₀)/t^{1/N} = 1-ψ`. `μ`, `μ₀` are monotone, bounded, so interval integrable.

1. **`integral_modelSuperlevel`**: `∫₀¹(1-t^{1/N}) = 1 - N/(N+1)`.
2. **`antitoneOn_integral_div`**: substitute `τ = ts`: the quotient is `∫₀¹ s^{1/N}(1-ψ(ts)) ds`, and `1-ψ(ts)` decreases in `t`.
3. **Crossing.** `t* = sSup {t∈(0,1) | μ₀ ≤ μ}`. The set is not empty: else `μ < μ₀` on `(0,1)` and `∫μ < ∫μ₀`, but both are `1/(N+1)`. On `[T,1)`, `μ = 0 < μ₀`, so `t* ≤ T`. If `t < t*` there is `s > t` in the set, `s < T`, `1-ψ(t) ≥ 1-ψ(s) ≥ 0`. After `t*`: definition; at `t = 1` both are `0`. `rightMass_eq`: total integral of `μ-μ₀` is `0`.
4. **`rightMass_le` (Lemma 2.4).** Generalized inverse `u*(s) = |{t∈(0,1) : s < μ(t)}|`, for `s∈(0,1)`: `s < μ(t)` for `t < u*(s)`, `μ(t) ≤ s` for `t > u*(s)`; `u* ≤ T`. **`ρ(s) = u*(s)/(1-s)^N` is nondecreasing**: let `s < s'`, `a = u*(s) ≥ a' = u*(s')`. If `a = a'`, clear. Else for `a' < t' < t < a`: `1-μ(t') ≥ 1-s'`, `1-μ(t) < 1-s`, and `ψ(t') ≤ ψ(t)` give `(1-s')/t'^{1/N} ≤ (1-s)/t^{1/N}`; let `t' ↓ a'`, `t ↑ a`: `a/(1-s)^N ≤ a'/(1-s')^N`. (If `a' = 0` the inequality fails as `t' → 0` with `1-s' > 0`, so `a' > 0`.)
   Fubini: `I(σ) := ∫₀¹ min(μ,σ)dt = ∫₀^σ u*`. Model: `I₀(σ) = ∫₀^σ(1-s)^N ds = (1-(1-σ)^{N+1})/(N+1)`. Let `D(σ) = I₀(σ)-I(σ) = ∫₀^σ(1-s)^N(1-ρ(s))ds`; `D(1) = 0`. Let `s* = 1 - t*^{1/N}`: `ρ ≤ 1` for `s < s*`, `ρ ≥ 1` for `s > s*`, and `rightMass = D(s*)` (area between the graphs of `μ` and `μ₀`; prove `∫_{t*}^1 μ = ∫₀^{1}(u*(s)-t*)⁺ds`, the same for `μ₀`).
   The claim is `D(s*) ≤ (1-σ)^{-(N+1)}·D(σ)/((N+1)I₀(σ))`.
   *Case `σ ≤ s*`* (paper: `t₀ ≥ t*`): `D(σ)/I₀(σ)` is the mean of the nonincreasing `1-ρ` on `(0,σ)` for the weight `(1-s)^N`, so it is `≥ D(s*)/I₀(s*) ≥ (N+1)D(s*)`.
   *Case `σ > s*`*: `D(σ) = ∫_σ^1(1-s)^N(ρ-1)`; the mean of the nondecreasing `ρ-1` on `(σ,1)` is at least that on `(s*,1)`: `D(σ)/(1-σ)^{N+1} ≥ D(s*)/(1-s*)^{N+1} ≥ D(s*)`; and `(N+1)I₀(σ) ≤ 1`.
5. **`exists_le_integral_sub`.** `F(t) = ∫_t^1(μ₀-μ) = ∫₀^t(μ-μ₀)`. Use `μ₀(t) ≥ (1-t)/N` (Bernoulli). Take `c = min(C t₀², C t₀(1-t₀)/2, (1-t₀)²/8)`.
   (i) `t₀ ≤ t*`: by 2, `F(t₀)/t₀^{1+1/N} ≥ F(t*)/t*^{1+1/N} ≥ rightMass` (`t* = T`: by continuity of `F`), and `t₀^{1+1/N} ≥ t₀²`.
   (ii) `t₀ > t*`, `T ≤ (1+t₀)/2`: `F(t₀) ≥ ∫_{(1+t₀)/2}^1 μ₀ ≥ (1-t₀)²/(8N)`.
   (iii) `t₀ > t*`, `T > (1+t₀)/2`: `ψ-1` is nondecreasing and ≥ 0 on `(t*,T)`, so `∫_{t₀}^T(μ₀-μ) ≥ t₀·∫_{t₀}^T(ψ-1) ≥ t₀(T-t₀)/(T-t*)·∫_{t*}^T(ψ-1) ≥ t₀((1-t₀)/2)∫_{t*}^T(μ₀-μ)`; add `∫_T^1 μ₀`. (The paper uses that `H(s) = ∫_s^1(μ₀-μ)` is concave; `μ` can jump for families, so the monotone function `ψ-1` replaces `μ₀'-μ' ≥ 0`.)
## Implementation notes

- `u*(s) = sSup {t ∈ (0,1) | s < μ t}` (not a measure of a set). No separate `I₀(σ) = ∫min(μ₀,σ)`: only
  `I₀(σ) = ∫₀^σ(1-s)^N` is used, and `D(s*) = rightMass` is computed by splitting `∫min(μ,s*)` at `t*`.
- Step 4: the two cases are one statement, `IsProfile.integral_invGap_mul_le`, for
  `invGap = (1-s)^N - u*`: its mean with the weight `(1-s)^N` on `(b,c)` is at most that on `(a,b)`. It is
  applied to `(0,σ,s*)` if `σ ≤ s*` and to `(s*,σ,1)` if `s* < σ`.
- Step 5: (ii) is the tail bound `IsProfile.sq_div_le_integral_sub`, `∫_a^1(μ₀-μ) ≥ (1-a)²/(2N)` for `a ≥ T`,
  which Lemma 2.5 uses too. In (iii) the function `ψ-1` is `ratioExcess`, and
  `(T-t₀)∫_{t*}^T ≤ ∫_{t₀}^T` (since `T - t* ≤ 1`) is used without the quotient.
