# G. `Entropy`: Theorem 1.2 for families
1. **Slope.** `ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior`, `ConvexOn.monotoneOn_rightDeriv`. `Φ(x) = ∫₀ˣΦ'`: with `G = Φ-λx`, `λ = Φ'(1/2)`, use `intervalIntegral.integrableOn_deriv_right_of_nonneg` (for `-G` on `[0,1/2]`, `G` on `[1/2,1]`) and `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` on the closed intervals. If `Φ'` were constant on `(0,1)`, `Φ` would be linear: `exists_rightSlope_lt`.
2. **`integral_comp_eq`.** `λ = Φ'(1/2)`, `G(x) = Φ(x)-λx = ∫₀ˣ(Φ'-λ)`; the integrand is `≤ 0` before `1/2`, `≥ 0` after. `lintegral_comp_eq_lintegral_meas_lt_mul` (every measure, `AEMeasurable u`) for `|Φ'(t)-λ|1_{u(x)>t}` on `t<1/2` and `t>1/2`: the first integral is `∫|G(min(u,1/2))|dν`, finite because it is `|G(u)|` where `u ≤ 1/2`, and `ν{u>1/2} < ∞`; the second is `∫(G(u)-G(1/2))1_{u>1/2}`, finite. Add `λ∫u = λ∫₀¹ν{u>t}dt`.
3. **`le_integral_rightSlope_mul`** (the proof of the paper, three cases). If `ts = 1`: `ν ≤ μ` on `(0,1)` with equal integrals, so `ν = μ` a.e., the right side is `0` and `δ ≤ 0`. If `ts < 1` subtract `Φ'(ts)∫(ν-μ) = 0`; the integrand `(Φ'(t)-Φ'(ts))(ν-μ)` is `≥ 0`. `b ≤ ts`: keep `(0,a)`, where `Φ'(ts)-Φ'(t) ≥ Φ'(b)-Φ'(a)`, and `∫₀ᵃ(μ-ν) = ∫_a^1(ν-μ)`. `ts ≤ a`: keep `(b,1)`. `a < ts < b`: keep both.
4. **`exists_one_sub_famSup_le`.** `a, b` from 1; `μ = famSuperlevel`, `ν = μ₀`, `ts = crossing`; C5 with `t₀ = a` and `t₀ = b` and the constant of E3 gives `δ = c(1-T)/N` (C5 contains the cases of the paper). 2 for `u` and for `density N 1` on the probability `m` (`Φ` is bounded on `[0,1]`). `(N+1)/N ≥ 1`. `wehrlEntropy N Φ 1`: `polyNorm N 1 = 1`.
## Implementation notes

- The layer cake of step 2 is one private lemma `layer_cake` for `∫₀ʸg`, `g ≥ 0` supported in `(0,1)`, applied
  to `slopeBelow = (λ-Φ')1_{(0,1/2)}`, `slopeAbove = (Φ'-λ)1_{(1/2,1)}` and `1_{(0,1)}` (the last one gives the
  linear term).
- Step 3: the two tails of the case `ts < 1` are `mul_le_integral_left` and `mul_le_integral_right`.
- Step 4: the identity `∫Φ'(ν-μ) = ∫Φ(u₀) - ∫Φ(u)` is `IsEntropyFunction.integral_rightSlope_mul_sub`.
