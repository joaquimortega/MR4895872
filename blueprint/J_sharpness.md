# J. `Sharpness` (Section 5)
1. **`isEntropyFunction_xlogx`**: `Real.convexOn_mul_log`, `Real.continuous_mul_log`; not linear: values at `1` and `1/2`.
2. **`proposition5_1`.** `p ε = (1+εz)/√(1+ε²/N)`, `c_ε = 1+ε²/N`.
   *`D_N`*: let `e = ε²/N ≤ 1`, `X = Nr²`, so `εr = √(eX)`; `(1+r²)^N ≥ 1+X+X²/4` as `(N-1)/(2N) ≥ 1/4`. **Claim** `(1+√(eX))² ≤ (1+e)(1-e²/256)(1+X+X²/4)`. Since `(1+e)(1+X)-(1+√(eX))² = (√X-√e)²`, it is `(√X-√e)²+(1+e)X²/4 ≥ (e²/256)(1+e)(1+X+X²/4)`.
   If `X ≥ e/4`: `e² ≤ 16X²`, `e²X ≤ 4X²`, `e²X² ≤ X²`, so `(e²/256)(1+X+X²/4) ≤ X²(1/16+1/64+1/1024) ≤ X²/4`. If `X < e/4`: `(√X-√e)² ≥ e/4` and the right side is `≤ (e²/256)·2·(1+1/4+1/64) ≤ e/64`. So `1-T ≥ e²/256`, `D² ≥ 1-T`, `D ≥ ε²/(16N)`.
   *Entropy*: `S = (N+1)(A+B-C)` as in the paper: `A` and `B` exact. For `C`: the circle mean of `|1+w|²log|1+w|²`, `|w| = r`, is `≥ 2r²-r⁴` for all `r`. (The paper uses the Taylor series of `log` and gets `2r²` for `r < 1`; the lower bound is enough.) `r ≤ 1`: average `(1+a)log(1+a) ≥ a+a²/2-a³/6`, `a = |1+w|²-1`; the mean is `≥ 2r²-r⁴/2-r⁶/6`. `r ≥ 1`: Jensen, `(1+r²)log(1+r²) ≥ 2r²-r⁴`. Then `C ≥ c_ε⁻¹(2ε²/(N(N+1)) - 2ε⁴/((N-1)N(N+1)))`; `c' = 5` is enough.
3. **`entropy_exponent_sharp`**: 2 and `ε → 0`: `ε^{2α} ≤ C_N ε⁴` is false for `α < 2`.
4. **`P_ε = √(1-ε²)+ε e₂`** (used twice). `D² ≥ ε²`: with `x = r²/(1+r²)`, `α² = (1-x)^N`, `β² = C(N,2)x²(1-x)^{N-2}`: `u ≤ (√(1-ε²)α+εβ)²`, `1-α² ≥ β²+Nx(1-x)^{N-1}`, `αβ = √C(N,2) x(1-x)^{N-1}`. `u ≤ 1-ε²` for `ε² ≤ 1/3`: `2ε√C(N,2) ≤ √2εN ≤ √(1-ε²)N`. Deficit in a centred disc: `e₀ ⊥ e₂` there, so `deficit = ε²(1-c₂/c₀) ≤ ε²`, `c_j` the concentration of `e_j`.
   **`deficit_exponent_sharp`**: `ε ≤ D ≤ c ε^{2α}`, `2α > 1`; `deficit ≥ 0` by (1).
   **`measure_factor_sharp`**: `ℓ = 1/2`: `1-c₂ = (N+1)C(N,2)∫_{1/2}^1x²(1-x)^{N-2}dx ≤ N(N+1)2^{-N}`, `c₀ ≥ 7/8`, so `1-c₂/c₀ ≤ 2N(N+1)2^{-N}`, so `ε² ≤ K(1-c/2)^{-(N+1)}C N²2^{-N}ε²`; `(1/2)/(1-c/2) < 1`; `N → ∞`.
5. **`asymmetry_exponent_sharp`.** `Ω_η = {x ≤ ℓ-η} ∪ {ℓ < x ≤ ℓ+η}`, `ℓ+η ≤ 1/2`, `η ≤ ℓ`. (`N = 0`: the deficit is `0`, read from the integral.) `deficit N 1 Ω_η ≤ C_N η²` (`u₀` is Lipschitz in `x`). `asymmetry ≥ η/ℓ·(1/2)`: if `z` and `-z` are both in the chordal disc of measure `ℓ` and centre `a`, add `|z∓a|² ≤ ℓ(1+|a|²)(1+|z|²)`: `|z|²+|a|² ≤ ℓ(1+|a|²)(1+|z|²)`, i.e. `x-ℓ ≤ |a|²(ℓ-(1-x)) ≤ 0`, false for `ℓ < x ≤ 1/2`. So at most half of the ring `{ℓ<x≤ℓ+η}` is in `D`: `m(Ω_η\D) ≥ η/2`. Hence `η ≤ C η^{2α}`: false.

## Implementation notes
- Proposition 5.1, entropy: the circle mean is replaced by the mean over `w, iw, -w, -iw`, which agrees with it up to order 3 (`le_mean4_mul_log`); for `|w| ≥ 1` the tangent line of `t log t` replaces Jensen. One has `S(p_ε) - S(1) = e/(1+e) + log(1+e) - (N+1) C` before the bound of `C`.
- `D_N(P_ε) ≥ ε`: directly `(a + ε √C y)² ≤ a² (1+y)^N` with `y = |z|²`, `a² = 1-ε²`.
- `measure_factor_sharp`: the tail is bounded pointwise, `1 - c₂ ≤ 4 (N+1)³ 2^{-N}`.
