# F. `Asymmetry`: Proposition 1.1 for families
`σ = m(Ω)`, `K = (1-σ)^{-(N+1)} ≥ 1`, `b = (1-σ)^N`, `ε² = 1-T`, `δ = famDeficit`. By E5, `ε² ≤ C₁Kδ`.

1. **`measure_level_eq_zero`.** `{u = t}` is the zero set of the real polynomial `F(x,y) = ∑|P_j(x+iy)|² - t(1+x²+y²)^N`. If `F ≠ 0`: `MvPolynomial.volume_setOfPred_eval_eq_zero` (`TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus`, compiled), and `m ≪ volume`. If `F = 0`, `u ≡ t`, then `t = ∫u = 1/(N+1) = T`: excluded.
2. **`abs_density_sub_le`** (33), stronger. With `R_j = P_j - p_{j0}`: `u - Tu₀ = u₀(2Re∑p̄_{j0}R_j + ∑|R_j|²)`, `u₀∑|R_j|² ≤ ∑‖R_j‖² = ε²` (A3), `|∑p̄_{j0}R_j| ≤ √T(∑|R_j|²)^{1/2}`. So `|u-Tu₀| ≤ 2√T ε√u₀ + ε²`. (The paper: `≤ 2ε`. That is not enough for Corollary 4.1, NOTEBOOK 25.)
3. **`asymmetry_le_of_rotation`.** `φ = chordalRotation a b` is an isometry of `chordalDist` and preserves `m`. `setDist m (φ⁻¹Ω) Ω* = setDist m Ω (φ(Ω*))`, and `φ(Ω*)` is, up to a null set, `{w | chordalDist (φ 0) w² ≤ σ} = chordalDisc (φ 0) √(σ/π)`. If `φ 0 = ∞` (`a = 0`), `φ(Ω*)` is the disc at infinity; it is the limit in measure of discs `chordalDisc z_n √(σ/π)`, `z_n → ∞` (`chordalDist z_n w → chordalDist ∞ w = (1+|w|²)^{-1/2}`, dominated convergence, circles are null): the infimum is `≤` the limit. The set in `asymmetry` is nonempty and bounded below by `0`.
4. **`asymmetry_le_inv`.** For one disc `D` of measure `σ`: `m(Ω\D)+m(D\Ω) ≤ 1`. 
5. **`exists_asymmetry_le`.** Normal form (A6): replace `R` by its rotation, `Ω` by `φ⁻¹Ω`; `famDeficit` does not change; by 3 it suffices to bound `setDist m Ω Ω*`, `Ω* = {u₀ ≥ b}`. `C` denotes absolute constants, `η = ε b^{-1/2}`. As `b⁻¹ ≤ K`: `η ≤ (C₁Kδ)^{1/2}K^{1/2} = C Kδ^{1/2}`.
   *Trivial regime*: if `η ≥ c₀` (`c₀` a small absolute constant) then `Kδ^{1/2} ≥ c`, and `𝒜 ≤ 2 ≤ C Kδ^{1/2}`. From now on `η < c₀`; so `ε < c₀`, `T > 1/2 ≥ 1/(N+1)`.
   *Step 1.* By 1, `μ` is continuous: there is `t_Ω∈(0,T)` with `μ(t_Ω) = σ`; `A = {u > t_Ω}` (the paper has `≥`; same up to a null set). E4 for `A`, and (1): `d := ∫_A u - ∫_Ω u ≤ ∫_{Ω*}u₀ - ∫_Ω u = (1-K⁻¹)δ/(N+1)`. With `s = √u₀`, `f_± = Ts²±(2εs+ε²)`: `f_-(s) ≤ u ≤ f_+(s)`, both increasing in `s` for `s ≥ √b/2 ≥ 2ε`. Comparing measures, `f_-(√b) ≤ t_Ω ≤ f_+(√b)`: if `t_Ω < f_-(√b)`, by continuity `{u₀ > b-κ} ⊆ A` for some `κ > 0`, a set of measure `> σ`; the other side is the same (`0 < σ < 1`). Hence **(36')** `u₀ ≥ b(1-Cη)` on `A`, `u₀ ≤ b(1+Cη)` off `A`. The ring `{b(1-y) ≤ u₀ ≤ b(1+y)}`, `y ≤ 3/4`, has measure `≤ b^{1/N}((1+y)^{1/N}-(1-y)^{1/N}) ≤ C y/N`.
   *Step 2, coupling instead of the transport map.* `X = A\Ω`, `Y = Ω\A`, `M = m(X) = m(Y)`; if `M = 0` skip. `π = M⁻¹ m|_X × m|_Y` has marginals `m|_X`, `m|_Y`; `d = ∫(u(z)-u(w))dπ` with integrand `≥ 0`. `B = {(z,w) : u₀(w) < (1-λ)u₀(z)}`, `0 < λ < 1/2`, `λ ≥ C₂η`. (The paper defines `B` by `|w|² > |z|²+C_Ωγ`; it is the same kind of set, but this one keeps `N`.) On `B`: `u(z)-u(w) ≥ Tλu₀(z) - 4ε√u₀(z) - 2ε² ≥ u₀(z)(λ/2 - Cη) ≥ λb/8`. So `π(B) ≤ 8d/(λb) ≤ 8δ/(λb(N+1))`.
   *Step 3.* If `(z,w) ∉ B`: `b(1-Cη)(1-λ) ≤ u₀(w) ≤ b(1+Cη)`: `π(Bᶜ) ≤ C(λ+η)/N ≤ Cλ/N`. So `M ≤ C(δ/(λb)+λ)/N`.
   *Choice*: `λ = C₃(Kδ)^{1/2}b^{-1/2}`, with `C₃` such that `λ ≥ C₂η`. If `λ ≥ 1/2`, `Kδ^{1/2} ≥ c`: trivial regime. Else `M ≤ (C/N)Kδ^{1/2}`. If `δ = 0`: `ε = d = 0`, `π(B) = 0` for all `λ`; `λ → 0` gives `M = 0`.
   *Step 4.* `m(Ω△Ω*) ≤ 2M+m(A△Ω*)`, `A△Ω*` is in the ring with `y = Cη`: `≤ Cη/N`. Divide by `σ`; `1/N ≤ 2/(N+1)`.
6. **`inv_pow_mul_one_add_le`**, for Prop. 1.1 and Theorem 6.1: `K ≤ K^{3/2}`, `1 ≤ 1/σ`, `1/((N+1)σ) ≤ 1/σ`; `K^{3/2} = (1-σ)^{-3(N+1)/2}`.

## Implementation notes
- The facts on the chordal discs (their measure, `asymmetry_le_setDist`, `asymmetry_bounds`) are in `ConcStab/ChordalDiscs.lean`.
- Step 1: `μ` takes the value `σ` by the intermediate value theorem; the two bounds of the level `t_Ω` are two lemmas.
  (36') holds with `C = 13` for `η ≤ 1/1000`; the ring `{b(1-y) ≤ u₀ ≤ b(1+y)}`, `y ≤ 3/4`, has measure `≤ 5y/N`.
- Steps 2 and 3 use the product `m|_X × m|_Y` without normalizing: `M² ≤ M (8d/(λb) + 5y/N)`.
- The choice of `λ` in step 4 is a lemma on real numbers (`le_of_forall_lam`). Trivial regime: `K √δ ≥ 1/(4000 C₃)`,
  `C₃ = 64 √C₁ + 1`.
- In `asymmetry_le_of_rotation`, if `a = 0` the discs are centred at `n ∈ ℕ`; no separate case for `σ = 0` is needed.
