# Notebook — MR4895872, Stability of the concentration inequality on polynomials

Page and equation numbers are those of the published PDF ("Page n of 35"). The corrected paper is `fixed/stability_concentration_fixed.pdf`; there the equation numbers are larger by one from (4) on, because of the new form of Prop. 1.1, and different from (31) on.

## 1. Errata and gaps
1. **(14), p. 7.** `|Q'|² ≤ N²|z|²(1+|z|²)^N` misses a factor 2: `n²·C(N,n) ≤ N²·n/(n-1)·C(N,n-2)` and `n/(n-1) ≤ 2`. At `z→0` the sup of `|Q'|²` is `2N(N-1)|z|²`,
   so (14) is false for `N ≥ 3`. Correct: `|∂_r h| ≤ √2 N r (1+r²)^{N/2}`. Then (17) has `√2√T ε` and (18) must be `ε² + √2·√T ε ≤ t₀/2`.
2. **p. 9, before (23).** `√2 ≤ log 4` is false (1.414 > 1.386). With the corrected (18) the bound is `≤ 1 ≤ log 4`.
3. **(24), p. 9.** The factor `N` must not be there: `|∂_ss r_s| ≤ C T ε² t₀⁻³ r_s`. With the printed `N` the constant of Lemma 2.1 would depend on `N`.
4. Lemma 2.1: `C₀`, `T₀` must not depend on `N` (used in Lemmas 2.3 and 2.5); say it in the statement.
5. p. 10: mean value `∫ h(r₀e^{iθ})dθ = 2π h(0)`, not `2π r₀ h(0)`; the last constants `2·(1/t)` (p. 10) and `1+2ε²/t₀` (p. 11) should be `4/t`, `1+4ε²/t₀`. The power of `1+r₀²` in `M'(0)` is `N+1`, not `N+2` (harmless).
6. Lemma 2.2: `μ` need not be differentiable at every `t` (critical values); (26) holds for almost every `t`.
7. Lemma 2.4, proof: Case 1 is `t₀ < t*` (printed `t₀ > t*`); `s₀ > s*` is right, and so is Case 2. "Arguing as in the previous case": there is no previous case. p. 14, Case 2: one `dt` is `ds`.
8. Lemma 2.5: `T₂ ∈ (T₁, 1)`, not `(T₀, T₁)`; `γ` depends on `N`, so `c₁` must be chosen uniformly: `γ(t) ≥ t - 2C₀ log(1/t)`.
9. **(2), Lemma 3.1: `min` must be `inf`.** For `P = z^N`, `D_N = 0` is not attained (maximum at infinity). Same for `D_N[ρ]`. "WLOG the supremum is attained at 0" needs rotations that can send infinity to 0.
10. Theorem 1.1 second form, Prop. 1.1 and Theorem 6.1: need `m(Ω) < 1`.
11. p. 4: `ρ = √π r/√(1-πr²)` (extra `π` in the denominator). `𝒟_r(z)` is a Euclidean disc only if it does not contain infinity.
12. Prop. 1.1, proof: `𝒜 ≤ 1/m(Ω) ≤ C K ε/m(Ω) ≤ C K^{3/2}δ^{1/2}/m(Ω)`: the last display lacks `1/m(Ω)`. Case `δ = 0` needs `γ > 0` arbitrary.
13. Theorem 1.2, Case 3: "implies `t₀ > T`" should be `t₀ < T`. End: `D_N² ≤ 2(1-T)`, "≤ 1" is not true and not needed.
14. Section 4: the kernel is `e^{π z ζ̄}` (also p. 3); weight `e^{-π|z|²}` in the inner product; `f_a` is `κ_a`; `δ(P,Ω)` is `δ(f,Ω)` in Cor. 4.1; `|Ω| < ∞` is needed.
15. **Lemma 4.2, second limit: gap.** For each fixed centre the limit gives only `limsup 𝒜_m(Ω^N) ≤ 𝒜(Ω)`; the corollary uses the other inequality. Repair: discs far away do not meet `Ω_R`; the others have Euclidean radius → ρ.
16. Lemma 4.4: the last bracket is `(N+1)/N·(1+π|z|²/N)^{-2} - 1`, not `… - e^{-π|z|²}`; factor `(N+1)/N` missing.
17. **Lemma 4.4, Cor. 4.2: `S_Φ` can be `+∞`** (Φ ~ -1/|log x| at 0); the difference then has no meaning. Lemma 4.4: assume `S_Φ(1) < ∞`. Cor. 4.2: assume `S_Φ(f) < ∞`; then `S_Φ(1) < ∞` follows, because `|{|f|²e^{-π|z|²} > t}| ≥ log(1/t)` for small `t`. The density argument needs distribution functions (no continuity of `S_Φ`).
18. Section 5: "cannot replace `D(f)²` by `D(f)^α` with `α > 2`" should be `α < 2`.
19. **Theorem 6.1: the exponent of `(1-m(Ω))` must be `-(N+1)`**, not `N+1`.
20. **Section 6: "ρ = 1, the identity operator" is wrong**: the extremal operator is the projection `Π_1 = Π_{κ_{N,0}}` (for `ρ = I/(N+1)`, `C_{N,Ω}[ρ] = m(Ω)`).
21. **Section 6: for operators `u` can be constant** (`ρ = I/(N+1)`): then `μ` jumps, there is no `t₀` with `μ(t₀) = m(Ω)`, and Lemma 2.3 fails. Repair: generalized inverse of `μ`.
22. p. 20, Case 3: `t₂` is not defined; it is `t₀`. (The paper also prints `t₀ > T`, wrong: see 13.)
23. p. 31: `Δ_M log v ≥ -2πN` should be `Δ_M v ≥ -2πN`. (The `P_j(z)²` inside the supremum is right: `sup_θ |∑ e^{iθ_j}w_j P_j²| = ∑ w_j|P_j|²`.)
24. p. 16: `dz` for `dm(z)` in the proof of Theorem 1.1. p. 9: `ζσ)` for `ζ(σ)`.
25. **Corollary 4.1, second part: gap.** Prop. 1.1 has the factor `1/m(Ω)`, and `m(Ω^N) ~ |Ω|/N`, so its right side grows like `N` when `N → ∞`: the corollary does not follow from it.
    Repair: keep the exponent `N` in Step 2 of the proof of Prop. 1.1 (the paper uses `1-q^N ≥ 1-q`) and the factor `√u₀` in (33): `|u-Tu₀| ≤ 2ε√u₀+ε²`. The same proof gives, with `K = (1-m(Ω))^{-(N+1)}`,
    `𝒜_m(Ω) ≤ C K (1 + 1/((N+1)m(Ω))) δ^{1/2}`. It implies Prop. 1.1, and in the limit `𝒜(Ω) ≤ C e^{|Ω|}(1+1/|Ω|)δ^{1/2} ≤ 2C e^{3|Ω|/2}/|Ω|·δ^{1/2}`.
26. p. 5 (and p. 19, "If `T = 1`, then…"): "`T = 1` only when `P` is a unimodular constant times a normalized reproducing kernel" is false for `P = z^N` (supremum at infinity). Same cause as 9. In Theorem 1.2 `D_N(P) = 0` is what is needed, and it is true.
27. p. 7, "If `N ≥ 4`": `N²∑_{n≥4}C(N-2,n-4)|z|^{2(n-2)}` needs a constant (`n²/((n-2)(n-3)) ≤ 8`). The final bound of `|Q''|²` is right.
28. p. 8: "`E_s ⊂ E_{s'}` for `s < s'`" is false (`∂_s r_s` has the sign of `h`). It is not used.
29. Lemma 2.4 needs `t₀ < T`: for `t₀ ≥ T`, (28) is `0/0`.
30. p. 15, end of Lemma 2.5: `c₁(T₂-T₁)` must be `c₁(T₂-T₁)/2` (the bound has `1/(N+1)`, the claim `1/N`).
31. p. 5: `μ₀(T)` should be `μ₀(t)`.
32. p. 16, (33): only `Tu₀-u ≤ 2ε` is proved; the second inclusion on p. 17 and (37) need `|Tu₀-u| ≤ 2ε` (same proof).
33. **p. 32, Prop. 1.1 for operators: false step.** `2√T∑√w_j a_j ≤ 2(∑w_j a_j²)^{1/2}` fails for more than one `j` (example with `N = 2`, `w = (0.99, 0.01)`: `0.394 > 0.281`). Repair: Cauchy-Schwarz before the bound, `∑w_j a_j b_j ≤ (∑w_j a_j²)^{1/2}(∑w_j b_j²)^{1/2}`, `(∑w_j b_j²)^{1/2} ≤ √T+√u ≤ 2√T`.
34. p. 25, Section 5: the sharpness of the exponent in Prop. 1.1 cannot be inherited from the Fock space, by 25. A direct example (`asymmetry_exponent_sharp`) repairs it.
35. p. 24, Lemma 4.3: the functions decrease with `N`, so monotonicity alone does not allow to interchange limit and supremum; uniform decay at infinity is needed.
36. Misprints of Sections 4-7. p. 25: in `u_N`, `P^N(z)` is `P(z)` after the change of variables. p. 27: `ι_M` diverges for `M = 1`, so `M ≥ 2`; the bound of `C_{2,ε}` is for `|C_{2,ε}|`. p. 22: the second limit of Lemma 4.2 needs `|Ω| > 0`. p. 30: `∑P_j(0)P_j'(0) = 0` lacks `w_j` (and a conjugate).
    p. 31: `|∂_r h̃|` lacks `√2` (as 1); entry (2,1) of the matrix is `-⟨P^⊥,κ⟩⟨κ,P⟩`. p. 33: `∑_{i=0}^n` is `∑_{i=0}^N`; `0 < λ_0` needs `m(Ω) > 0`. p. 34: `φ(t) = (1-t²)^N` against `(1-πt²)^N` for the same `d`; `K = (N+1)²` is not defined.

## 2. Departures of the formalization
- Lemma 2.3, uniqueness of `t*`: the paper quotes the equality case of the isoperimetric inequality from [Fra23]. Here equality in Cauchy-Schwarz on the level sets gives `|∇v|² = g(v)²` on an open set; with `S = P^{1/N}` this is `|S-zS'|²+|S'|² = 1`, so `S = az+b` and `P` is a kernel. The bound of `t*`: the estimate of Lemma 2.5 is used, not the formula of the paper.
- Theorem 1.2: the monotone function `ψ-1` replaces the concavity of `H`, because `μ` can jump for families.
- Lemma 2.2: the paper takes (26) from [Fra23]. Here the comparison theorem of MR4929479 is applied to `∑|P_j|²/(1+|z|²)^s` with real `s > N`, and `s → N`; in this way no smoothness is needed at the north pole.
- Prop. 5.1: a lower bound of the means over `w, iw, -w, -iw` replaces the Taylor series of `log` on circles.
- Lemma 4.3: the uniform decay comes from `F_N ≤ u·exp(x²/(2N))`, `x = π|w|²` (see 35).
- Corollary 4.1: the second inequality follows from the first one by algebra, and only the statement on the asymmetry needs that `Ω` is measurable. The same for Theorem 1.1.
- Theorem 7.1 is proved (the paper quotes it), by two-point symmetrization and compactness.
- Prop. 1.1: Brenier's map is replaced by the product coupling of the two sets.
- Lemma 2.1: Taylor's formula for each θ, then integration in θ (no differentiation under the integral).
  The curves `r_s(θ)` come from the monotonicity of the function in `r`, not from the implicit function theorem, and Taylor's bound from two monotonicity arguments.
- Theorem 7.1: the class of functions with a given law is defined by the integrals of bounded continuous functions, so that it is visibly closed. The layer cake is used after the monotone limit in the kernel.
- Section 7: the localization operator is built from an orthonormal basis; no exchange of integrals is needed.

## 3. Simplifications found (not used)
- Lemma 2.1 without the implicit function theorem: `ζ ↦ (1-ζ)^{-N}` is convex; it is enough to test (19) at `ζ₀ + c·h(r₀e^{iθ}) + Cε²ζ₀`; only (14) is needed, not (15).
