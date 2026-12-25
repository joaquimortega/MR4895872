# M. `Localization` (Section 7)
1. `exists_isLocalizationOp`: expand `(1+zw̄)^N`: `localizationFun` is the polynomial `∑_n (N+1)C(N,n)(∫_Ω w̄ⁿp(w)/(1+|w|²)^N dm)zⁿ`, linear in `p`. Uniqueness: polynomials with equal values.
2. `polyInner_apply`: Fubini and the reproducing formula A2. Hence `A` is symmetric and `⟨Ap,p⟩ = (N+1)∫_Ω|p|²/(1+|z|²)^N ≥ 0`, `> 0` for `p ≠ 0` if `m(Ω) > 0` (finitely many zeros).
3. `eigenvalue_pos`, `isGreatest_opNorm`: `exists_eigenbasis` (K0). `opNorm_eq`: `sup‖Ap‖/‖p‖ = sup⟨Ap,p⟩/‖p‖²` for a positive symmetric operator; the right side is `sup C_{N,Ω}(p)`. `opNorm_le`: (1), and the value for the disc is attained at `1`.
4. `schattenNorm_one`: sum of eigenvalues = trace = `(N+1)∫_Ω k(w,w)/(1+|w|²)^N dm`.
5. `schattenNorm_two_sq`: `∑λ_j² = trace(A²)`; `trace(A²) = ∑_n⟨A(Ae_n),e_n⟩`; `polyInner_apply` once, the definition of `localizationFun` once, and `sum_eval_mul`: the integral of the statement, in the same order, without Fubini. For `schattenNorm 2`: `(∑|λ|²)^{1/2}`, `^2` cancels (the sum is `≥ 0`).
6. `schattenNorm_two_le`: `|1+wζ̄|²/((1+|w|²)(1+|ζ|²)) = 1-chordalDist²`; `φ(r) = (1-r²/4)^N` on `[0,2]`, `0` after; `chordalDist = ½ dist` on the unit sphere (`dist_sphereOfComplex`, `map_sphereOfComplex_chordalMeasure`). `f = g` = indicator of the image of `Ω`; the indicator of the cap of `Ω*` around the south pole is its rearrangement. Theorem 7.1, `n = 2`. Names: `Continuous.measurableEmbedding`, `injective_sphereOfComplex`, `range_sphereOfComplex`, `map_sphereOfComplex_eq_normSphereMeasure`. Pole `e = sphereOfComplex 0`. For `ℓ = 1` the cap is the whole sphere, equal to the image of `centredDisc 1` up to a null set.

## Implementation notes

- Items 1-2: the operator is `p ↦ ∑ (N+1)⟨p,e_n⟩_Ω e_n` for an orthonormal basis, evaluated with `sum_eval_mul`; `polyInner_apply` follows without Fubini.
- Item 3: the largest eigenvalue is computed once, in `IsLocalizationOp.exists_max`, from three facts on an operator that is diagonal in an orthonormal basis (`apply_eq_sum_of_diagonal`, `polyNorm_apply_le_of_diagonal`, `re_polyInner_apply_le_of_diagonal`).
- Item 6: the rearrangement is the indicator of the image of `centredDisc ℓ` also for `ℓ = 1` (the north pole is the farthest point, so it stays decreasing); no separate case. The profile is `(max 0 (1 - r²/4))^N`. The identification of the sphere with the plane is `AnalysisToolkit.map_sphereOfComplex_eq_normSphereMeasure`.
