# K. `Operators` (Section 6)
0. **`PolySpaceInner`** (used here and in M). `polyInner` is linear in the first variable, Mathlib's `inner` in the second. Inside the file use a private reducible `InnerProductSpace.Core ℂ (PolySpace N)` with `inner x y := polyInner N y x` (definite by A0), no global instance. A real quadratic form makes the operator symmetric (polarization). `LinearMap.IsSymmetric.eigenvectorBasis`, `LinearMap.IsSymmetric.roots_charpoly_eq_eigenvalues`, `LinearMap.trace_eq_sum_inner`. `sum_eval_mul`: expand `k_N(·,w)` with `sum_eq` and A2. `sum_norm_polyInner_le`: with the eigenbasis `e'`, `⟨Af_j,f_j⟩ = ∑_i x_i|⟨f_j,e'_i⟩|²`, and `∑_j|⟨f_j,e'_i⟩|² = 1`.
1. **`exists_family`.** `ρ` has an orthonormal eigenbasis `P_j`, `ρP_j = w_jP_j`, `w_j ≥ 0`, `∑w_j = trace = 1`. `R_j = √w_j P_j`. `⟨κ_z, ρκ_z⟩ = ∑|⟨κ_z,R_j⟩|² = famDensity`.
2. `isDensityOperator_of_sum`: `trace(⟨·,P⟩P) = ⟨P,P⟩ = 1`. `opDensity_pure`, `kernelProj_apply`: the reproducing formula A2.
3. **Triangle inequality** in the form needed: let `f` be an eigenbasis of `ρ-Π = ∑w_j(⟨·,P_j⟩P_j-Π)`; then `‖ρ-Π‖₁ = ∑_i|⟨(ρ-Π)f_i,f_i⟩| ≤ ∑_j w_j∑_i|⟨(⟨·,P_j⟩P_j-Π)f_i,f_i⟩| ≤ ∑_j w_j‖⟨·,P_j⟩P_j-Π‖₁` (`sum_norm_polyInner_le`).
4. **`schattenNorm_pure_sub`**: `A = ⟨·,P⟩P-⟨·,κ⟩κ`, `s² = 1-|⟨P,κ⟩|² = 1-u(a)`. `A³ = s²A`, so the eigenvalues are `0`, `±s`; `∑λ_j² = trace A² = 2s²`, so `s∑|λ_j| = 2s²`. (The paper diagonalizes the 2×2 matrix; this is the same computation without a choice of basis.)
5. **`schattenNorm_sub_le`**: 3, 4 and Jensen for the concave square root, as in the paper. From 1: `w_j = ‖R_j‖²`, `P_j = R_j/‖R_j‖` when `R_j ≠ 0`.
6. **Theorems.** `opConcentration N Ω ρ = (N+1)∫_Ω u` as `∫u = 1/(N+1)` (A4); `opDensity (Π₁) = density N 1`, `opDeficit = famDeficit`; E5, F5 and `inv_pow_mul_one_add_le`, G4 for the family 1; `opKernelDist ≤ inf 2√(1-u(a)) = 2√(1-T)`. The jumps of `μ` (`ρ = I/(N+1)`) are already covered by C4 and F5.

## Implementation notes

- `PolySpaceInner` also provides `PolySpace.natDegree_le`, `finrank_polySpace`, `innerLeft`, the calculus of
  `polyInner` on `𝒫_N` (sums, scalars, `polyInner_mul_swap`), Parseval (`IsOrthoBasis.sum_polyInner_mul`,
  `IsOrthoBasis.polyNorm_sq_eq_sum`) and `schattenNorm_nonneg`. The inner product core is private; its
  instances are local.
- Item 4: the two identities for `A` are `cube_sub_projections` and `sum_sq_eigenvalue_sub_projections`.
- Item 5: the normalization of the `R_j` is `IsDensityOperator.exists_pure_decomposition`; for `R_j = 0` the
  unit vector `P_j` is taken to be `κ_{N,0}`.
- `IsDensityOperator.opDeficit_nonneg` does not assume `N ≠ 0`.
