/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Operators
public import ConcStab.Riesz.Main

/-!
# The localization operator and its Schatten norms (Section 7)
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ} {Ω : Set ℂ} {A : PolySpace N →ₗ[ℂ] PolySpace N}

/-- The localization operator exists and is unique. -/
theorem exists_isLocalization (N : ℕ) (Ω : Set ℂ) : ∃! A, IsLocalization N Ω A := by
  sorry

/-- `⟨L_Ω p, q⟩ = (N + 1) ∫_Ω p q̄ / (1 + |z|²)^N dm`: `L_Ω p` is the orthogonal projection of
`χ_Ω p` on `𝒫_N`, and `L_Ω` is self-adjoint and positive. -/
theorem IsLocalization.polyInner_apply (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω)
    (p q : PolySpace N) :
    polyInner N (A p) q = (N + 1) * ∫ z in Ω, (p : ℂ[X]).eval z * conj ((q : ℂ[X]).eval z) /
      ((1 + ‖z‖ ^ 2) ^ N : ℝ) ∂chordalMeasure := by
  sorry

/-- The eigenvalues of `L_Ω` are positive if `m(Ω) > 0`. -/
theorem IsLocalization.eigenvalue_pos (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω)
    (h0 : 0 < chordalMeasure Ω) {x : ℂ} (hx : x ∈ A.charpoly.roots) : 0 < x.re ∧ x.im = 0 := by
  sorry

/-- `‖L_Ω‖ = sup C_{N,Ω}`. -/
theorem IsLocalization.opNorm_eq (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω) :
    opNorm N A = ⨆ p : PolySpace N, concentration N Ω p := by
  sorry

/-- `‖L_Ω‖` is the largest eigenvalue. -/
theorem IsLocalization.isGreatest_opNorm (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω) :
    IsGreatest {x : ℝ | (x : ℂ) ∈ A.charpoly.roots} (opNorm N A) := by
  sorry

/-- The norm of `L_Ω` is largest for the discs. -/
theorem IsLocalization.opNorm_le (hN : N ≠ 0) (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω)
    {B : PolySpace N →ₗ[ℂ] PolySpace N}
    (hB : IsLocalization N (centredDisc (chordalMeasure.real Ω)) B) : opNorm N A ≤ opNorm N B := by
  sorry

/-- `‖L_Ω‖₁ = (N + 1) m(Ω)`. -/
theorem IsLocalization.schattenNorm_one (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω) :
    schattenNorm 1 A = (N + 1) * chordalMeasure.real Ω := by
  sorry

/-- The Hilbert-Schmidt norm of `L_Ω`. -/
theorem IsLocalization.schattenNorm_two_sq (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω) :
    schattenNorm 2 A ^ 2 = (N + 1) ^ 2 * ∫ w in Ω, ∫ ζ in Ω,
      ‖1 + w * conj ζ‖ ^ (2 * N) / ((1 + ‖ζ‖ ^ 2) ^ N * (1 + ‖w‖ ^ 2) ^ N)
        ∂chordalMeasure ∂chordalMeasure := by
  sorry

/-- The Hilbert-Schmidt norm of `L_Ω` is largest for the discs. -/
theorem IsLocalization.schattenNorm_two_le (hA : IsLocalization N Ω A) (hΩ : MeasurableSet Ω)
    {B : PolySpace N →ₗ[ℂ] PolySpace N}
    (hB : IsLocalization N (centredDisc (chordalMeasure.real Ω)) B) :
    schattenNorm 2 A ≤ schattenNorm 2 B := by
  sorry

end ConcStab
