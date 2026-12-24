/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Main
public import ConcStab.PolySpaceInner

/-!
# Operators (Section 6)

Theorems 6.1 and 6.2. The exponent of `1 - m(Ω)` in Theorem 6.1 is `-(N + 1)` (the paper prints
`N + 1`), and the extremal operator is `Π_1 = kernelProj N 0`, not the identity.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ}

/-- (43), (44): the spectral decomposition of `ρ`. The weights are included in the polynomials. -/
theorem IsDensityOperator.exists_family {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ) : ∃ R : Fin (N + 1) → PolySpace N,
      IsNormalizedFamily N (fun j ↦ (R j : ℂ[X])) ∧
      (∀ i j, i ≠ j → polyInner N (R i) (R j) = 0) ∧
      (∀ q, ρ q = ∑ j, polyInner N q (R j) • R j) ∧
      ∀ z, opDensity N ρ z = famDensity N (fun j ↦ (R j : ℂ[X])) z := by
  sorry

/-- The density operator `∑ w_j ⟨·, P_j⟩ P_j` of a mixed state; the `P_j` need not be orthogonal. -/
theorem isDensityOperator_of_sum {k : ℕ} {w : Fin k → ℝ} {R : Fin k → PolySpace N}
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hR : ∀ j, polyNorm N (R j) = 1)
    {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : ∀ q, ρ q = ∑ j, ((w j : ℂ) * polyInner N q (R j)) • R j) : IsDensityOperator N ρ := by
  sorry

/-- For a pure state `ρ = ⟨·, P⟩ P` the function `u` is the one of `P`. -/
theorem opDensity_pure {P : PolySpace N} {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : ∀ q, ρ q = polyInner N q P • P) (z : ℂ) : opDensity N ρ z = density N P z := by
  sorry

/-- `Π_{κ_{N,a}}` is the orthogonal projection on the normalized reproducing kernel. -/
theorem kernelProj_apply (a : ℂ) (q : PolySpace N) :
    kernelProj N a q = polyInner N q (normKernelMem N a) • normKernelMem N a := by
  sorry

/-- The trace norm of the difference of a pure state and a coherent state. -/
theorem schattenNorm_pure_sub {P : PolySpace N} (h1 : polyNorm N P = 1)
    {ρ : PolySpace N →ₗ[ℂ] PolySpace N} (hρ : ∀ q, ρ q = polyInner N q P • P) (a : ℂ) :
    schattenNorm 1 (ρ - kernelProj N a) = 2 * √(1 - density N P a) := by
  sorry

/-- `‖ρ - Π_{κ_{N,a}}‖₁ ≤ 2 √(1 - u(a))`. -/
theorem IsDensityOperator.schattenNorm_sub_le {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ) (a : ℂ) :
    schattenNorm 1 (ρ - kernelProj N a) ≤ 2 * √(1 - opDensity N ρ a) := by
  sorry

/-- The concentration of an operator is at most the one of `Π_1` in the disc. -/
theorem IsDensityOperator.opDeficit_nonneg (hN : N ≠ 0) {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ) {Ω : Set ℂ} (h0 : 0 < chordalMeasure Ω) : 0 ≤ opDeficit N ρ Ω := by
  sorry

/-- **Theorem 6.1.** -/
theorem theorem6_1 : ∃ c > 0, ∀ (N : ℕ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) (Ω : Set ℂ), N ≠ 0 →
    IsDensityOperator N ρ → MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      opKernelDist N ρ ≤
        √(c * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ * opDeficit N ρ Ω) ∧
      asymmetry Ω ≤ c * (1 - chordalMeasure.real Ω) ^ (-(3 * (N + 1) / 2 : ℝ)) /
        chordalMeasure.real Ω * √(opDeficit N ρ Ω) := by
  sorry

/-- **Theorem 6.2.** -/
theorem theorem6_2 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ) : ∃ c > 0, ∀ (N : ℕ)
    (ρ : PolySpace N →ₗ[ℂ] PolySpace N), N ≠ 0 → IsDensityOperator N ρ →
      opKernelDist N ρ ^ 2 ≤
        c * (opWehrlEntropy N Φ ρ - opWehrlEntropy N Φ (kernelProj N 0)) := by
  sorry

end ConcStab
