/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Concentration

/-!
# The closeness of the set to a disc (Proposition 1.1), for normalized families

Deviation from the paper: the transport map between `A_Ω \ Ω` and `Ω \ A_Ω` given by Brenier's
theorem is replaced by the product coupling of the two sets.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]}

/-- The level sets of `u` are null sets, unless `u` is constant. -/
theorem IsNormalizedFamily.measure_level_eq_zero (hR : IsNormalizedFamily N R)
    (hT : 1 / (N + 1 : ℝ) < famSup N R) (t : ℝ) :
    chordalMeasure {z | famDensity N R z = t} = 0 := by
  sorry

/-- (33), with both signs: `|u - T u₀| ≤ 2ε`, if the supremum is attained at `0`. -/
theorem IsNormalizedFamily.abs_density_sub_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (z : ℂ) :
    |famDensity N R z - famSup N R * density N 1 z| ≤ 2 * √(1 - famSup N R) := by
  sorry

/-- The asymmetry is at most the distance to any rotation of the disc `Ω*`, also if the centre of
the rotated disc is the point at infinity. -/
theorem asymmetry_le_of_rotation {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (h0 : 0 < chordalMeasure Ω)
    {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    asymmetry Ω ≤ setDist chordalMeasure (chordalRotation a b ⁻¹' Ω)
      (centredDisc (chordalMeasure.real Ω)) := by
  sorry

/-- `𝒜_m(Ω) ≤ 1 / m(Ω)`. -/
theorem asymmetry_le_inv {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (h0 : 0 < chordalMeasure Ω) :
    asymmetry Ω ≤ (chordalMeasure.real Ω)⁻¹ := by
  sorry

/-- **Proposition 1.1** for normalized families. -/
theorem exists_asymmetry_le : ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ), N ≠ 0 →
    IsNormalizedFamily N R → MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      asymmetry Ω ≤ C * (1 - chordalMeasure.real Ω) ^ (-(3 * (N + 1) / 2 : ℝ)) /
        chordalMeasure.real Ω * √(famDeficit N R Ω) := by
  sorry

end ConcStab
