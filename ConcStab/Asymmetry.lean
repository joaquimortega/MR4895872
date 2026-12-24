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
theorem is replaced by the product coupling of the two sets. The estimates keep the exponent `N` and
the factor `√u₀`, which the paper drops: Corollary 4.1 does not follow from the printed inequality.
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

/-- (33), in a stronger form: `|u - T u₀| ≤ 2 ε √u₀ + ε²`, with `ε² = 1 - T`, if the supremum is
attained at `0`. -/
theorem IsNormalizedFamily.abs_density_sub_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (z : ℂ) :
    |famDensity N R z - famSup N R * density N 1 z| ≤
      2 * √(1 - famSup N R) * √(density N 1 z) + (1 - famSup N R) := by
  sorry

/-- The asymmetry is at most the distance to any rotation of the disc `Ω*`, also if the centre of
the rotated disc is the point at infinity. -/
theorem asymmetry_le_of_rotation {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    asymmetry Ω ≤ setDist chordalMeasure (chordalRotation a b ⁻¹' Ω)
      (centredDisc (chordalMeasure.real Ω)) := by
  sorry

/-- `𝒜_m(Ω) ≤ 1 / m(Ω)`. -/
theorem asymmetry_le_inv (Ω : Set ℂ) :
    asymmetry Ω ≤ (chordalMeasure.real Ω)⁻¹ := by
  sorry

/-- The factor of the paper is larger than the factor of `exists_asymmetry_le`. -/
theorem inv_pow_mul_one_add_le (N : ℕ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ((1 - σ) ^ (N + 1))⁻¹ * (1 + 1 / ((N + 1) * σ)) ≤
      2 * (1 - σ) ^ (-(3 * (N + 1) / 2 : ℝ)) / σ := by
  sorry

/-- **Proposition 1.1** for normalized families, in a stronger form: the factor `1 / m(Ω)` of the
paper is replaced by `1 + 1 / ((N + 1) m(Ω))`. The limit `N → ∞` (Corollary 4.1) needs it. -/
theorem exists_asymmetry_le : ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ), N ≠ 0 →
    IsNormalizedFamily N R → MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      asymmetry Ω ≤ C * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ *
        (1 + 1 / ((N + 1) * chordalMeasure.real Ω)) * √(famDeficit N R Ω) := by
  sorry

end ConcStab
