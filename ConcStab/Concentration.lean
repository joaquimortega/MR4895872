/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.LevelSetBound
public import ConcStab.Isoperimetry

/-!
# The concentration inequality and its stability

The universal bound of Lemma 2.3, Lemma 2.5, Lemma 3.1 and Theorem 1.1, for normalized families.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]} {P : ℂ[X]}

/-- The deficit of a normalized family. -/
noncomputable def famDeficit (N : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ) : ℝ :=
  1 - (N + 1) * (∫ z in Ω, famDensity N R z ∂chordalMeasure) /
    (1 - (1 - chordalMeasure.real Ω) ^ (N + 1))

/-- The deficit of one polynomial. -/
theorem famDeficit_single (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) (Ω : Set ℂ) :
    famDeficit N ![P] Ω = deficit N P Ω := by
  sorry

/-- **Lemma 2.3**, the universal bound of the crossing point, for families with `T < 1`. -/
theorem exists_crossing_le : ∃ Ts ∈ Ioo (0 : ℝ) 1, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 →
    IsNormalizedFamily N R → famSup N R < 1 → crossing N (famSuperlevel N R) ≤ Ts := by
  sorry

/-- **Lemma 2.5** for normalized families. -/
theorem exists_le_rightMass : ∃ C ∈ Ioo (0 : ℝ) 1, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 →
    IsNormalizedFamily N R →
      C / N * (1 - famSup N R) ≤ rightMass N (famSuperlevel N R) := by
  sorry

/-- The integral of `u` on a set of measure `σ` is at most `∫_0^1 min (μ t) σ dt`. -/
theorem IsNormalizedFamily.setIntegral_le (hR : IsNormalizedFamily N R) (Ω : Set ℂ) :
    ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤
      ∫ t in (0 : ℝ)..1, min (famSuperlevel N R t) (chordalMeasure.real Ω) := by
  sorry

/-- The deficit is not negative, that is, (1) for families. -/
theorem IsNormalizedFamily.famDeficit_nonneg (hN : N ≠ 0) (hR : IsNormalizedFamily N R)
    {Ω : Set ℂ} (hΩ : 0 < chordalMeasure Ω) : 0 ≤ famDeficit N R Ω := by
  sorry

/-- **Theorem 1.1** for normalized families: `1 - T ≤ C (1 - m(Ω))^(-(N+1)) δ`. -/
theorem exists_one_sub_famSup_le : ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ), N ≠ 0 →
    IsNormalizedFamily N R → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      1 - famSup N R ≤ C * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ * famDeficit N R Ω := by
  sorry

/-- **Lemma 3.1.** -/
theorem kernelDist_sq (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    kernelDist N P ^ 2 = 2 * (1 - √(supDensity N P)) := by
  sorry

end ConcStab
