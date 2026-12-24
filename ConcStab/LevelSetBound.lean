/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.HarmonicEstimates
public import ConcStab.RadialTaylor

/-!
# Lemma 2.1: the measure of the superlevel sets near the maximum

Steps 1, 3 and 5 of the proof, for normalized families.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]}

/-- Step 1: if the supremum `T` is attained at `0`, then
`u ≤ (T - ε² + 2√T ε h) / (1 + |z|²)^N + ε²`, with `ε² = 1 - T` and `h` as in Step 2. -/
theorem IsNormalizedFamily.exists_density_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) :
    ∃ q : ℕ → ℂ, ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1 ∧ ∀ z, famDensity N R z ≤
      (famSup N R - (1 - famSup N R) + 2 * √(famSup N R) * √(1 - famSup N R) * harmPart N q z) /
        (1 + ‖z‖ ^ 2) ^ N + (1 - famSup N R) := by
  sorry

/-- The measure of a set contained in `{r e^{iθ} : r² / (1 + r²) ≤ Z(θ)}`. -/
theorem chordalMeasure_le_of_radial {E : Set ℂ} {Z : ℝ → ℝ} (hZ : Continuous Z)
    (hZ0 : ∀ θ, 0 ≤ Z θ) (hE : ∀ (r θ : ℝ), 0 < r → (r * Complex.exp (θ * Complex.I) : ℂ) ∈ E →
      r ^ 2 / (1 + r ^ 2) ≤ Z θ) :
    chordalMeasure.real E ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Z θ := by
  sorry

/-- The end of Step 5: `1 - ((t - x) / (T - x))^(1/N) ≤ (1 + (4 / t) x) (1 - (t / T)^(1/N))`. -/
theorem one_sub_div_rpow_le (hN : N ≠ 0) {t T x : ℝ} (ht : 0 < t) (htT : t ≤ T) (hx : 0 ≤ x)
    (hxt : x ≤ t / 2) :
    1 - ((t - x) / (T - x)) ^ (1 / (N : ℝ)) ≤
      (1 + 4 / t * x) * (1 - (t / T) ^ (1 / (N : ℝ))) := by
  sorry

/-- **Lemma 2.1**, for normalized families. The constants do not depend on `N`. -/
theorem exists_famSuperlevel_le {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ T₀ ∈ Ioo t₀ 1, ∃ C₀ > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 → IsNormalizedFamily N R →
      T₀ ≤ famSup N R → ∀ t ∈ Icc t₀ (famSup N R),
        famSuperlevel N R t ≤ (1 + C₀ * (1 - famSup N R)) *
          (1 - (t / famSup N R) ^ (1 / (N : ℝ))) := by
  sorry

end ConcStab
