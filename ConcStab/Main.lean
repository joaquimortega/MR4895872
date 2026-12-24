/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Rigidity
public import ConcStab.Entropy

/-!
# The main results for polynomials

The lemmas of Section 2, Lemma 3.1, Theorem 1.1, Proposition 1.1 and Theorem 1.2, as in the paper.
All hold for `N ≥ 1` (the paper assumes `N ≥ 2`, since `D_1 = 0`).
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ} {P : ℂ[X]}

/-- (1): the concentration is largest for the discs and the reproducing kernels. -/
theorem concentration_le (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h0 : P ≠ 0) {Ω : Set ℂ}
    (hΩ : 0 < chordalMeasure Ω) :
    concentration N Ω P ≤ concentration N (centredDisc (chordalMeasure.real Ω)) 1 := by
  sorry

/-- (5). -/
theorem integral_sub_eq (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ τ in (0 : ℝ)..t, (modelSuperlevel N τ - superlevel N P τ) =
      ∫ τ in t..1, (superlevel N P τ - modelSuperlevel N τ) := by
  sorry

/-- **Lemma 2.1.** The threshold and the constant do not depend on `N`. -/
theorem lemma2_1 {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ T₀ ∈ Ioo t₀ 1, ∃ C₀ > 0, ∀ (N : ℕ) (P : ℂ[X]), N ≠ 0 → P.natDegree ≤ N → polyNorm N P = 1 →
      T₀ ≤ supDensity N P → ∀ t ∈ Icc t₀ (supDensity N P),
        superlevel N P t ≤ (1 + C₀ * (1 - supDensity N P)) *
          (1 - (t / supDensity N P) ^ (1 / (N : ℝ))) := by
  sorry

/-- **Lemma 2.2.** The inequality (26) holds for almost every `t`. -/
theorem lemma2_2 (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    (∀ᵐ t : ℝ, t ∈ Ioo 0 (supDensity N P) → DifferentiableAt ℝ (superlevel N P) t ∧
      deriv (superlevel N P) t ≤ -(1 / (N * t)) * (1 - superlevel N P t)) ∧
    AntitoneOn (fun t ↦ (superlevel N P t - modelSuperlevel N t) / t ^ (1 / (N : ℝ)))
      (Ioo 0 (supDensity N P)) ∧
    AntitoneOn (fun t ↦ (∫ τ in (0 : ℝ)..t, (superlevel N P τ - modelSuperlevel N τ)) /
      t ^ (1 + 1 / (N : ℝ))) (Ioo 0 (supDensity N P)) := by
  sorry

/-- **Lemma 2.3**, first part: there is exactly one crossing point. -/
theorem lemma2_3 (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1)
    (hT : supDensity N P < 1) : ∃! ts, IsCrossingPoint N P ts := by
  sorry

/-- **Lemma 2.3**, second part: the crossing points are bounded by a universal constant. -/
theorem lemma2_3_bound : ∃ Ts ∈ Ioo (0 : ℝ) 1, ∀ (N : ℕ) (P : ℂ[X]) (ts : ℝ), N ≠ 0 →
    P.natDegree ≤ N → polyNorm N P = 1 → supDensity N P < 1 → IsCrossingPoint N P ts → ts ≤ Ts := by
  sorry

/-- **Lemma 2.4**, for `0 < t₀ < T`. -/
theorem lemma2_4 (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1)
    (hT : supDensity N P < 1) {ts : ℝ} (hts : IsCrossingPoint N P ts) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 (supDensity N P)) :
    ∫ t in ts..1, (modelSuperlevel N t - superlevel N P t) ≤
      ((1 - superlevel N P t₀) ^ (N + 1))⁻¹ *
        (1 / (N + 1) - (∫ z in {z | t₀ < density N P z}, density N P z ∂chordalMeasure) /
          (1 - (1 - superlevel N P t₀) ^ (N + 1))) := by
  sorry

/-- **Lemma 2.5.** -/
theorem lemma2_5 : ∃ C ∈ Ioo (0 : ℝ) 1, ∀ (N : ℕ) (P : ℂ[X]) (ts : ℝ), N ≠ 0 →
    P.natDegree ≤ N → polyNorm N P = 1 → supDensity N P < 1 → IsCrossingPoint N P ts →
      C / N * (1 - supDensity N P) ≤
        ∫ t in ts..1, (modelSuperlevel N t - superlevel N P t) := by
  sorry

/-- **Theorem 1.1**, in its two forms. The second one needs `m(Ω) < 1`. -/
theorem theorem1_1 : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 → P.natDegree ≤ N →
    polyNorm N P = 1 → MeasurableSet Ω → 0 < chordalMeasure Ω →
      concentration N Ω P ≤
        (1 - c * (1 - chordalMeasure.real Ω) ^ (N + 1) * kernelDist N P ^ 2) *
          concentration N (centredDisc (chordalMeasure.real Ω)) 1 ∧
      (chordalMeasure Ω < 1 → kernelDist N P ≤
        √(c⁻¹ * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ * deficit N P Ω)) := by
  sorry

/-- **Proposition 1.1.** -/
theorem proposition1_1 : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 → P.natDegree ≤ N →
    polyNorm N P = 1 → MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      asymmetry Ω ≤ c * (1 - chordalMeasure.real Ω) ^ (-(3 * (N + 1) / 2 : ℝ)) /
        chordalMeasure.real Ω * √(deficit N P Ω) := by
  sorry

/-- **Proposition 1.1** in a stronger form, with `1 + 1 / ((N + 1) m(Ω))` instead of `1 / m(Ω)`. It
is the inequality that passes to the limit `N → ∞`. -/
theorem proposition1_1_refined : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 →
    P.natDegree ≤ N → polyNorm N P = 1 → MeasurableSet Ω → 0 < chordalMeasure Ω →
    chordalMeasure Ω < 1 → asymmetry Ω ≤ c * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ *
      (1 + 1 / ((N + 1) * chordalMeasure.real Ω)) * √(deficit N P Ω) := by
  sorry

/-- **Theorem 1.2.** The constant depends only on `Φ`. -/
theorem theorem1_2 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ) : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]),
    N ≠ 0 → P.natDegree ≤ N → polyNorm N P = 1 →
      kernelDist N P ^ 2 ≤ c * (wehrlEntropy N Φ P - wehrlEntropy N Φ 1) := by
  sorry

end ConcStab
