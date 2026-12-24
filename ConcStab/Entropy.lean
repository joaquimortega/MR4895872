/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Concentration

/-!
# The generalized Wehrl entropy (Theorem 1.2), for normalized families
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {Φ : ℝ → ℝ}

/-- The rightSlope of `Φ`: its right derivative, a monotone function on `(0, 1)`. -/
noncomputable def rightSlope (Φ : ℝ → ℝ) (t : ℝ) : ℝ := derivWithin Φ (Ioi t) t

/-- `Φ'` is monotone on `(0, 1)`. -/
theorem IsEntropyFunction.monotoneOn_rightSlope (hΦ : IsEntropyFunction Φ) :
    MonotoneOn (rightSlope Φ) (Ioo 0 1) := by
  sorry

/-- Since `Φ` is not linear, `Φ'(a) < Φ'(b)` for some `0 < a < b < 1`. -/
theorem IsEntropyFunction.exists_rightSlope_lt (hΦ : IsEntropyFunction Φ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ rightSlope Φ a < rightSlope Φ b := by
  sorry

/-- The layer cake formula for `Φ(u)`, on any measure space. -/
theorem IsEntropyFunction.integral_comp_eq (hΦ : IsEntropyFunction Φ) {X : Type*}
    [MeasurableSpace X] {ν : Measure X} {u : X → ℝ}
    (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) (hui : Integrable u ν) (hi : Integrable (fun x ↦ Φ (u x)) ν) :
    IntervalIntegrable (fun t ↦ rightSlope Φ t * ν.real {x | t < u x}) volume 0 1 ∧
      ∫ x, Φ (u x) ∂ν = ∫ t in (0 : ℝ)..1, rightSlope Φ t * ν.real {x | t < u x} := by
  sorry

/-- The comparison of two distribution functions `μ`, `ν` of total mass `1` that cross once, at
`ts`: `∫ Φ' (ν - μ)` is at least `(Φ'(b) - Φ'(a))` times one of the two tails. -/
theorem IsEntropyFunction.le_integral_rightSlope_mul (hΦ : IsEntropyFunction Φ) {μ ν : ℝ → ℝ}
    {ts a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hts : ts ∈ Ioc (0 : ℝ) 1)
    (hμ : IntervalIntegrable μ volume 0 1) (hν : IntervalIntegrable ν volume 0 1)
    (hΦμ : IntervalIntegrable (fun t ↦ rightSlope Φ t * μ t) volume 0 1)
    (hΦν : IntervalIntegrable (fun t ↦ rightSlope Φ t * ν t) volume 0 1)
    (heq : ∫ t in (0 : ℝ)..1, μ t = ∫ t in (0 : ℝ)..1, ν t)
    (h1 : ∀ t ∈ Ioo 0 ts, ν t ≤ μ t) (h2 : ∀ t ∈ Ioo ts 1, μ t ≤ ν t)
    (hδa : δ ≤ ∫ t in a..1, (ν t - μ t)) (hδb : δ ≤ ∫ t in b..1, (ν t - μ t)) :
    (rightSlope Φ b - rightSlope Φ a) * δ ≤ ∫ t in (0 : ℝ)..1, rightSlope Φ t * (ν t - μ t) := by
  sorry

/-- **Theorem 1.2** for normalized families. -/
theorem IsEntropyFunction.exists_one_sub_famSup_le (hΦ : IsEntropyFunction Φ) :
    ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 → IsNormalizedFamily N R →
      1 - famSup N R ≤ C * (-((N + 1) * ∫ z, Φ (famDensity N R z) ∂chordalMeasure) -
        wehrlEntropy N Φ 1) := by
  sorry

end ConcStab
