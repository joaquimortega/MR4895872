/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Main

/-!
# Sharpness (Section 5)

Proposition 5.1 and the optimality of the exponents. The paper deduces the optimality in Theorem 1.1
and Proposition 1.1 from the results in the Fock space of [GGRT24]; here there are direct examples.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- The function `x log x` of the Wehrl entropy `S_N`. -/
noncomputable def xlogx (x : ℝ) : ℝ := x * Real.log x

/-- `x log x` is an entropy function. -/
theorem isEntropyFunction_xlogx : IsEntropyFunction xlogx := by
  sorry

/-- **Proposition 5.1.** -/
theorem proposition5_1 : ∃ c > 0, ∃ c' > 0, ∀ N : ℕ, 2 ≤ N → ∃ p : ℝ → ℂ[X],
    (∀ ε, (p ε).natDegree ≤ N ∧ polyNorm N (p ε) = 1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      c / N * ε ^ 2 ≤ kernelDist N (p ε) ∧
      wehrlEntropy N xlogx (p ε) - wehrlEntropy N xlogx 1 ≤ c' / N ^ 2 * ε ^ 4 := by
  sorry

/-- In Theorem 1.2, `D_N(P)²` cannot be replaced by `D_N(P)^α` with `α < 2`. -/
theorem entropy_exponent_sharp {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (h0 : 0 < α) (hα : α < 2) :
    ¬ ∃ c : ℝ, ∀ P : ℂ[X], P.natDegree ≤ N → polyNorm N P = 1 →
      kernelDist N P ^ α ≤ c * (wehrlEntropy N xlogx P - wehrlEntropy N xlogx 1) := by
  sorry

/-- In Theorem 1.1, `δ^(1/2)` cannot be replaced by `δ^α` with `α > 1/2`. -/
theorem deficit_exponent_sharp {N : ℕ} (hN : 2 ≤ N) {ℓ α : ℝ} (hℓ : ℓ ∈ Ioo (0 : ℝ) 1)
    (hα : 1 / 2 < α) :
    ¬ ∃ c : ℝ, ∀ P : ℂ[X], P.natDegree ≤ N → polyNorm N P = 1 →
      kernelDist N P ≤ c * deficit N P (centredDisc ℓ) ^ α := by
  sorry

/-- In Theorem 1.1, `1 - m(Ω)` cannot be replaced by `1 - c m(Ω)` with `c < 1`. -/
theorem measure_factor_sharp {c : ℝ} (h0 : 0 ≤ c) (hc : c < 1) :
    ¬ ∃ K : ℝ, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), 2 ≤ N → P.natDegree ≤ N → polyNorm N P = 1 →
      MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
        kernelDist N P ^ 2 ≤ K * ((1 - c * chordalMeasure.real Ω) ^ (N + 1))⁻¹ * deficit N P Ω := by
  sorry

/-- In Proposition 1.1, `δ^(1/2)` cannot be replaced by `δ^α` with `α > 1/2`. -/
theorem asymmetry_exponent_sharp {N : ℕ} (hN : N ≠ 0) {ℓ α : ℝ} (hℓ : ℓ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα : 1 / 2 < α) :
    ¬ ∃ c : ℝ, ∀ Ω : Set ℂ, MeasurableSet Ω → chordalMeasure.real Ω = ℓ →
      asymmetry Ω ≤ c * deficit N 1 Ω ^ α := by
  sorry

end ConcStab
