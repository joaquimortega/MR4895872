/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs

/-!
# Distribution functions of the profiles

The part of Section 2 and of the proof of Theorem 1.2 that uses only the distribution function `μ`:
the crossing of `μ` and `μ₀` (Lemma 2.3), Lemma 2.4 and the lower bound of `∫ (μ₀ - μ)`. All is
stated for an abstract function `μ` with the properties of Lemma 2.2. It can have jumps.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- The properties of the distribution function `μ` of `u`, with `T = sup u`. -/
structure IsProfile (N : ℕ) (μ : ℝ → ℝ) (T : ℝ) : Prop where
  ne_zero : N ≠ 0
  mem_Ioc : T ∈ Ioc (0 : ℝ) 1
  antitone : Antitone μ
  nonneg : ∀ t, 0 ≤ μ t
  le_one : ∀ t, μ t ≤ 1
  eq_zero : ∀ t, T ≤ t → μ t = 0
  monotoneOn : MonotoneOn (fun t ↦ (1 - μ t) / t ^ (1 / (N : ℝ))) (Ioo 0 T)
  integral_eq : ∫ t in (0 : ℝ)..1, μ t = 1 / (N + 1)

/-- The crossing point `t*` of `μ` and `μ₀`. -/
noncomputable def crossing (N : ℕ) (μ : ℝ → ℝ) : ℝ :=
  sSup {t ∈ Ioo (0 : ℝ) 1 | modelSuperlevel N t ≤ μ t}

/-- `∫_{t*}^1 (μ₀ - μ) dt`. -/
noncomputable def rightMass (N : ℕ) (μ : ℝ → ℝ) : ℝ :=
  ∫ t in (crossing N μ)..1, (modelSuperlevel N t - μ t)

variable {N : ℕ} {μ : ℝ → ℝ} {T : ℝ}

/-- `∫_0^1 μ₀ = 1 / (N + 1)`. -/
theorem integral_modelSuperlevel (hN : N ≠ 0) :
    ∫ t in (0 : ℝ)..1, modelSuperlevel N t = 1 / (N + 1) := by
  sorry

/-- Lemma 2.2, second part: `(μ - μ₀) / t^(1/N)` does not increase on `(0, T)`. -/
theorem IsProfile.antitoneOn_sub_div (h : IsProfile N μ T) :
    AntitoneOn (fun t ↦ (μ t - modelSuperlevel N t) / t ^ (1 / (N : ℝ))) (Ioo 0 T) := by
  sorry

/-- Lemma 2.2, third part: `∫_0^t (μ - μ₀) / t^(1 + 1/N)` does not increase on `(0, T)`. -/
theorem IsProfile.antitoneOn_integral_div (h : IsProfile N μ T) :
    AntitoneOn (fun t ↦ (∫ τ in (0 : ℝ)..t, (μ τ - modelSuperlevel N τ)) /
      t ^ (1 + 1 / (N : ℝ))) (Ioo 0 T) := by
  sorry

/-- The crossing point lies in `(0, T]`. -/
theorem IsProfile.crossing_mem (h : IsProfile N μ T) : crossing N μ ∈ Ioc 0 T := by
  sorry

/-- `μ ≥ μ₀` before the crossing point. -/
theorem IsProfile.le_of_lt_crossing (h : IsProfile N μ T) {t : ℝ} (ht : t ∈ Ioo 0 (crossing N μ)) :
    modelSuperlevel N t ≤ μ t := by
  sorry

/-- `μ ≤ μ₀` after the crossing point. -/
theorem IsProfile.le_of_crossing_lt (h : IsProfile N μ T) {t : ℝ} (ht : t ∈ Ioc (crossing N μ) 1) :
    μ t ≤ modelSuperlevel N t := by
  sorry

/-- (5) at the crossing point. -/
theorem IsProfile.rightMass_eq (h : IsProfile N μ T) :
    rightMass N μ = ∫ t in (0 : ℝ)..(crossing N μ), (μ t - modelSuperlevel N t) := by
  sorry

/-- **Lemma 2.4**, for a measure `σ ∈ (0, 1)`. Here `∫_0^1 min (μ t) σ dt = ∫_0^σ μ⁻¹(s) ds`, which
is `∫_{u > t₀} u dm` if `σ = μ(t₀)`. -/
theorem IsProfile.rightMass_le (h : IsProfile N μ T) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    rightMass N μ ≤ ((1 - σ) ^ (N + 1))⁻¹ *
      (1 / (N + 1) - (∫ t in (0 : ℝ)..1, min (μ t) σ) / (1 - (1 - σ) ^ (N + 1))) := by
  sorry

/-- The estimate of the proof of Theorem 1.2: `∫_{t₀}^1 (μ₀ - μ)` is at least `c (1 - T) / N`, if
Lemma 2.5 holds for `μ` with the constant `C`; `c` depends only on `t₀` and `C`. -/
theorem exists_le_integral_sub {t₀ C : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hC : 0 < C) :
    ∃ c > 0, ∀ (N : ℕ) (μ : ℝ → ℝ) (T : ℝ), IsProfile N μ T → C / N * (1 - T) ≤ rightMass N μ →
      c / N * (1 - T) ≤ ∫ t in t₀..1, (modelSuperlevel N t - μ t) := by
  sorry

end ConcStab
