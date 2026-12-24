/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Fock.Limits
public import ConcStab.Main

/-!
# Quantitative estimates in the Bargmann-Fock space (Corollaries 4.1 and 4.2, Lemma 4.4)

Deviations from the paper. `S_Φ` can be `+∞`: in Lemma 4.4 the entropy of the constant `1` must be
finite, and in Corollary 4.2 the entropy of `f` (if it is `+∞` there is nothing to prove).
Corollary 4.2 follows from the limits of the distribution functions, since `S_Φ` is not continuous.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- **Corollary 4.1**, first part, in its two forms. -/
theorem corollary4_1 : ∃ c > 0, ∀ (f : ℂ → ℂ) (Ω : Set ℂ), MemFock f → fockNorm f = 1 →
    MeasurableSet Ω → 0 < volume Ω → volume Ω ≠ ⊤ →
      fockConcentration Ω f ≤
        (1 - c * Real.exp (-volume.real Ω) * fockKernelDist f ^ 2) *
          fockConcentration (planeDisc (volume.real Ω)) (fun _ ↦ 1) ∧
      fockKernelDist f ≤ √(c⁻¹ * Real.exp (volume.real Ω) * fockDeficit f Ω) := by
  sorry

/-- **Corollary 4.1**, second part. -/
theorem corollary4_1_asymmetry : ∃ c > 0, ∀ (f : ℂ → ℂ) (Ω : Set ℂ), MemFock f → fockNorm f = 1 →
    MeasurableSet Ω → 0 < volume Ω → volume Ω ≠ ⊤ →
      lebAsymmetry Ω ≤ c * Real.exp (3 * volume.real Ω / 2) / volume.real Ω *
        √(fockDeficit f Ω) := by
  sorry

/-- **Lemma 4.4**, if the entropy of the constant `1` is finite. -/
theorem lemma4_4 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ)
    (hfin : Integrable fun z : ℂ ↦ Φ (fockDensity (fun _ ↦ 1) z)) {P : ℂ[X]}
    (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    Integrable (fun z : ℂ ↦ Φ (fockDensity (fun z ↦ P.eval z) z)) ∧
      Tendsto (fun N : ℕ ↦ wehrlEntropy N Φ (rescale N P)) atTop
        (𝓝 (fockWehrlEntropy Φ fun z ↦ P.eval z)) := by
  sorry

/-- The analogue in `ℱ²` of the estimate in the proof of Theorem 1.2, and the crossing of the
distribution functions. -/
theorem exists_fock_crossing {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∀ f : ℂ → ℂ, MemFock f → fockNorm f = 1 →
      c * (1 - ⨆ z, fockDensity f z) ≤
        ∫ t in t₀..1, (-Real.log t - volume.real {z | t < fockDensity f z}) ∧
      ∃ ts ∈ Ioc (0 : ℝ) 1,
        (∀ t ∈ Ioo 0 ts, -Real.log t ≤ volume.real {z | t < fockDensity f z}) ∧
        ∀ t ∈ Ioo ts 1, volume.real {z | t < fockDensity f z} ≤ -Real.log t := by
  sorry

/-- **Corollary 4.2**, if the entropy of `f` is finite, that is, if `Φ(|f|² e^{-π|z|²})` is
integrable. If it is `+∞` there is nothing to prove. -/
theorem corollary4_2 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ) :
    ∃ c > 0, ∀ f : ℂ → ℂ, MemFock f → fockNorm f = 1 →
      Integrable (fun z ↦ Φ (fockDensity f z)) →
        Integrable (fun z : ℂ ↦ Φ (fockDensity (fun _ ↦ 1) z)) ∧
        fockKernelDist f ^ 2 ≤ c * (fockWehrlEntropy Φ f - fockWehrlEntropy Φ fun _ ↦ 1) := by
  sorry

end ConcStab
