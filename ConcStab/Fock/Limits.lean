/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Fock.Basic
public import ConcStab.Concentration

/-!
# The limit `N → ∞` (Lemmas 4.1, 4.2, 4.3)
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {P : ℂ[X]} {Ω : Set ℂ}

/-- The change of variables `z = √(π/N) w`. -/
theorem integral_rescale {N : ℕ} (hN : N ≠ 0) (F : ℂ → ℝ) (Ω : Set ℂ) :
    (N : ℝ) * ∫ z in rescaleSet N Ω, F ((√(N / Real.pi) : ℝ) * z) ∂chordalMeasure =
      ∫ w in Ω, F w / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2 := by
  sorry

/-- **Lemma 4.1.** -/
theorem lemma4_1 (P Q : ℂ[X]) :
    Tendsto (fun N : ℕ ↦ polyInner N (rescale N P) (rescale N Q)) atTop
      (𝓝 (∫ z, P.eval z * conj (Q.eval z) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ))) := by
  sorry

/-- **Lemma 4.1**, for the norms. -/
theorem lemma4_1_norm (P : ℂ[X]) :
    Tendsto (fun N : ℕ ↦ polyNorm N (rescale N P)) atTop (𝓝 (fockNorm fun z ↦ P.eval z)) := by
  sorry

/-- `N m(Ω^N) → |Ω|`. -/
theorem tendsto_mul_chordalMeasure_rescaleSet (hfin : volume Ω ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ N * chordalMeasure.real (rescaleSet N Ω)) atTop (𝓝 (volume.real Ω)) := by
  sorry

/-- **Lemma 4.2**, first limit. -/
theorem lemma4_2 (hfin : volume Ω ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ (1 - chordalMeasure.real (rescaleSet N Ω)) ^ (N + 1)) atTop
      (𝓝 (Real.exp (-volume.real Ω))) := by
  sorry

/-- **Lemma 4.2**, second limit. -/
theorem lemma4_2_asymmetry (hΩ : MeasurableSet Ω) (h0 : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ asymmetry (rescaleSet N Ω)) atTop (𝓝 (lebAsymmetry Ω)) := by
  sorry

/-- **Lemma 4.3**, first limit. -/
theorem lemma4_3 (h1 : fockNorm (fun z ↦ P.eval z) = 1) (Ω : Set ℂ) :
    Tendsto (fun N : ℕ ↦ concentration N (rescaleSet N Ω) (rescale N P)) atTop
      (𝓝 (fockConcentration Ω fun z ↦ P.eval z)) := by
  sorry

/-- The limit of the distribution functions. It is used in Lemma 4.4 and in Corollary 4.2. -/
theorem tendsto_mul_superlevel (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    ∀ᵐ t : ℝ, 0 < t → Tendsto (fun N : ℕ ↦ (N + 1) *
      superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t) atTop
      (𝓝 (volume.real {z | t < fockDensity (fun z ↦ P.eval z) z})) := by
  sorry

/-- A bound of the distribution functions that does not depend on `N`. -/
theorem exists_mul_superlevel_le (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Ioc (0 : ℝ) 1, (N + 1) *
      superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t ≤
        K * Real.log (K / t) := by
  sorry

/-- **Lemma 4.3**, second limit. -/
theorem lemma4_3_kernelDist (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    Tendsto (fun N : ℕ ↦
      kernelDist N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P)) atTop
      (𝓝 (fockKernelDist fun z ↦ P.eval z)) := by
  sorry

end ConcStab
