/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs

/-!
# The Bargmann-Fock space

Norms, pointwise bounds, kernels and density of the polynomials in `ℱ²`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {f g : ℂ → ℂ}

/-- Polynomials belong to the Fock space. -/
theorem memFock_polynomial (P : ℂ[X]) : MemFock fun z ↦ P.eval z := by
  sorry

/-- The constant `1` has norm `1`. -/
theorem fockNorm_one : fockNorm (fun _ ↦ 1) = 1 := by
  sorry

/-- The Fock space is closed under subtraction. -/
theorem MemFock.sub (hf : MemFock f) (hg : MemFock g) : MemFock fun z ↦ f z - g z := by
  sorry

/-- The Fock space is closed under multiplication by constants. -/
theorem MemFock.const_mul (hf : MemFock f) (c : ℂ) : MemFock fun z ↦ c * f z := by
  sorry

/-- The triangle inequality, in the form of a Lipschitz estimate. -/
theorem abs_fockNorm_sub_le (hf : MemFock f) (hg : MemFock g) :
    |fockNorm f - fockNorm g| ≤ fockNorm fun z ↦ f z - g z := by
  sorry

/-- The pointwise bound `|f(z)|² e^{-π|z|²} ≤ ‖f‖²`. -/
theorem MemFock.fockDensity_le (hf : MemFock f) (z : ℂ) : fockDensity f z ≤ fockNorm f ^ 2 := by
  sorry

/-- The normalized kernels belong to the Fock space and have norm `1`. -/
theorem memFock_fockKernel (a : ℂ) : MemFock (fockKernel a) ∧ fockNorm (fockKernel a) = 1 := by
  sorry

/-- Polynomials are dense in the Fock space. -/
theorem MemFock.exists_polynomial (hf : MemFock f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], fockNorm (fun z ↦ f z - P.eval z) < ε := by
  sorry

/-- The analogue of Lemma 3.1: `D(f)² = 2 (1 - sup |f(z)| e^{-π|z|²/2})`. -/
theorem MemFock.fockKernelDist_sq (hf : MemFock f) (h1 : fockNorm f = 1) :
    fockKernelDist f ^ 2 = 2 * (1 - √(⨆ z, fockDensity f z)) := by
  sorry

/-- The infimum in the definition of `D(f)` is a minimum. -/
theorem MemFock.exists_fockKernelDist_eq (hf : MemFock f) (h1 : fockNorm f = 1) :
    ∃ (a : ℂ) (θ : ℝ), fockKernelDist f =
      fockNorm fun z ↦ f z - Complex.exp (θ * Complex.I) * fockKernel a z := by
  sorry

/-- `D` is Lipschitz with constant `1`. -/
theorem abs_fockKernelDist_sub_le (hf : MemFock f) (hg : MemFock g) :
    |fockKernelDist f - fockKernelDist g| ≤ fockNorm fun z ↦ f z - g z := by
  sorry

/-- `C_{Ω*}(1) = 1 - e^{-ℓ}`. -/
theorem fockConcentration_planeDisc_one {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    fockConcentration (planeDisc ℓ) (fun _ ↦ 1) = 1 - Real.exp (-ℓ) := by
  sorry

end ConcStab
