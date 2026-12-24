/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Riesz.Polarization

/-!
# The Riesz rearrangement inequality on the sphere (Theorem 7.1)

The paper quotes it from Baernstein's book. The proof here is by two-point symmetrization and the
theorem of Arzelà and Ascoli.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {n : ℕ}

/-- Every measurable function has a symmetric decreasing rearrangement. -/
theorem exists_isSymmRearrangement (hn : n ≠ 0) (e : Sph n) {f : Sph n → ℝ≥0∞} (hf : Measurable f) :
    ∃ fs, IsSymmRearrangement e f fs := by
  sorry

/-- The Riesz inequality for Lipschitz functions and a bounded kernel. -/
theorem riesz_lipschitz (hn : n ≠ 0) {e : Sph n} {f g fs gs : Sph n → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ENNReal.ofReal (fs x))
    (hgs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (g x)) fun x ↦ ENNReal.ofReal (gs x))
    (hfs0 : ∀ x, 0 ≤ fs x) (hgs0 : ∀ x, 0 ≤ gs x)
    {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) (hφ0 : ∀ t, 0 ≤ φ t) :
    ∫ x, ∫ y, f x * g y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n ≤
      ∫ x, ∫ y, fs x * gs y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n := by
  sorry

/-- **Theorem 7.1**, the Riesz rearrangement inequality on the sphere `𝕊^n`, `n ≥ 1`. -/
theorem theorem7_1 (hn : n ≠ 0) {e : Sph n} {f g fs gs : Sph n → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hfs : IsSymmRearrangement e f fs) (hgs : IsSymmRearrangement e g gs)
    {φ : ℝ → ℝ≥0∞} (hφ : AntitoneOn φ (Ici 0)) :
    ∫⁻ x, ∫⁻ y, f x * g y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n ≤
      ∫⁻ x, ∫⁻ y, fs x * gs y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n := by
  sorry

end ConcStab
