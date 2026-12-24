/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Defs
public import ConcStab.Defs

/-!
# Two-point symmetrization of functions on the sphere

For a unit vector `v`, `reflect v` is the reflection in the hyperplane orthogonal to `v`, and
`polarize v f` takes the larger of the values `f(x)`, `f(R x)` on the side `⟨x, v⟩ ≥ 0`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {n : ℕ}

/-- The reflection of the sphere in the hyperplane orthogonal to the unit vector `v`. -/
noncomputable def reflect (v x : Sph n) : Sph n :=
  ⟨(ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.reflection x, by
    simp⟩

/-- The two-point symmetrization of `f`. -/
noncomputable def polarize (v : Sph n) (f : Sph n → ℝ) (x : Sph n) : ℝ :=
  if 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) then
    max (f x) (f (reflect v x)) else min (f x) (f (reflect v x))

/-- Reflections are isometries. -/
theorem dist_reflect (v x y : Sph n) : dist (reflect v x) (reflect v y) = dist x y := by
  sorry

/-- Reflections are involutions. -/
theorem reflect_reflect (v x : Sph n) : reflect v (reflect v x) = x := by
  sorry

/-- Reflections preserve the area. -/
theorem measurePreserving_reflect (v : Sph n) :
    MeasurePreserving (reflect v) (normSphereMeasure n) (normSphereMeasure n) := by
  sorry

/-- Points on the same side are closer than a point and the reflection of the other. -/
theorem dist_le_dist_reflect {v x y : Sph n}
    (hx : 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))))
    (hy : 0 ≤ inner ℝ (y : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))) :
    dist x y ≤ dist x (reflect v y) := by
  sorry

/-- Two different points are exchanged by a reflection. -/
theorem exists_reflect_eq {x y : Sph n} (hxy : x ≠ y) : ∃ v : Sph n, reflect v x = y ∧
    0 < inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
    ∀ e : Sph n, dist x e < dist y e →
      0 < inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) := by
  sorry

/-- Polarization keeps the distribution function. -/
theorem measure_lt_polarize (v : Sph n) {f : Sph n → ℝ} (hf : Measurable f) (t : ℝ) :
    normSphereMeasure n {x | t < polarize v f x} = normSphereMeasure n {x | t < f x} := by
  sorry

/-- Polarization keeps the Lipschitz constant. -/
theorem lipschitzWith_polarize (v : Sph n) {f : Sph n → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    LipschitzWith K (polarize v f) := by
  sorry

/-- Two-point inequality for the Riesz functional. -/
theorem integral_le_integral_polarize (v : Sph n) {f g : Sph n → ℝ} (hf : Continuous f)
    (hg : Continuous g) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) (hφ0 : ∀ t, 0 ≤ φ t) :
    ∫ x, ∫ y, f x * g y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n ≤
      ∫ x, ∫ y, polarize v f x * polarize v g y * φ (dist x y)
        ∂normSphereMeasure n ∂normSphereMeasure n := by
  sorry

/-- Polarization does not increase the distance to a bounded function that decreases with the
distance to `e`, if `⟨e, v⟩ ≥ 0`. -/
theorem integral_sub_sq_polarize_le {v e : Sph n}
    (hv : 0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))))
    {f fs : Sph n → ℝ} (hf : Continuous f) (hfs : Measurable fs) {B : ℝ} (hB : ∀ x, |fs x| ≤ B)
    (hanti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x) :
    ∫ x, (polarize v f x - fs x) ^ 2 ∂normSphereMeasure n ≤
      ∫ x, (f x - fs x) ^ 2 ∂normSphereMeasure n := by
  sorry

/-- If `f` is not equal to its rearrangement `fs`, some polarization is strictly closer to `fs`. -/
theorem exists_integral_sub_sq_polarize_lt (hn : n ≠ 0) {e : Sph n} {f fs : Sph n → ℝ}
    (hf : Continuous f) (hfs : Measurable fs) {B : ℝ} (hB : ∀ x, |fs x| ≤ B)
    (hanti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x)
    (heq : ∀ t, normSphereMeasure n {x | t < fs x} = normSphereMeasure n {x | t < f x})
    (hne : ¬ f =ᵐ[normSphereMeasure n] fs) :
    ∃ v : Sph n,
      0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
      ∫ x, (polarize v f x - fs x) ^ 2 ∂normSphereMeasure n <
        ∫ x, (f x - fs x) ^ 2 ∂normSphereMeasure n := by
  sorry

end ConcStab
