/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Defs
public import ConcStab.Defs
import Monotonicity.Isoperimetric.Polarization
import AnalysisToolkit.Sphere.Euclidean.Caps
import AnalysisToolkit.Measures.LocallyDoubling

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
  exact (ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.reflection.dist_map _ _

/-- Reflections are involutions. -/
theorem reflect_reflect (v x : Sph n) : reflect v (reflect v x) = x := by
  exact Subtype.ext ((ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.reflection_reflection _)

/-- Reflections preserve the area. -/
theorem measurePreserving_reflect (v : Sph n) :
    MeasurePreserving (reflect v) (normSphereMeasure n) (normSphereMeasure n) := by
  have h := measurePreserving_normSphereMeasure_smul
    (ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.reflection
  convert h using 1
  funext x
  exact Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere _ _).symm

/-- Points on the same side are closer than a point and the reflection of the other. -/
theorem dist_le_dist_reflect {v x y : Sph n}
    (hx : 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))))
    (hy : 0 ≤ inner ℝ (y : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))) :
    dist x y ≤ dist x (reflect v y) := by
  have h := Monotonicity.inner_reflection_orthogonal_singleton_le hx hy
  have h2 : ‖(x : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ 2 ≤
      ‖(x : EuclideanSpace ℝ (Fin (n + 1))) - reflect v y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_eq_of_mem_sphere y,
      norm_eq_of_mem_sphere (reflect v y)]
    change _ - 2 * inner ℝ _ (y : EuclideanSpace ℝ (Fin (n + 1))) + _ ≤
      _ - 2 * inner ℝ _ ((ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.reflection y) + _
    linarith
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Two different points are exchanged by a reflection. -/
theorem exists_reflect_eq {x y : Sph n} (hxy : x ≠ y) : ∃ v : Sph n, reflect v x = y ∧
    0 < inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
    ∀ e : Sph n, dist x e < dist y e →
      0 < inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) := by
  set a : EuclideanSpace ℝ (Fin (n + 1)) := (x : EuclideanSpace ℝ (Fin (n + 1))) with ha
  set b : EuclideanSpace ℝ (Fin (n + 1)) := (y : EuclideanSpace ℝ (Fin (n + 1))) with hb
  have ha1 : ‖a‖ = 1 := norm_eq_of_mem_sphere x
  have hb1 : ‖b‖ = 1 := norm_eq_of_mem_sphere y
  have hab : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxy (Subtype.ext h))
  have hv : ‖a - b‖⁻¹ • (a - b) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hab.ne']
  refine ⟨⟨_, hv⟩, Subtype.ext ?_, ?_, fun e he ↦ ?_⟩
  · change (ℝ ∙ (‖a - b‖⁻¹ • (a - b)))ᗮ.reflection a = b
    simp only [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hab.ne'))]
    exact Submodule.reflection_sub (ha1.trans hb1.symm)
  · change 0 < inner ℝ a (‖a - b‖⁻¹ • (a - b))
    rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, ha1]
    have h := norm_sub_sq_real a b
    rw [ha1, hb1] at h
    have : 0 < ‖a - b‖ ^ 2 := by positivity
    exact mul_pos (inv_pos.2 hab) (by linarith)
  · change 0 < inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (‖a - b‖⁻¹ • (a - b))
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← ha, ← hb] at he
    have h := pow_lt_pow_left₀ he (norm_nonneg _) two_ne_zero
    rw [norm_sub_sq_real, norm_sub_sq_real, ha1, hb1, real_inner_comm _ a,
      real_inner_comm _ b] at h
    rw [real_inner_smul_right, inner_sub_right]
    exact mul_pos (inv_pos.2 hab) (by linarith)

/-- `reflect v` is a reflection in the sense of the isoperimetric argument. -/
private theorem isReflection_reflect (v : Sph n) :
    Monotonicity.IsReflection (normSphereMeasure n) (reflect v)
      fun x : Sph n ↦ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
        (v : EuclideanSpace ℝ (Fin (n + 1))) where
  isometry := Isometry.of_dist_eq (dist_reflect v)
  involutive := reflect_reflect v
  measurePreserving := measurePreserving_reflect v
  continuous := by fun_prop
  apply_reflection x := Monotonicity.inner_reflection_orthogonal_singleton _ _
  dist_le _ _ hx hy := dist_le_dist_reflect hx hy

/-- The side function changes its sign under the reflection. -/
private theorem inner_reflect (v x : Sph n) :
    inner ℝ (reflect v x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) =
      -inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) :=
  (isReflection_reflect v).apply_reflection x

/-- The points of the mirror are fixed. -/
private theorem reflect_eq_self {v x : Sph n}
    (hx : inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
      (v : EuclideanSpace ℝ (Fin (n + 1))) = 0) : reflect v x = x :=
  (isReflection_reflect v).apply_eq_self hx

/-- Polarization keeps the distribution function. -/
theorem measure_lt_polarize (v : Sph n) {f : Sph n → ℝ} (hf : Measurable f) (t : ℝ) :
    normSphereMeasure n {x | t < polarize v f x} = normSphereMeasure n {x | t < f x} := by
  have h : {x | t < polarize v f x} = Monotonicity.polarization (reflect v)
      (fun x : Sph n ↦ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
        (v : EuclideanSpace ℝ (Fin (n + 1)))) {x | t < f x} := by
    ext x
    simp only [polarize, Monotonicity.polarization, mem_union, mem_inter_iff, mem_preimage,
      mem_ofPred_eq]
    split_ifs with hx
    · simp only [lt_max_iff, hx, true_and]
      tauto
    · simp only [lt_min_iff, hx, false_and, or_false]
  rw [h]
  exact (isReflection_reflect v).measure_polarization (measurableSet_lt measurable_const hf)

/-- Polarization keeps the Lipschitz constant. -/
theorem lipschitzWith_polarize (v : Sph n) {f : Sph n → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    LipschitzWith K (polarize v f) := by
  have hR : ∀ x y, |f (reflect v x) - f (reflect v y)| ≤ K * dist x y := fun x y ↦ by
    rw [← Real.dist_eq, ← dist_reflect v x y]
    exact hf.dist_le_mul _ _
  have hD : ∀ x y, |f x - f y| ≤ K * dist x y := fun x y ↦ by
    rw [← Real.dist_eq]
    exact hf.dist_le_mul _ _
  set s : Sph n → ℝ := fun x ↦ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
    (v : EuclideanSpace ℝ (Fin (n + 1))) with hs
  have hcross : ∀ x y, 0 ≤ s x → s y < 0 → |polarize v f x - polarize v f y| ≤ K * dist x y := by
    intro x y hx hy
    have h1 : dist x (reflect v y) ≤ dist x y := by
      have hRy : 0 ≤ s (reflect v y) := by
        simp only [hs, inner_reflect] at hy ⊢
        linarith
      simpa only [reflect_reflect] using dist_le_dist_reflect hx hRy
    have h2 : dist (reflect v x) y ≤ dist x y := by
      rwa [← dist_reflect v, reflect_reflect]
    have hac := hD x y
    have had := (hD x (reflect v y)).trans (mul_le_mul_of_nonneg_left h1 K.coe_nonneg)
    have hbc := (hD (reflect v x) y).trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    have hbd := hR x y
    rw [polarize, polarize, ite_eq_left hx, ite_eq_right (not_le.2 hy)]
    rw [abs_le] at hac had hbc hbd ⊢
    rcases max_cases (f x) (f (reflect v x)) with h | h <;>
      rcases min_cases (f y) (f (reflect v y)) with h' | h' <;>
      rw [h.1, h'.1] <;> constructor <;> linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  rcases le_or_gt 0 (s x) with hx | hx <;> rcases le_or_gt 0 (s y) with hy | hy
  · rw [polarize, polarize, ite_eq_left hx, ite_eq_left hy]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hD x y) (hR x y))
  · exact hcross x y hx hy
  · rw [abs_sub_comm, dist_comm]
    exact hcross y x hy hx
  · rw [polarize, polarize, ite_eq_right (not_le.2 hx), ite_eq_right (not_le.2 hy)]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hD x y) (hR x y))

/-- A continuous function on the sphere is bounded. -/
private theorem bounded_of_continuous {f : Sph n → ℝ} (hf : Continuous f) :
    ∃ A, ∀ x, ‖f x‖ ≤ A := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨A, fun x ↦ hA x (mem_univ _)⟩

/-- The polarization of a continuous function is measurable and bounded. -/
private theorem measurable_polarize (v : Sph n) {f : Sph n → ℝ} (hf : Continuous f) :
    Measurable (polarize v f) ∧ ∃ A, ∀ x, ‖polarize v f x‖ ≤ A := by
  have hR : Measurable (reflect v) := (measurePreserving_reflect v).measurable
  have hfR : Measurable fun x ↦ f (reflect v x) := hf.measurable.comp hR
  refine ⟨Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    (hf.measurable.max hfR) (hf.measurable.min hfR), ?_⟩
  obtain ⟨A, hA⟩ := bounded_of_continuous hf
  refine ⟨A, fun x ↦ ?_⟩
  unfold polarize
  split_ifs
  · rcases max_choice (f x) (f (reflect v x)) with h | h <;> rw [h] <;> exact hA _
  · rcases min_choice (f x) (f (reflect v x)) with h | h <;> rw [h] <;> exact hA _

/-- The two-point inequality for real numbers: `K₁` weighs the pairs of the same order. -/
private theorem two_point_real {K₁ K₂ : ℝ} (h : K₂ ≤ K₁) (a b c d : ℝ) :
    K₁ * (a * c + b * d) + K₂ * (b * c + a * d) ≤
      K₁ * (max a b * max c d + min a b * min c d) +
        K₂ * (min a b * max c d + max a b * min c d) := by
  rcases le_total b a with hab | hab <;> rcases le_total d c with hcd | hcd <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hab, hcd]
  · linarith
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)) (sub_nonneg.2 hcd)]
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)) (sub_nonneg.2 hcd)]
  · linarith

/-- On the side `⟨x, v⟩ ≥ 0` the polarization takes the maximum, and at the mirror image of `x`
the minimum. -/
private theorem polarize_of_nonneg (v : Sph n) (f : Sph n → ℝ) {x : Sph n}
    (hx : 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))) :
    polarize v f x = max (f x) (f (reflect v x)) ∧
      polarize v f (reflect v x) = min (f x) (f (reflect v x)) := by
  refine ⟨ite_eq_left hx, ?_⟩
  rcases hx.eq_or_lt with h0 | h0
  · rw [reflect_eq_self h0.symm, min_self, polarize, ite_eq_left hx, 
      reflect_eq_self h0.symm, max_self]
  · rw [polarize, ite_eq_right (by rw [inner_reflect]; linarith), reflect_reflect, min_comm]

/-- The two-point inequality for the four pairs made of `x`, `y` and their mirror images. -/
private theorem two_point (v : Sph n) (f g : Sph n → ℝ) {ψ : ℝ → ℝ} (hψ : Antitone ψ)
    (x y : Sph n) :
    f x * g y * ψ (dist x y) + f (reflect v x) * g y * ψ (dist (reflect v x) y) +
        f x * g (reflect v y) * ψ (dist x (reflect v y)) +
        f (reflect v x) * g (reflect v y) * ψ (dist (reflect v x) (reflect v y)) ≤
      polarize v f x * polarize v g y * ψ (dist x y) +
        polarize v f (reflect v x) * polarize v g y * ψ (dist (reflect v x) y) +
        polarize v f x * polarize v g (reflect v y) * ψ (dist x (reflect v y)) +
        polarize v f (reflect v x) * polarize v g (reflect v y) *
          ψ (dist (reflect v x) (reflect v y)) := by
  have hd : dist (reflect v x) y = dist x (reflect v y) := by
    rw [← dist_reflect v, reflect_reflect]
  rw [dist_reflect, hd]
  -- the side of a point, or of its mirror image
  have side : ∀ (F : Sph n → ℝ) (z : Sph n),
      (0 ≤ inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
        polarize v F z = max (F z) (F (reflect v z)) ∧
        polarize v F (reflect v z) = min (F z) (F (reflect v z))) ∨
      (0 ≤ inner ℝ (reflect v z : EuclideanSpace ℝ (Fin (n + 1)))
          (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
        polarize v F z = min (F z) (F (reflect v z)) ∧
        polarize v F (reflect v z) = max (F z) (F (reflect v z))) := by
    intro F z
    rcases le_total 0 (inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1)))
      (v : EuclideanSpace ℝ (Fin (n + 1)))) with h | h
    · exact Or.inl ⟨h, polarize_of_nonneg v F h⟩
    · have h' : 0 ≤ inner ℝ (reflect v z : EuclideanSpace ℝ (Fin (n + 1)))
          (v : EuclideanSpace ℝ (Fin (n + 1))) := by rw [inner_reflect]; linarith
      have := polarize_of_nonneg v F h'
      rw [reflect_reflect, max_comm, min_comm] at this
      exact Or.inr ⟨h', this.2, this.1⟩
  rcases side f x with ⟨hx, e1, e2⟩ | ⟨hx, e1, e2⟩ <;>
    rcases side g y with ⟨hy, e3, e4⟩ | ⟨hy, e3, e4⟩ <;> rw [e1, e2, e3, e4]
  · have h := two_point_real (hψ (dist_le_dist_reflect hx hy)) (f x) (f (reflect v x)) (g y)
      (g (reflect v y))
    linarith
  · have h1 := dist_le_dist_reflect hx hy
    rw [reflect_reflect] at h1
    have h := two_point_real (hψ h1) (f x) (f (reflect v x)) (g (reflect v y)) (g y)
    rw [max_comm (g (reflect v y)), min_comm (g (reflect v y))] at h
    linarith
  · have h1 := dist_le_dist_reflect hx hy
    rw [hd, dist_reflect] at h1
    have h := two_point_real (hψ h1) (f (reflect v x)) (f x) (g y) (g (reflect v y))
    rw [max_comm (f (reflect v x)), min_comm (f (reflect v x))] at h
    linarith
  · have h1 := dist_le_dist_reflect hx hy
    rw [reflect_reflect, dist_reflect, hd] at h1
    have h := two_point_real (hψ h1) (f (reflect v x)) (f x) (g (reflect v y)) (g y)
    rw [max_comm (f (reflect v x)), min_comm (f (reflect v x)), max_comm (g (reflect v y)),
      min_comm (g (reflect v y))] at h
    linarith

/-- A measure preserving map does not change the integral of an integrable function. -/
private theorem integral_comp_self {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : α → α}
    (hT : MeasurePreserving T ν ν) {F : α → ℝ} (hF : Integrable F ν) :
    ∫ z, F (T z) ∂ν = ∫ z, F z ∂ν := by
  have h := integral_map (f := F) hT.aemeasurable (by rw [hT.map_eq]; exact hF.aestronglyMeasurable)
  rw [hT.map_eq] at h
  exact h.symm

/-- The sum of an integrable function over the four reflections has four times its integral. -/
private theorem integral_four_reflect (v : Sph n) {F : Sph n × Sph n → ℝ}
    (hF : Integrable F ((normSphereMeasure n).prod (normSphereMeasure n))) :
    Integrable (fun p ↦ F p + F (reflect v p.1, p.2) + F (p.1, reflect v p.2) +
        F (reflect v p.1, reflect v p.2)) ((normSphereMeasure n).prod (normSphereMeasure n)) ∧
      ∫ p, F p + F (reflect v p.1, p.2) + F (p.1, reflect v p.2) + F (reflect v p.1, reflect v p.2)
          ∂(normSphereMeasure n).prod (normSphereMeasure n) =
        4 * ∫ p, F p ∂(normSphereMeasure n).prod (normSphereMeasure n) := by
  have hR := measurePreserving_reflect v
  have hI := MeasurePreserving.id (normSphereMeasure n)
  have h1 := hR.prod hI
  have h2 := hI.prod hR
  have h3 := hR.prod hR
  have i1 : Integrable (fun p : Sph n × Sph n ↦ F (reflect v p.1, p.2))
      ((normSphereMeasure n).prod (normSphereMeasure n)) := h1.integrable_comp_of_integrable hF
  have i2 : Integrable (fun p : Sph n × Sph n ↦ F (p.1, reflect v p.2))
      ((normSphereMeasure n).prod (normSphereMeasure n)) := h2.integrable_comp_of_integrable hF
  have i3 : Integrable (fun p : Sph n × Sph n ↦ F (reflect v p.1, reflect v p.2))
      ((normSphereMeasure n).prod (normSphereMeasure n)) := h3.integrable_comp_of_integrable hF
  have j1 : ∫ p : Sph n × Sph n, F (reflect v p.1, p.2)
      ∂(normSphereMeasure n).prod (normSphereMeasure n) =
      ∫ p, F p ∂(normSphereMeasure n).prod (normSphereMeasure n) := integral_comp_self h1 hF
  have j2 : ∫ p : Sph n × Sph n, F (p.1, reflect v p.2)
      ∂(normSphereMeasure n).prod (normSphereMeasure n) =
      ∫ p, F p ∂(normSphereMeasure n).prod (normSphereMeasure n) := integral_comp_self h2 hF
  have j3 : ∫ p : Sph n × Sph n, F (reflect v p.1, reflect v p.2)
      ∂(normSphereMeasure n).prod (normSphereMeasure n) =
      ∫ p, F p ∂(normSphereMeasure n).prod (normSphereMeasure n) := integral_comp_self h3 hF
  have k1 : Integrable (fun p : Sph n × Sph n ↦ F p + F (reflect v p.1, p.2))
      ((normSphereMeasure n).prod (normSphereMeasure n)) := hF.add i1
  have k2 : Integrable (fun p : Sph n × Sph n ↦
      F p + F (reflect v p.1, p.2) + F (p.1, reflect v p.2))
      ((normSphereMeasure n).prod (normSphereMeasure n)) := k1.add i2
  refine ⟨k2.add i3, ?_⟩
  rw [integral_add k2 i3, integral_add k1 i2, integral_add hF i1, j1, j2, j3]
  ring

/-- Two-point inequality for the Riesz functional. -/
theorem integral_le_integral_polarize (v : Sph n) {f g : Sph n → ℝ} (hf : Continuous f)
    (hg : Continuous g) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∫ x, ∫ y, f x * g y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n ≤
      ∫ x, ∫ y, polarize v f x * polarize v g y * φ (dist x y)
        ∂normSphereMeasure n ∂normSphereMeasure n := by
  -- replace `φ` by an antitone function on `ℝ`
  set ψ : ℝ → ℝ := fun t ↦ φ (max t 0) with hψ
  have hψa : Antitone ψ := fun a b hab ↦
    hφ (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hφψ : ∀ x y : Sph n, φ (dist x y) = ψ (dist x y) := fun x y ↦ by
    simp only [hψ, max_eq_left dist_nonneg]
  simp only [hφψ]
  have hψb : ∀ x y : Sph n, ‖ψ (dist x y)‖ ≤ max ‖ψ 2‖ ‖ψ 0‖ := fun x y ↦
    abs_le_max_abs_abs (hψa (sphere_dist_le_two x y)) (hψa dist_nonneg)
  have hint : ∀ a b : Sph n → ℝ, Measurable a → Measurable b → (∃ A, ∀ x, ‖a x‖ ≤ A) →
      (∃ B, ∀ x, ‖b x‖ ≤ B) → Integrable (fun p : Sph n × Sph n ↦
        a p.1 * b p.2 * ψ (dist p.1 p.2)) ((normSphereMeasure n).prod (normSphereMeasure n)) := by
    rintro a b ha hb ⟨A, hA⟩ ⟨B, hB⟩
    refine .of_bound (((ha.comp measurable_fst).mul (hb.comp measurable_snd)).mul
      (hψa.measurable.comp measurable_dist)).aestronglyMeasurable
      (A * B * max ‖ψ 2‖ ‖ψ 0‖) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_mul]
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA p.1)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p.1)
    gcongr
    exacts [hA _, hB _, hψb _ _]
  obtain ⟨hfm, hfb⟩ := measurable_polarize v hf
  obtain ⟨hgm, hgb⟩ := measurable_polarize v hg
  have hF := hint f g hf.measurable hg.measurable (bounded_of_continuous hf)
    (bounded_of_continuous hg)
  have hG := hint _ _ hfm hgm hfb hgb
  rw [integral_integral hF, integral_integral hG]
  have h1 := integral_four_reflect v hF
  have h2 := integral_four_reflect v hG
  have h := integral_mono h1.1 h2.1 fun p ↦ two_point v f g hψa p.1 p.2
  rw [h1.2, h2.2] at h
  linarith

/-- A function that decreases with the distance to `e` is measurable and bounded. -/
private theorem measurable_of_anti {e : Sph n} {fs : Sph n → ℝ}
    (hanti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x) :
    Measurable fs ∧ ∃ B, ∀ x, ‖fs x‖ ≤ B := by
  have hfar : ∀ x, dist x e ≤ dist (-e) e := fun x ↦ by
    have h2 : dist (-e) e = 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, ← neg_add', norm_neg, ← two_smul ℝ,
        norm_smul, norm_eq_of_mem_sphere e]
      norm_num
    exact h2 ▸ sphere_dist_le_two x e
  have hlow : ∀ x, fs (-e) ≤ fs x := fun x ↦ hanti x (-e) (hfar x)
  have hup : ∀ x, fs x ≤ fs e := fun x ↦ hanti e x (by simp)
  refine ⟨?_, max ‖fs (-e)‖ ‖fs e‖, fun x ↦ abs_le_max_abs_abs (hlow x) (hup x)⟩
  set S : ℝ → Set ℝ := fun r ↦ fs '' {x | dist x e ≤ max r 0}
  have hne : ∀ r, (S r).Nonempty := fun r ↦ ⟨fs e, e, by simp, rfl⟩
  have hbdd : ∀ r, BddBelow (S r) := fun r ↦ ⟨fs (-e), forall_mem_image.2 fun x _ ↦ hlow x⟩
  have hg : Antitone fun r ↦ sInf (S r) := fun a b hab ↦
    csInf_le_csInf (hbdd b) (hne a) (image_mono fun x (hx : dist x e ≤ max a 0) ↦
      hx.trans (max_le_max hab le_rfl))
  have heq : fs = fun x ↦ sInf (S (dist x e)) := by
    funext x
    have hx : fs x ∈ S (dist x e) := ⟨x, le_max_left (dist x e) 0, rfl⟩
    refine le_antisymm (le_csInf (hne _) (forall_mem_image.2 fun y hy ↦ hanti y x ?_))
      (csInf_le (hbdd _) hx)
    exact le_of_le_of_eq hy (max_eq_left dist_nonneg)
  rw [heq]
  exact hg.measurable.comp (by fun_prop)

/-- The square of the difference of two bounded measurable functions is integrable. -/
private theorem integrable_sub_sq {a b : Sph n → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ A, ∀ x, ‖a x‖ ≤ A) (hB : ∃ B, ∀ x, ‖b x‖ ≤ B) :
    Integrable (fun x ↦ (a x - b x) ^ 2) (normSphereMeasure n) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  refine .of_bound ((ha.sub hb).pow_const 2).aestronglyMeasurable ((A + B) ^ 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hA x) (hB x))) 2

/-- The sum of an integrable function and its reflection has twice its integral. -/
private theorem integral_two_reflect (v : Sph n) {F : Sph n → ℝ}
    (hF : Integrable F (normSphereMeasure n)) :
    Integrable (fun x ↦ F x + F (reflect v x)) (normSphereMeasure n) ∧
      ∫ x, F x + F (reflect v x) ∂normSphereMeasure n = 2 * ∫ x, F x ∂normSphereMeasure n := by
  have hR := measurePreserving_reflect v
  have i1 : Integrable (fun x ↦ F (reflect v x)) (normSphereMeasure n) :=
    hR.integrable_comp_of_integrable hF
  refine ⟨hF.add i1, ?_⟩
  rw [integral_add hF i1, integral_comp_self hR hF, two_mul]

/-- If `x` is on the side of `e`, its mirror image is farther from `e`. -/
private theorem anti_reflect_le {v e x : Sph n}
    (hv : 0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))))
    (hx : 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))))
    {fs : Sph n → ℝ} (hanti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x) :
    fs (reflect v x) ≤ fs x := by
  refine hanti _ _ ?_
  have h := dist_le_dist_reflect hx hv
  refine h.trans_eq ?_
  rw [← dist_reflect v, reflect_reflect]

/-- The inequality for the squares, at a point and its mirror image. -/
private theorem two_point_sq {v e : Sph n}
    (hv : 0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))))
    (f : Sph n → ℝ) {fs : Sph n → ℝ} (hanti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x)
    (x : Sph n) :
    (polarize v f x - fs x) ^ 2 + (polarize v f (reflect v x) - fs (reflect v x)) ^ 2 ≤
      (f x - fs x) ^ 2 + (f (reflect v x) - fs (reflect v x)) ^ 2 := by
  have key : ∀ z : Sph n, 0 ≤ inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1)))
      (v : EuclideanSpace ℝ (Fin (n + 1))) →
      (polarize v f z - fs z) ^ 2 + (polarize v f (reflect v z) - fs (reflect v z)) ^ 2 ≤
        (f z - fs z) ^ 2 + (f (reflect v z) - fs (reflect v z)) ^ 2 := by
    intro z hz
    have h := anti_reflect_le hv hz hanti
    rw [(polarize_of_nonneg v f hz).1, (polarize_of_nonneg v f hz).2]
    rcases le_total (f (reflect v z)) (f z) with hab | hab
    · rw [max_eq_left hab, min_eq_right hab]
    · rw [max_eq_right hab, min_eq_left hab]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)]
  rcases le_total 0 (inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
    (v : EuclideanSpace ℝ (Fin (n + 1)))) with h | h
  · exact key x h
  · have h' := key (reflect v x) (by rw [inner_reflect]; linarith)
    rw [reflect_reflect] at h'
    linarith

/-- Polarization does not increase the distance to a function that decreases with the
distance to `e`, if `⟨e, v⟩ ≥ 0`. -/
theorem integral_sub_sq_polarize_le {v e : Sph n}
    (hv : 0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))))
    {f fs : Sph n → ℝ} (hf : Continuous f)
    (hanti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x) :
    ∫ x, (polarize v f x - fs x) ^ 2 ∂normSphereMeasure n ≤
      ∫ x, (f x - fs x) ^ 2 ∂normSphereMeasure n := by
  obtain ⟨hfsm, hfsb⟩ := measurable_of_anti hanti
  obtain ⟨hpm, hpb⟩ := measurable_polarize v hf
  have h1 := integral_two_reflect v (integrable_sub_sq hf.measurable hfsm
    (bounded_of_continuous hf) hfsb)
  have h2 := integral_two_reflect v (integrable_sub_sq hpm hfsm hpb hfsb)
  have h := integral_mono h2.1 h1.1 (two_point_sq hv f hanti)
  rw [h1.2, h2.2] at h
  linarith

/-- If `f` is not equal to its rearrangement, then some level separates them on two sets of
positive measure. -/
private theorem exists_level {f fs : Sph n → ℝ} (hf : Measurable f) (hfs : Measurable fs)
    (heq : ∀ t, normSphereMeasure n {x | t < fs x} = normSphereMeasure n {x | t < f x})
    (hne : ¬ f =ᵐ[normSphereMeasure n] fs) :
    ∃ t, normSphereMeasure n {x | f x ≤ t ∧ t < fs x} ≠ 0 ∧
      normSphereMeasure n {x | fs x ≤ t ∧ t < f x} ≠ 0 := by
  have hAB : ∀ t, normSphereMeasure n {x | f x ≤ t ∧ t < fs x} =
      normSphereMeasure n {x | fs x ≤ t ∧ t < f x} := by
    intro t
    have hF : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const hf
    have hS : MeasurableSet {x | t < fs x} := measurableSet_lt measurable_const hfs
    have e1 : {x | f x ≤ t ∧ t < fs x} = {x | t < fs x} \ {x | t < f x} := by
      ext x
      simp [and_comm]
    have e2 : {x | fs x ≤ t ∧ t < f x} = {x | t < f x} \ {x | t < fs x} := by
      ext x
      simp [and_comm]
    have h1 := measure_inter_add_sdiff (μ := normSphereMeasure n) {x | t < fs x} hF
    have h2 := measure_inter_add_sdiff (μ := normSphereMeasure n) {x | t < f x} hS
    rw [heq, ← h2, inter_comm] at h1
    rw [e1, e2]
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 h1
  by_contra h
  push Not at h
  have h0 : ∀ q : ℚ, normSphereMeasure n {x | f x ≤ q ∧ q < fs x} = 0 ∧
      normSphereMeasure n {x | fs x ≤ q ∧ q < f x} = 0 := fun q ↦ by
    by_cases hq : normSphereMeasure n {x | f x ≤ q ∧ (q : ℝ) < fs x} = 0
    · exact ⟨hq, hAB q ▸ hq⟩
    · exact absurd (hAB q ▸ h q hq) hq
  refine hne (ae_iff.2 (measure_mono_null (fun x (hx : ¬ f x = fs x) ↦ ?_)
    (measure_iUnion_null fun q : ℚ ↦ measure_union_null (h0 q).1 (h0 q).2)))
  rcases lt_or_gt_of_ne hx with hx | hx
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
    exact mem_iUnion.2 ⟨q, Or.inl ⟨h1.le, h2⟩⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
    exact mem_iUnion.2 ⟨q, Or.inr ⟨h1.le, h2⟩⟩

/-- A set of positive measure has a point of density. -/
private theorem exists_density_point [IsUnifLocDoublingMeasure (normSphereMeasure n)]
    {S : Set (Sph n)} (hS : normSphereMeasure n S ≠ 0) :
    ∃ x ∈ S, Tendsto (fun δ ↦ normSphereMeasure n (S ∩ Metric.closedBall x δ) /
      normSphereMeasure n (Metric.closedBall x δ)) (𝓝[>] 0) (𝓝 1) := by
  have : (ae ((normSphereMeasure n).restrict S)).NeBot :=
    ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  have h1 := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (normSphereMeasure n) S 1
  have h2 : ∃ᵐ x ∂(normSphereMeasure n).restrict S, x ∈ S := by
    refine fun h ↦ hS ?_
    rw [← Measure.restrict_apply_self]
    exact measure_eq_zero_iff_ae_notMem.2 h
  obtain ⟨x, hx, hxS⟩ := (h2.and_eventually h1).exists
  refine ⟨x, hx, hxS (fun _ ↦ x) id tendsto_id ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  exact Metric.mem_closedBall_self (by simpa using hδ.le)

/-- The area measure of `𝕊^n`, `n ≥ 1`, is doubling. -/
private theorem isUnifLocDoublingMeasure_normSphereMeasure (hn : n ≠ 0) :
    IsUnifLocDoublingMeasure (normSphereMeasure n) := by
  obtain ⟨D, hD⟩ := exists_sphereMeasure_ball_two_mul_le (Nat.one_le_iff_ne_zero.2 hn)
  refine isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (C := D) (r₀ := 1) one_pos
    fun x r _ ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
    simp
  simp only [normSphereMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  gcongr
  exact hD x r hr

-- The next proof adapts the private `exists_reflection_density` of
-- `Monotonicity/Isoperimetric/Polarization.lean` (two sets instead of a compact set and a ball).

/-- **Density step.** If all points of `A` are nearer to `e` than all points of `B`, and both sets
have positive measure, then some reflection towards `e` moves a set of positive measure of `A`
into `B`. -/
private theorem exists_reflect_density (hn : n ≠ 0) {e : Sph n} {A B : Set (Sph n)}
    (hB : MeasurableSet B) (hA0 : normSphereMeasure n A ≠ 0)
    (hB0 : normSphereMeasure n B ≠ 0) (hlt : ∀ x ∈ A, ∀ y ∈ B, dist x e < dist y e) :
    ∃ (v : Sph n) (E : Set (Sph n)),
      0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
      normSphereMeasure n E ≠ 0 ∧ ∀ w ∈ E,
        0 ≤ inner ℝ (w : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
          w ∈ A ∧ reflect v w ∈ B := by
  have := isUnifLocDoublingMeasure_normSphereMeasure hn
  set m := normSphereMeasure n
  obtain ⟨x, hx, hxd⟩ := exists_density_point hA0
  obtain ⟨y, hy, hyd⟩ := exists_density_point hB0
  have hxy := hlt x hx y hy
  obtain ⟨v, hvx, hsx, hse⟩ := exists_reflect_eq (x := x) (y := y) fun h ↦ hxy.ne (by rw [h])
  refine ⟨v, ?_⟩
  have h := isReflection_reflect v
  have hsnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall x δ,
      0 < inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) := by
    obtain ⟨ρ, hρ, hsρ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((h.continuous.tendsto x).eventually_const_lt hsx)
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ z hz
    exact hsρ (Metric.closedBall_subset_closedBall hδ.2.le hz)
  have hhalf : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  obtain ⟨δ, ⟨hsδ, h1⟩, h2⟩ := ((hsnear.and (hxd.eventually_const_lt hhalf)).and
    (hyd.eventually_const_lt hhalf)).exists
  have hpre : reflect v ⁻¹' Metric.closedBall y δ = Metric.closedBall x δ := by
    rw [← hvx]
    ext z
    simp [dist_reflect]
  set P := A ∩ Metric.closedBall x δ
  set Q := reflect v ⁻¹' (B ∩ Metric.closedBall y δ)
  have hQm : MeasurableSet Q :=
    h.measurePreserving.measurable (hB.inter measurableSet_closedBall)
  have hmQ : m Q = m (B ∩ Metric.closedBall y δ) :=
    h.measurePreserving.measure_preimage
      (hB.inter measurableSet_closedBall).nullMeasurableSet
  have hmy : m (Metric.closedBall y δ) = m (Metric.closedBall x δ) := by
    rw [← hpre, h.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  have hQsub : Q ⊆ Metric.closedBall x δ := hpre ▸ preimage_mono inter_subset_right
  have hPQ : m (P ∩ Q) ≠ 0 := by
    intro hPQ
    have hP2 := ENNReal.mul_lt_of_lt_div h1
    have hQ2 := ENNReal.mul_lt_of_lt_div h2
    rw [hmy, ← hmQ] at hQ2
    have h3 := ENNReal.add_lt_add hP2 hQ2
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, ← measure_union_add_inter P hQm,
      hPQ, add_zero] at h3
    exact h3.not_ge (measure_mono (union_subset inter_subset_right hQsub))
  exact ⟨P ∩ Q, (hse e hxy).le, hPQ, fun w hw ↦ ⟨(hsδ w hw.1.2).le, hw.1.1, hw.2.1⟩⟩

/-- If `f` is not equal to its rearrangement `fs`, some polarization is strictly closer to `fs`. -/
theorem exists_integral_sub_sq_polarize_lt (hn : n ≠ 0) {e : Sph n} {f fs : Sph n → ℝ}
    (hf : Continuous f)
    (hanti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x)
    (heq : ∀ t, normSphereMeasure n {x | t < fs x} = normSphereMeasure n {x | t < f x})
    (hne : ¬ f =ᵐ[normSphereMeasure n] fs) :
    ∃ v : Sph n,
      0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
      ∫ x, (polarize v f x - fs x) ^ 2 ∂normSphereMeasure n <
        ∫ x, (f x - fs x) ^ 2 ∂normSphereMeasure n := by
  obtain ⟨hfsm, hfsb⟩ := measurable_of_anti hanti
  obtain ⟨t, hA0, hB0⟩ := exists_level hf.measurable hfsm heq hne
  set A := {x | f x ≤ t ∧ t < fs x}
  set B := {x | fs x ≤ t ∧ t < f x}
  have hBm : MeasurableSet B := (measurableSet_le hfsm measurable_const).inter
    (measurableSet_lt measurable_const hf.measurable)
  have hlt : ∀ x ∈ A, ∀ y ∈ B, dist x e < dist y e := fun x hx y hy ↦
    lt_of_not_ge fun h ↦ (hy.1.trans_lt hx.2).not_ge (hanti y x h)
  obtain ⟨v, E, hv, hE0, hE⟩ := exists_reflect_density hn hBm hA0 hB0 hlt
  refine ⟨v, hv, ?_⟩
  obtain ⟨hpm, hpb⟩ := measurable_polarize v hf
  have h1 := integral_two_reflect v (integrable_sub_sq hf.measurable hfsm
    (bounded_of_continuous hf) hfsb)
  have h2 := integral_two_reflect v (integrable_sub_sq hpm hfsm hpb hfsb)
  have hpos : 0 < ∫ x, (((f x - fs x) ^ 2 + (f (reflect v x) - fs (reflect v x)) ^ 2) -
      ((polarize v f x - fs x) ^ 2 + (polarize v f (reflect v x) - fs (reflect v x)) ^ 2))
        ∂normSphereMeasure n := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.2 (two_point_sq hv f hanti x))
      (h1.1.sub h2.1)).2 ((pos_iff_ne_zero.2 hE0).trans_le (measure_mono fun x hx ↦ ?_))
    obtain ⟨hs, hxA, hxB⟩ := hE x hx
    refine (sub_pos.2 ?_).ne'
    rw [(polarize_of_nonneg v f hs).1, (polarize_of_nonneg v f hs).2,
      max_eq_right (hxA.1.trans hxB.2.le), min_eq_left (hxA.1.trans hxB.2.le)]
    nlinarith [mul_pos (sub_pos.2 (hxA.1.trans_lt hxB.2)) (sub_pos.2 (hxB.1.trans_lt hxA.2))]
  rw [integral_sub h1.1 h2.1, h1.2, h2.2] at hpos
  linarith

end ConcStab
