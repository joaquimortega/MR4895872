/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.ChordalDiscs
public import ConcStab.Basic
public import Monotonicity.Distribution
public import Monotonicity.Isoperimetric.Sphere
public import Monotonicity.Geometry.Bridge
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Functions of the plane, read on the sphere

The stereographic coordinate of the unit sphere of `ℝ³`, and the Laplace–Beltrami operator of the
functions `G(z) - a log (1 + |z|²)`.

Adapted from `Monotonicity/Applications/BlochModel.lean` of the formalization of MR4929479
(repository `joaquimortega/MR4929479`, Apache-2.0), where `G = log |f|`.

The file also has the facts on `log (∑ |P_j|²)` that the proofs on the sphere use.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold Polynomial AnalysisToolkit
  Monotonicity
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace ConcStab

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Derivatives along lines -/

/-- The derivative of the line `t ↦ x + tv` is `v`. -/
theorem hasDerivAt_add_smul_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t :=
  (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul _ _)

/-- The second derivative in the direction `v` is the second derivative along the line. -/
theorem iteratedFDeriv_two_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x v : E} (hh : ContDiffAt ℝ 2 h x) {g g' : ℝ → ℝ} {d : ℝ}
    (hg : (fun t ↦ h (x + t • v)) =ᶠ[𝓝 0] g) (hg' : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t)
    (hd : HasDerivAt g' d 0) : iteratedFDeriv ℝ 2 h x ![v, v] = d := by
  have h1 := ContDiffAt.deriv_deriv_comp_add_smul (f := h) (x := x) (y := v) (t := (0 : ℝ))
    (by simpa using hh)
  have h2 : deriv (fun s : ℝ ↦ h (x + s • v)) =ᶠ[𝓝 0] g' := by
    filter_upwards [hg.eventuallyEq_nhds, hg'] with t ht htg
    exact ht.deriv_eq.trans htg.deriv
  rw [h2.deriv_eq, hd.deriv, zero_smul, add_zero] at h1
  rw [iteratedFDeriv_two_apply]
  exact h1.symm

/-! ### The stereographic coordinate -/

/-- The stereographic coordinate, extended to `ℝ³` as a function homogeneous of degree `0`. -/
noncomputable def stereoCoord (x : ℝ³) : ℂ :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / ((‖x‖ - x 2 : ℝ) : ℂ)

/-- The stereographic coordinate `x ↦ (x₀ + i x₁) / (1 - x₂)` on the unit sphere. -/
noncomputable def stereoSphere (x : Metric.sphere (0 : ℝ³) 1) : ℂ :=
  ((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) / (1 - (x.val 2 : ℂ))

/-- On the sphere, `stereoCoord` is the stereographic coordinate. -/
theorem stereoCoord_eq_stereoSphere (x : Metric.sphere (0 : ℝ³) 1) :
    stereoCoord x = stereoSphere x := by
  rw [stereoCoord, stereoSphere, norm_eq_of_mem_sphere x]
  push_cast
  rfl

/-- The coordinates of a point of the unit sphere of `ℝ³`. -/
private lemma sum_sq_sphere (x : Metric.sphere (0 : ℝ³) 1) :
    (x.val 0) ^ 2 + (x.val 1) ^ 2 + (x.val 2) ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [norm_eq_of_mem_sphere x, Fin.sum_univ_three, one_pow] at h
  exact h.symm

/-- `1 + |z|² = 2 / (1 - x₂)` in stereographic coordinates. -/
theorem one_add_norm_sq_stereoSphere (x : Metric.sphere (0 : ℝ³) 1) (hx : 1 - x.val 2 ≠ 0) :
    1 + ‖stereoSphere x‖ ^ 2 = 2 / (1 - x.val 2) := by
  have hsum := sum_sq_sphere x
  have h1 : ‖stereoSphere x‖ ^ 2 = ((x.val 0) ^ 2 + (x.val 1) ^ 2) / (1 - x.val 2) ^ 2 := by
    rw [stereoSphere, norm_div, div_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [h1]
  field_simp
  linear_combination hsum

/-- The height of a point of the unit sphere is at most `1`. -/
theorem sphere_apply_two_le (x : Metric.sphere (0 : ℝ³) 1) : x.val 2 ≤ 1 := by
  have h := PiLp.norm_apply_le x.val 2
  rw [norm_eq_of_mem_sphere x] at h
  exact (le_abs_self _).trans h

/-- The stereographic coordinate is measurable. -/
theorem measurable_stereoSphere : Measurable stereoSphere := by
  have hc : ∀ i : Fin 3, Measurable fun x : Metric.sphere (0 : ℝ³) 1 ↦ (x.val i : ℂ) :=
    fun i ↦ Complex.measurable_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_subtypeVal)
  exact ((hc 0).add ((hc 1).mul_const _)).div (measurable_const.sub (hc 2))

/-- The stereographic coordinate is continuous off the pole. -/
theorem continuousAt_stereoSphere {x : Metric.sphere (0 : ℝ³) 1} (hx : x.val 2 ≠ 1) :
    ContinuousAt stereoSphere x := by
  have hc' : ∀ i : Fin 3, Continuous fun x : Metric.sphere (0 : ℝ³) 1 ↦ (x.val i : ℂ) :=
    fun i ↦ Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal)
  refine ContinuousAt.div ((hc' 0).add ((hc' 1).mul continuous_const)).continuousAt
    (continuous_const.sub (hc' 2)).continuousAt ?_
  rw [sub_ne_zero]
  exact_mod_cast Ne.symm hx

/-- A function of the plane that tends to `0` at infinity, read on the sphere with the value `0` at
the north pole, is continuous. -/
theorem continuous_ite_stereoSphere {f : ℂ → ℝ} (hf : Continuous f)
    (h : Tendsto f (cocompact ℂ) (𝓝 0)) :
    Continuous fun x : Metric.sphere (0 : ℝ³) 1 ↦
      if x.val 2 = 1 then 0 else f (stereoSphere x) := by
  have hc : Continuous fun x : Metric.sphere (0 : ℝ³) 1 ↦ x.val 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtypeVal
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x.val 2 = 1
  swap
  · have hne : ∀ᶠ y : Metric.sphere (0 : ℝ³) 1 in 𝓝 x, y.val 2 ≠ 1 :=
      hc.continuousAt.eventually_ne hx
    exact (hf.continuousAt.comp (continuousAt_stereoSphere hx)).congr
      (hne.mono fun y hy ↦ by simp only [hy, ite_false, Function.comp_apply])
  rw [ContinuousAt, ite_eq_left hx, Metric.tendsto_nhds]
  intro ε hε
  have h1 := h.eventually (Metric.ball_mem_nhds 0 hε)
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop] at h1
  obtain ⟨R, hR⟩ := h1
  have hev : ∀ᶠ y : Metric.sphere (0 : ℝ³) 1 in 𝓝 x, (1 - y.val 2) * (1 + R ^ 2) < 2 :=
    (((continuous_const.sub hc).mul continuous_const).continuousAt).eventually_lt_const
      (by simp [hx])
  filter_upwards [hev] with y hy
  split_ifs with h2
  · simpa using hε
  have h3 : 0 < 1 - y.val 2 := sub_pos.2 (lt_of_le_of_ne (sphere_apply_two_le y) h2)
  have h4 : 1 + R ^ 2 < 1 + ‖stereoSphere y‖ ^ 2 := by
    rw [one_add_norm_sq_stereoSphere y h3.ne', lt_div_iff₀ h3]
    linarith
  exact hR ‖stereoSphere y‖ ((le_abs_self R).trans
    (abs_le_of_sq_le_sq (by linarith) (norm_nonneg _))) _ rfl

/-- The spherical measure of `Monotonicity/` is the chordal measure. -/
theorem sphericalMeasure_eq_chordalMeasure : sphericalMeasure = chordalMeasure := by
  unfold sphericalMeasure chordalMeasure
  simp only [one_div]

/-- The area of the preimage of a set by the stereographic coordinate. -/
theorem volumeMeasure_preimage_stereoSphere {A : Set ℂ} (hA : MeasurableSet A) :
    volumeMeasure (𝓡 2) (Metric.sphere (0 : ℝ³) 1) (stereoSphere ⁻¹' A) =
      ENNReal.ofReal (4 * Real.pi) * chordalMeasure A := by
  rw [volumeMeasure_eq_riemannianVolume, ← Measure.map_apply measurable_stereoSphere hA,
    ← sphericalMeasure_eq_chordalMeasure]
  exact congrArg (fun μ : Measure ℂ ↦ μ A) map_riemannianVolume_sphere_eq

/-- The total area of the sphere. -/
theorem volumeMeasure_sphere_univ :
    volumeMeasure (𝓡 2) (Metric.sphere (0 : ℝ³) 1) univ = ENNReal.ofReal (4 * Real.pi) := by
  have := volumeMeasure_preimage_stereoSphere MeasurableSet.univ
  rwa [preimage_univ, measure_univ (μ := chordalMeasure), mul_one] at this

/-- The north pole is a null set of the sphere. -/
theorem ae_sphere_apply_two_ne_one :
    ∀ᵐ x ∂volumeMeasure (𝓡 2) (Metric.sphere (0 : ℝ³) 1), x.val 2 ≠ 1 := by
  have h0 : volumeMeasure (𝓡 2) (Metric.sphere (0 : ℝ³) 1) (stereoSphere ⁻¹' {0}) = 0 := by
    rw [volumeMeasure_preimage_stereoSphere (measurableSet_singleton _), measure_singleton,
      mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx h
  exact hx (by simp [stereoSphere, h])

/-! ### The lift of `G(z) - a log (1 + |z|²)` -/

/-- The extension of `(G(z) - a log (1 + |z|²)) ∘ z` to `ℝ³`, homogeneous of degree `0`. -/
noncomputable def liftAmbient (G : ℂ → ℝ) (a : ℝ) (x : ℝ³) : ℝ :=
  G (stereoCoord x) + a * (Real.log (‖x‖ - x 2) - Real.log ‖x‖ - Real.log 2)

/-- Off the singular points the lift is `G(z) - a log (1 + |z|²)`. -/
private lemma liftAmbient_eq (G : ℂ → ℝ) (a : ℝ) {y : ℝ³} (hn : ‖y‖ ≠ 0) (hD : ‖y‖ - y 2 ≠ 0) :
    liftAmbient G a y = G (stereoCoord y) - a * Real.log (1 + ‖stereoCoord y‖ ^ 2) := by
  have hsum : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hw : 1 + ‖stereoCoord y‖ ^ 2 = 2 * ‖y‖ / (‖y‖ - y 2) := by
    have h1 : ‖stereoCoord y‖ ^ 2 = ((y 0) ^ 2 + (y 1) ^ 2) / (‖y‖ - y 2) ^ 2 := by
      rw [stereoCoord, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, Complex.normSq_add_mul_I]
    rw [h1]
    field_simp
    linear_combination hsum
  rw [liftAmbient, hw, Real.log_div (mul_ne_zero two_ne_zero hn) hD,
    Real.log_mul two_ne_zero hn]
  ring

/-- On the sphere without the pole, the lift is `G(z) - a log (1 + |z|²)`. -/
theorem liftAmbient_coe (G : ℂ → ℝ) (a : ℝ) (x : Metric.sphere (0 : ℝ³) 1)
    (hx : 1 - x.val 2 ≠ 0) :
    liftAmbient G a x = G (stereoSphere x) - a * Real.log (1 + ‖stereoSphere x‖ ^ 2) := by
  have h1 := norm_eq_of_mem_sphere x
  rw [liftAmbient_eq G a (by simp) (by rwa [h1]), stereoCoord_eq_stereoSphere]

/-- The lift is homogeneous of degree `0`. -/
private lemma liftAmbient_smul (G : ℂ → ℝ) (a : ℝ) {x : ℝ³} (hx : x ≠ 0) (hD : ‖x‖ - x 2 ≠ 0)
    {t : ℝ} (ht : 0 < t) : liftAmbient G a (t • x) = liftAmbient G a x := by
  have hn : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have hsub : t * ‖x‖ - t * x 2 = t * (‖x‖ - x 2) := by ring
  have hw : stereoCoord (t • x) = stereoCoord x := by
    simp only [stereoCoord, hn, PiLp.smul_apply, smul_eq_mul, hsub]
    push_cast
    rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ (by exact_mod_cast ht.ne')]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [liftAmbient, hw, hn, PiLp.smul_apply, smul_eq_mul, hsub, Real.log_mul ht.ne' hD,
    Real.log_mul ht.ne' hx']
  ring

/-- The lift is of class `C^n` at the points where the formula is not singular and `G` is. -/
theorem contDiffAt_liftAmbient_of_contDiffAt {G : ℂ → ℝ} {n : ℕ∞} (a : ℝ) {x : ℝ³} (hx : x ≠ 0)
    (hD : ‖x‖ - x 2 ≠ 0) (hG : ContDiffAt ℝ n G (stereoCoord x)) :
    ContDiffAt ℝ n (liftAmbient G a) x := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ n (fun y : ℝ³ ↦ y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hn : ContDiffAt ℝ n (fun y : ℝ³ ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hDc : ContDiffAt ℝ n (fun y : ℝ³ ↦ ‖y‖ - y 2) x := hn.sub (hc 2)
  have hofReal : ∀ g : ℝ³ → ℝ, ContDiffAt ℝ n g x → ContDiffAt ℝ n (fun y ↦ (g y : ℂ)) x :=
    fun g hg ↦ Complex.ofRealCLM.contDiff.contDiffAt.comp x hg
  have hw : ContDiffAt ℝ n stereoCoord x := by
    unfold stereoCoord
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
    exact ((hofReal _ (hc 0)).add ((hofReal _ (hc 1)).mul contDiffAt_const)).mul
      (hofReal _ (hDc.inv hD))
  unfold liftAmbient
  exact (hG.comp x hw).add
    (contDiffAt_const.mul (((hDc.log hD).sub (hn.log (norm_ne_zero_iff.2 hx))).sub
      contDiffAt_const))

/-- The lift is of class `C²` at the points where the formula is not singular. -/
theorem contDiffAt_liftAmbient {G : ℂ → ℝ} (a : ℝ) {x : ℝ³} (hx : x ≠ 0)
    (hD : ‖x‖ - x 2 ≠ 0) (hG : ContDiffAt ℝ 2 G (stereoCoord x)) :
    ContDiffAt ℝ 2 (liftAmbient G a) x :=
  contDiffAt_liftAmbient_of_contDiffAt (n := 2) a hx hD hG

/-- The derivative of `t ↦ ⟨x + tv, v⟩ / |x + tv|` at `0`, for a unit vector `x`. -/
private lemma hasDerivAt_inner_div_norm_line {x : ℝ³} (hx : ‖x‖ = 1) (v : ℝ³) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (x + t • v) v / ‖x + t • v‖)
      (‖v‖ ^ 2 - (inner ℝ x v) ^ 2) 0 := by
  have h0 : ‖x + (0 : ℝ) • v‖ ≠ 0 := by simp [hx]
  have hline := hasDerivAt_add_smul_line x v 0
  have h1 : HasDerivAt (fun t : ℝ ↦ inner ℝ (x + t • v) v) (‖v‖ ^ 2) 0 := by
    simpa using hline.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  refine (h1.fun_div (hline.norm (norm_ne_zero_iff.1 h0)) h0).congr_deriv ?_
  simp only [zero_smul, add_zero, hx]
  ring

/-- The derivative of the stereographic coordinate in the direction `v`, at a point `x` of the
sphere. -/
private noncomputable def stereoD1 (x v : ℝ³) : ℂ :=
  (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) * ((1 - x 2 : ℝ) : ℂ) -
    ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) * ((inner ℝ x v - v 2 : ℝ) : ℂ)) /
      ((1 - x 2 : ℝ) : ℂ) ^ 2

/-- The second derivative of the stereographic coordinate in the direction `v`, at a point `x` of
the sphere. -/
private noncomputable def stereoD2 (x v : ℝ³) : ℂ :=
  -(((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) * ((‖v‖ ^ 2 - (inner ℝ x v) ^ 2 : ℝ) : ℂ)) /
      ((1 - x 2 : ℝ) : ℂ) ^ 2 -
    2 * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) * ((inner ℝ x v - v 2 : ℝ) : ℂ) /
      ((1 - x 2 : ℝ) : ℂ) ^ 2 +
    2 * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) * ((inner ℝ x v - v 2 : ℝ) : ℂ) ^ 2 /
      ((1 - x 2 : ℝ) : ℂ) ^ 3

/-- The derivative of `t ↦ z(x + tv)`, as a function of `t`. -/
private noncomputable def stereoLineD (x v : ℝ³) (t : ℝ) : ℂ :=
  (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) * ((‖x + t • v‖ - (x + t • v) 2 : ℝ) : ℂ) -
    (((x + t • v) 0 : ℂ) + ((x + t • v) 1 : ℂ) * Complex.I) *
      ((inner ℝ (x + t • v) v / ‖x + t • v‖ - v 2 : ℝ) : ℂ)) /
    ((‖x + t • v‖ - (x + t • v) 2 : ℝ) : ℂ) ^ 2

/-- The derivative of `t ↦ |x + tv| - (x + tv)₂`. -/
private lemma hasDerivAt_norm_sub_line {x v : ℝ³} {t : ℝ} (ht : ‖x + t • v‖ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • v‖ - (x + t • v) 2)
      (inner ℝ (x + t • v) v / ‖x + t • v‖ - v 2) t := by
  have h2 : HasDerivAt (fun t : ℝ ↦ (x + t • v) 2) (v 2) t := by
    simpa using ((hasDerivAt_id t).mul_const (v 2)).const_add (x 2)
  exact ((hasDerivAt_add_smul_line x v t).norm (norm_ne_zero_iff.1 ht)).fun_sub h2

/-- The derivative of `t ↦ (x + tv)₀ + i (x + tv)₁`. -/
private lemma hasDerivAt_num_line (x v : ℝ³) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (((x + t • v) 0 : ℂ) + ((x + t • v) 1 : ℂ) * Complex.I))
      ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) t := by
  have h (i : Fin 3) : HasDerivAt (fun t : ℝ ↦ ((x + t • v) i : ℂ)) (v i) t := by
    have : HasDerivAt (fun t : ℝ ↦ (x + t • v) i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
    exact this.ofReal_comp
  exact (h 0).add ((h 1).mul_const _)

/-- The derivative of the stereographic coordinate along a line. -/
private lemma hasDerivAt_stereoCoord_line_of_ne {x v : ℝ³} {t : ℝ} (ht : ‖x + t • v‖ ≠ 0)
    (hD : ‖x + t • v‖ - (x + t • v) 2 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ stereoCoord (x + t • v)) (stereoLineD x v t) t :=
  (hasDerivAt_num_line x v t).fun_div (hasDerivAt_norm_sub_line ht).ofReal_comp
    (Complex.ofReal_ne_zero.2 hD)

/-- At `t = 0` and a point of the sphere the derivative along the line is `stereoD1`. -/
private lemma stereoLineD_zero {x : ℝ³} (hx : ‖x‖ = 1) (v : ℝ³) :
    stereoLineD x v 0 = stereoD1 x v := by
  simp only [stereoLineD, stereoD1, zero_smul, add_zero, hx, div_one]

/-- The derivative of the stereographic coordinate along a line through a point of the sphere. -/
private lemma hasDerivAt_stereoCoord_line {x : ℝ³} (hx : ‖x‖ = 1) (hD : 1 - x 2 ≠ 0) (v : ℝ³) :
    HasDerivAt (fun t : ℝ ↦ stereoCoord (x + t • v)) (stereoD1 x v) 0 := by
  rw [← stereoLineD_zero hx]
  exact hasDerivAt_stereoCoord_line_of_ne (by simp [hx]) (by simpa [hx] using hD)

/-- The second derivative of the stereographic coordinate along a line through a point of the
sphere. -/
private lemma hasDerivAt_stereoLineD {x : ℝ³} (hx : ‖x‖ = 1) (hD : 1 - x 2 ≠ 0) (v : ℝ³) :
    HasDerivAt (stereoLineD x v) (stereoD2 x v) 0 := by
  have h0 : ‖x + (0 : ℝ) • v‖ ≠ 0 := by simp [hx]
  have hC : ((‖x + (0 : ℝ) • v‖ - (x + (0 : ℝ) • v) 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by simpa [hx] using hD)
  have hDd := (hasDerivAt_norm_sub_line (x := x) (v := v) h0).ofReal_comp
  have h1 := ((hDd.const_mul ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)).fun_sub
    ((hasDerivAt_num_line x v 0).fun_mul
      ((hasDerivAt_inner_div_norm_line hx v).sub_const (v 2)).ofReal_comp)).fun_div
    (hDd.fun_pow 2) (pow_ne_zero 2 hC)
  refine h1.congr_deriv ?_
  have hC' : ((1 - x 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  simp only [stereoD2, zero_smul, add_zero, hx, div_one]
  field_simp
  push_cast
  ring

/-- The second derivative of the lift in the direction `v`, at a point of the sphere. -/
private lemma iteratedFDeriv_liftAmbient {G : ℂ → ℝ} (a : ℝ) {x : ℝ³} (hx : ‖x‖ = 1)
    (hD : 1 - x 2 ≠ 0) (hG : ContDiffAt ℝ 2 G (stereoCoord x)) (v : ℝ³) :
    iteratedFDeriv ℝ 2 (liftAmbient G a) x ![v, v] =
      fderiv ℝ (fderiv ℝ G) (stereoCoord x) (stereoD1 x v) (stereoD1 x v) +
        fderiv ℝ G (stereoCoord x) (stereoD2 x v) +
      a * (((‖v‖ ^ 2 - (inner ℝ x v) ^ 2) * (1 - x 2) - (inner ℝ x v - v 2) ^ 2) /
          (1 - x 2) ^ 2 - (‖v‖ ^ 2 - (inner ℝ x v) ^ 2 - (inner ℝ x v) ^ 2)) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  set r : ℝ → ℝ := fun t ↦ ‖x + t • v‖ with hr
  set R : ℝ → ℝ := fun t ↦ inner ℝ (x + t • v) v / r t with hR
  set Dt : ℝ → ℝ := fun t ↦ r t - (x + t • v) 2 with hDt
  set w : ℝ → ℂ := fun t ↦ stereoCoord (x + t • v) with hw
  have hr0 : r 0 = 1 := by simp [hr, hx]
  have hR0 : R 0 = inner ℝ x v := by simp [hR, hr, hx]
  have hDt0 : Dt 0 = 1 - x 2 := by simp [hDt, hr, hx]
  have hw0 : w 0 = stereoCoord x := by simp [hw]
  have hrc : Continuous r := by fun_prop
  have hDc : Continuous Dt := by fun_prop
  have hr_ne : ∀ᶠ t in 𝓝 (0 : ℝ), r t ≠ 0 := hrc.continuousAt.eventually_ne (by simp [hr0])
  have hD_ne : ∀ᶠ t in 𝓝 (0 : ℝ), Dt t ≠ 0 := hDc.continuousAt.eventually_ne (by rwa [hDt0])
  have hr00 : r 0 ≠ 0 := by simp [hr0]
  have hD00 : Dt 0 ≠ 0 := by rwa [hDt0]
  have hwd0 : HasDerivAt w (stereoD1 x v) 0 := hasDerivAt_stereoCoord_line hx hD v
  have hGw : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 G (w t) := by
    have := hG.eventually (by simp)
    rw [← hw0] at this
    exact hwd0.continuousAt.eventually this
  have hrd : ∀ t, r t ≠ 0 → HasDerivAt r (R t) t := fun t ht ↦
    (hasDerivAt_add_smul_line x v t).norm (norm_ne_zero_iff.1 ht)
  have hRd : HasDerivAt R (‖v‖ ^ 2 - (inner ℝ x v) ^ 2) 0 := hasDerivAt_inner_div_norm_line hx v
  refine iteratedFDeriv_two_eq_of_line
    (contDiffAt_liftAmbient a hx0 (by rwa [hx]) hG)
    (g := fun t ↦ G (w t) + a * (Real.log (Dt t) - Real.log (r t) - Real.log 2))
    (g' := fun t ↦ fderiv ℝ G (w t) (stereoLineD x v t) + a * ((R t - v 2) / Dt t - R t / r t))
    (Eventually.of_forall fun _ ↦ rfl) ?_ ?_
  · filter_upwards [hr_ne, hD_ne, hGw] with t h1 h2 h3
    have hL := (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_stereoCoord_line_of_ne h1 h2)
    exact hL.add ((((( hasDerivAt_norm_sub_line h1).log h2).sub ((hrd t h1).log h1)).sub_const
      _).const_mul a)
  · have hG2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (stereoCoord x)) (w 0) := by
      rw [hw0]
      exact ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 := (hG2.comp_hasDerivAt (0 : ℝ) hwd0).clm_apply (hasDerivAt_stereoLineD hx hD v)
    have h2 := (((hRd.sub_const (v 2)).fun_div (hasDerivAt_norm_sub_line hr00) hD00).fun_sub
      (hRd.fun_div (hrd 0 hr00) hr00)).const_mul a
    refine (h1.add h2).congr_deriv ?_
    change _ + a * (((‖v‖ ^ 2 - (inner ℝ x v) ^ 2) * Dt 0 - (R 0 - v 2) * (R 0 - v 2)) /
      Dt 0 ^ 2 - ((‖v‖ ^ 2 - (inner ℝ x v) ^ 2) * r 0 - R 0 * R 0) / r 0 ^ 2) = _
    simp only [Function.comp_apply, stereoLineD_zero hx, hw0, hR0, hDt0, hr0]
    ring

/-- A symmetric bilinear form on `ℂ`, summed over vectors whose squares have sum `0`. -/
private lemma sum_bilin_of_sum_sq_eq_zero (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hB : B 1 Complex.I = B Complex.I 1) (w : Fin 3 → ℂ) (hw : ∑ i, w i ^ 2 = 0) :
    ∑ i, B (w i) (w i) = (∑ i, (w i).re ^ 2) * (B 1 1 + B Complex.I Complex.I) := by
  have hdec : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • Complex.I := fun z ↦ by
    simp [Complex.real_smul]
  have hexp : ∀ z : ℂ, B z z = z.re ^ 2 * B 1 1 + 2 * (z.re * z.im) * B 1 Complex.I +
      z.im ^ 2 * B Complex.I Complex.I := fun z ↦ by
    conv_lhs => rw [hdec z]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← hB]
    ring
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Fin.sum_univ_three, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
  simp only [Fin.sum_univ_three]
  rw [hexp (w 0), hexp (w 1), hexp (w 2)]
  linear_combination -(B Complex.I Complex.I) * hre + B 1 Complex.I * him

/-- The derivatives of the stereographic coordinate along an orthonormal basis satisfy
`∑ (∂ᵢ z)² = 0` and `Δ z = 0`. -/
private lemma sum_stereoD (p : Metric.sphere (0 : ℝ³) 1) (hD : 1 - p.val 2 ≠ 0) :
    (∑ i, stereoD1 p (EuclideanSpace.basisFun (Fin 3) ℝ i) ^ 2 = 0) ∧
      ∑ i, stereoD2 p (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
  have hsum := sum_sq_sphere p
  have hC : (1 : ℂ) - (p.val 2 : ℂ) ≠ 0 := by exact_mod_cast hD
  have hsumC : (p.val 0 : ℂ) ^ 2 + (p.val 1 : ℂ) ^ 2 + (p.val 2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast hsum
  simp only [Fin.sum_univ_three, stereoD1, stereoD2, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, PiLp.single_apply, PiLp.norm_single]
  simp only [Fin.reduceEq, ite_true, ite_false, norm_one, one_pow, Complex.ofReal_one,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add, one_mul, conj_trivial]
  push_cast
  set N : ℂ := (p.val 0 : ℂ) + (p.val 1 : ℂ) * Complex.I with hN
  set a := p.val 0
  set b := p.val 1
  set c := p.val 2
  constructor
  · field_simp
    linear_combination (1 - (c : ℂ)) ^ 2 * Complex.I_sq + N ^ 2 * hsumC +
      2 * (1 - (c : ℂ)) * N * hN
  · field_simp
    linear_combination N * (3 - (c : ℂ)) * hsumC + 2 * (1 - (c : ℂ)) * hN

/-- **The Laplace–Beltrami operator of the lift**: it is a nonnegative multiple of the Laplacian of
`G`, minus `a`. -/
theorem laplaceBeltrami_liftAmbient {G : ℂ → ℝ} (a : ℝ) (p : Metric.sphere (0 : ℝ³) 1)
    (hD : 1 - p.val 2 ≠ 0) (hG : ContDiffAt ℝ 2 G (stereoCoord p)) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      laplaceBeltrami (𝓡 2) (liftAmbient G a ∘ (↑) : Metric.sphere (0 : ℝ³) 1 → ℝ) p =
        κ * (fderiv ℝ (fderiv ℝ G) (stereoCoord p) 1 1 +
          fderiv ℝ (fderiv ℝ G) (stereoCoord p) Complex.I Complex.I) - a := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hx : ‖(p : ℝ³)‖ = 1 := norm_eq_of_mem_sphere p
  have hx0 : (p : ℝ³) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hF := contDiffAt_liftAmbient a hx0 (by rwa [hx]) hG
  obtain ⟨hsq, hlap⟩ := sum_stereoD p hD
  refine ⟨∑ i, (stereoD1 p (EuclideanSpace.basisFun (Fin 3) ℝ i)).re ^ 2,
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  rw [laplaceBeltrami_comp_coe_sphere_of_smul (n := 2) (μ := 0) hF
    (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t (ht : 0 < t) ↦ by
      beta_reduce
      rw [liftAmbient_smul G a hx0 (by rwa [hx]) ht, Real.rpow_zero, one_mul])]
  rw [zero_mul, zero_mul, sub_zero,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (liftAmbient G a) (EuclideanSpace.basisFun (Fin 3) ℝ)) (p : ℝ³)]
  simp only [iteratedFDeriv_liftAmbient a hx hD hG, Finset.sum_add_distrib, ← map_sum, hlap,
    map_zero, add_zero]
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  rw [sum_bilin_of_sum_sq_eq_zero _ (hsymm _ _) _ hsq, ← Finset.mul_sum, sub_eq_add_neg]
  congr 1
  have hsum := sum_sq_sphere p
  simp only [Fin.sum_univ_three, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    PiLp.single_apply, PiLp.norm_single]
  simp only [Fin.reduceEq, ite_true, ite_false, norm_one, one_pow, sub_zero, one_mul,
    conj_trivial]
  set x := p.val 0
  set y := p.val 1
  set z := p.val 2
  have e3 : (((1 - x ^ 2) * (1 - z) - x ^ 2) / (1 - z) ^ 2 - (1 - x ^ 2 - x ^ 2)) +
      (((1 - y ^ 2) * (1 - z) - y ^ 2) / (1 - z) ^ 2 - (1 - y ^ 2 - y ^ 2)) +
      (((1 - z ^ 2) * (1 - z) - (z - 1) ^ 2) / (1 - z) ^ 2 - (1 - z ^ 2 - z ^ 2)) = -1 := by
    field_simp
    linear_combination (2 * (1 - z) ^ 2 - (1 - z) - 1) * hsum
  simp only [← sub_eq_add_neg]
  linear_combination a * e3

/-! ### The gradient of the lift -/

/-- `∑ |∂ᵢ z|² = 2 / (1 - x₂)²`, for the real parts. -/
private lemma sum_re_stereoD1_sq (p : Metric.sphere (0 : ℝ³) 1) (hD : 1 - p.val 2 ≠ 0) :
    ∑ i, (stereoD1 p (EuclideanSpace.basisFun (Fin 3) ℝ i)).re ^ 2 =
      (1 + ‖stereoSphere p‖ ^ 2) ^ 2 / 4 := by
  have hsum := sum_sq_sphere p
  rw [one_add_norm_sq_stereoSphere p hD]
  simp only [Fin.sum_univ_three, stereoD1, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, PiLp.single_apply]
  simp only [Fin.reduceEq, ite_true, ite_false, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, zero_add, one_mul, conj_trivial, sub_zero, ← Complex.ofReal_pow,
    Complex.div_ofReal_re, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im,
    mul_zero, mul_one, sub_self, Complex.zero_re]
  set x := p.val 0
  set y := p.val 1
  set z := p.val 2
  field_simp
  linear_combination 4 * x ^ 2 * hsum

/-- The derivative of the lift in the direction `v` at a point of the sphere, through the
derivative of `G(z) - a log (1 + |z|²)`. -/
private lemma fderiv_liftAmbient_apply {G : ℂ → ℝ} (a : ℝ) (p : Metric.sphere (0 : ℝ³) 1)
    (hD : 1 - p.val 2 ≠ 0) (hG : ContDiffAt ℝ 2 G (stereoSphere p)) (v : ℝ³) :
    fderiv ℝ (liftAmbient G a) p v =
      fderiv ℝ (fun z ↦ G z - a * Real.log (1 + ‖z‖ ^ 2)) (stereoSphere p) (stereoD1 p v) := by
  have hx : ‖(p : ℝ³)‖ = 1 := norm_eq_of_mem_sphere p
  have hFd := (contDiffAt_liftAmbient a (ne_zero_of_mem_unit_sphere p) (by rwa [hx])
    (by rwa [stereoCoord_eq_stereoSphere])).differentiableAt (by simp)
  set V : ℂ → ℝ := fun z ↦ G z - a * Real.log (1 + ‖z‖ ^ 2)
  have hVd : HasFDerivAt V (fderiv ℝ V (stereoSphere p)) (stereoSphere p) := by
    refine DifferentiableAt.hasFDerivAt ?_
    refine (hG.differentiableAt (by simp)).sub ?_
    have h1 : DifferentiableAt ℝ (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) (stereoSphere p) :=
      ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero).differentiableAt.const_add 1
    exact (h1.log (by positivity)).const_mul a
  have h1 : HasDerivAt (fun t : ℝ ↦ liftAmbient G a ((p : ℝ³) + t • v))
      (fderiv ℝ (liftAmbient G a) p v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := liftAmbient G a) (0 : ℝ) ?_
      (hasDerivAt_add_smul_line (p : ℝ³) v 0)
    simpa using hFd.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ V (stereoCoord ((p : ℝ³) + t • v)))
      (fderiv ℝ V (stereoSphere p) (stereoD1 p v)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := V) (0 : ℝ) ?_
      (hasDerivAt_stereoCoord_line hx hD v)
    simpa [stereoCoord_eq_stereoSphere] using hVd
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hc : ContinuousAt (fun t : ℝ ↦ ‖(p : ℝ³) + t • v‖ - ((p : ℝ³) + t • v) 2) 0 :=
    (((continuous_const.add (continuous_id.smul continuous_const)).norm).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).continuousAt
  have hn : ContinuousAt (fun t : ℝ ↦ ‖(p : ℝ³) + t • v‖) 0 := by fun_prop
  filter_upwards [hc.eventually_ne (by simpa [hx] using hD),
    hn.eventually_ne (by simp [hx] : ‖(p : ℝ³) + (0 : ℝ) • v‖ ≠ 0)] with t ht htn
  exact liftAmbient_eq G a htn ht

/-- The lift is homogeneous, so its gradient is tangent to the sphere. -/
private lemma inner_gradient_liftAmbient {G : ℂ → ℝ} (a : ℝ) (p : Metric.sphere (0 : ℝ³) 1)
    (hD : 1 - p.val 2 ≠ 0) (hG : ContDiffAt ℝ 2 G (stereoSphere p)) :
    inner ℝ (gradient (liftAmbient G a) p) (p : ℝ³) = 0 := by
  have hx : ‖(p : ℝ³)‖ = 1 := norm_eq_of_mem_sphere p
  have hx0 : (p : ℝ³) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hFd := (contDiffAt_liftAmbient a hx0 (by rwa [hx])
    (by rwa [stereoCoord_eq_stereoSphere])).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ ↦ liftAmbient G a ((p : ℝ³) + t • (p : ℝ³)))
      (fderiv ℝ (liftAmbient G a) p p) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := liftAmbient G a) (0 : ℝ) ?_
      (hasDerivAt_add_smul_line (p : ℝ³) p 0)
    simpa using hFd.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ liftAmbient G a ((p : ℝ³) + t • (p : ℝ³))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (liftAmbient G a p)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht1 : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
    have e : (p : ℝ³) + t • (p : ℝ³) = (1 + t) • (p : ℝ³) := by rw [add_smul, one_smul]
    rw [e, liftAmbient_smul G a hx0 (by rwa [hx]) ht1]
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  exact h1.unique h2

/-- **The gradient of the lift**: with `V = G - a log (1 + |z|²)`, its squared length on the sphere
is `(1 + |z|²)² |∇V|² / 4`. -/
theorem norm_mgradient_liftAmbient_sq {G : ℂ → ℝ} (a : ℝ) (p : Metric.sphere (0 : ℝ³) 1)
    (hD : 1 - p.val 2 ≠ 0) (hG : ContDiffAt ℝ 2 G (stereoSphere p)) :
    ‖Manifold.mgradient (𝓡 2)
        (liftAmbient G a ∘ (↑) : Metric.sphere (0 : ℝ³) 1 → ℝ) p‖ ^ 2 =
      (1 + ‖stereoSphere p‖ ^ 2) ^ 2 / 4 *
        (fderiv ℝ (fun z ↦ G z - a * Real.log (1 + ‖z‖ ^ 2)) (stereoSphere p) 1 ^ 2 +
          fderiv ℝ (fun z ↦ G z - a * Real.log (1 + ‖z‖ ^ 2)) (stereoSphere p)
            Complex.I ^ 2) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hx : ‖(p : ℝ³)‖ = 1 := norm_eq_of_mem_sphere p
  have hx0 : (p : ℝ³) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hF := contDiffAt_liftAmbient a hx0 (by rwa [hx])
    (by rwa [stereoCoord_eq_stereoSphere] : ContDiffAt ℝ 2 G (stereoCoord p))
  have hFd := hF.differentiableAt (by simp)
  set V : ℂ → ℝ := fun z ↦ G z - a * Real.log (1 + ‖z‖ ^ 2)
  have hdir : ∀ v : ℝ³, fderiv ℝ (liftAmbient G a) p v =
      fderiv ℝ V (stereoSphere p) (stereoD1 p v) := fderiv_liftAmbient_apply a p hD hG
  rw [norm_mgradient_comp_coe_sphere_sq (n := 2) hFd, inner_gradient_liftAmbient a p hD hG,
    zero_pow two_ne_zero, sub_zero]
  have hnorm : ‖gradient (liftAmbient G a) p‖ ^ 2 =
      ∑ i, (fderiv ℝ (liftAmbient G a) p (EuclideanSpace.basisFun (Fin 3) ℝ i)) ^ 2 := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hnorm]
  simp only [hdir]
  set L := fderiv ℝ V (stereoSphere p)
  have hsq := (sum_stereoD p hD).1
  have key := sum_bilin_of_sum_sq_eq_zero (L.smulRight L)
    (by simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]; ring) _ hsq
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, ← pow_two] at key
  rw [key, sum_re_stereoD1_sq p hD]

/-! ### The function `log (∑ |P_j|²) / 2` -/

variable {k : ℕ}

/-- The sum `F = ∑ |P_j|²`. -/
noncomputable def famSq (R : Fin k → ℂ[X]) (z : ℂ) : ℝ := ∑ j, ‖(R j).eval z‖ ^ 2

/-- The function `log (∑ |P_j|²) / 2`. -/
noncomputable def halfLogSq (R : Fin k → ℂ[X]) (z : ℂ) : ℝ := Real.log (famSq R z) / 2

/-- `u = F / (1 + |z|²)^N`. -/
theorem famDensity_eq_famSq_div (N : ℕ) (R : Fin k → ℂ[X]) (z : ℂ) :
    famDensity N R z = famSq R z / (1 + ‖z‖ ^ 2) ^ N := by
  simp only [famDensity, density, famSq, Finset.sum_div]

/-- A polynomial is smooth as a function of two real variables. -/
theorem contDiff_eval_real (Q : ℂ[X]) {n : WithTop ℕ∞} : ContDiff ℝ n fun z : ℂ ↦ Q.eval z := by
  have := (Q.contDiff_aeval (𝕜 := ℂ) n).restrict_scalars ℝ
  simpa only [Polynomial.coe_aeval_eq_eval] using this

/-- `F` is smooth. -/
theorem contDiff_famSq (R : Fin k → ℂ[X]) {n : ℕ∞} : ContDiff ℝ n (famSq R) :=
  ContDiff.sum fun j _ ↦ (contDiff_eval_real (R j)).norm_sq ℝ

/-- `log F / 2` is smooth where `F ≠ 0`. -/
theorem contDiffAt_halfLogSq (R : Fin k → ℂ[X]) {n : ℕ∞} {z : ℂ} (hz : famSq R z ≠ 0) :
    ContDiffAt ℝ n (halfLogSq R) z :=
  ((contDiff_famSq R).contDiffAt.log hz).div_const 2

/-- The derivative of `F` along a line. -/
theorem hasDerivAt_famSq_line (R : Fin k → ℂ[X]) (z a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ famSq R (z + s • a))
      (2 * ∑ j, (conj ((R j).eval (z + t • a)) *
        ((R j).derivative.eval (z + t • a) * a)).re) t := by
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have h : HasDerivAt (fun s : ℝ ↦ (R j).eval (z + s • a))
      ((R j).derivative.eval (z + t • a) * a) t :=
    HasDerivAt.comp (h₂ := fun w ↦ (R j).eval w) t ((R j).hasDerivAt (z + t • a))
      (hasDerivAt_add_smul_line z a t)
  refine h.norm_sq.congr_deriv ?_
  rw [Complex.inner]
  ring_nf

/-- The second derivative of `log F / 2` along a line. -/
theorem fderiv_fderiv_halfLogSq (R : Fin k → ℂ[X]) {z : ℂ} (hz : famSq R z ≠ 0) (a : ℂ) :
    fderiv ℝ (fderiv ℝ (halfLogSq R)) z a a =
      ((∑ j, (‖(R j).derivative.eval z * a‖ ^ 2 + (conj ((R j).eval z) *
          ((R j).derivative.derivative.eval z * a ^ 2)).re)) * famSq R z -
        2 * (∑ j, (conj ((R j).eval z) * ((R j).derivative.eval z * a)).re) ^ 2) /
        famSq R z ^ 2 := by
  set S : ℝ → ℝ := fun t ↦ ∑ j, (conj ((R j).eval (z + t • a)) *
    ((R j).derivative.eval (z + t • a) * a)).re with hS
  have hF : ∀ t, HasDerivAt (fun s : ℝ ↦ famSq R (z + s • a)) (2 * S t) t :=
    hasDerivAt_famSq_line R z a
  have hS' : HasDerivAt S (∑ j, (‖(R j).derivative.eval z * a‖ ^ 2 + (conj ((R j).eval z) *
      ((R j).derivative.derivative.eval z * a ^ 2)).re)) 0 := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ (R j).eval (z + s • a))
        ((R j).derivative.eval (z + (0 : ℝ) • a) * a) 0 :=
      HasDerivAt.comp (h₂ := fun w ↦ (R j).eval w) (0 : ℝ) ((R j).hasDerivAt _)
        (hasDerivAt_add_smul_line z a 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ (R j).derivative.eval (z + s • a))
        ((R j).derivative.derivative.eval (z + (0 : ℝ) • a) * a) 0 :=
      HasDerivAt.comp (h₂ := fun w ↦ (R j).derivative.eval w) (0 : ℝ)
        ((R j).derivative.hasDerivAt _) (hasDerivAt_add_smul_line z a 0)
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).fun_mul
        (h2.mul_const a))
    refine h3.congr_deriv ?_
    simp only [zero_smul, add_zero, Complex.reCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Function.comp_apply]
    rw [Complex.add_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    ring_nf
  have h0 : famSq R (z + (0 : ℝ) • a) = famSq R z := by simp
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), famSq R (z + t • a) ≠ 0 :=
    (hF 0).continuousAt.eventually_ne (by rwa [h0])
  have key : iteratedFDeriv ℝ 2 (halfLogSq R) z ![a, a] =
      ((∑ j, (‖(R j).derivative.eval z * a‖ ^ 2 + (conj ((R j).eval z) *
          ((R j).derivative.derivative.eval z * a ^ 2)).re)) * famSq R z -
        S 0 * (2 * S 0)) / famSq R z ^ 2 := by
    refine iteratedFDeriv_two_eq_of_line (contDiffAt_halfLogSq R (n := 2) hz)
      (g := fun t ↦ Real.log (famSq R (z + t • a)) / 2)
      (g' := fun t ↦ S t / famSq R (z + t • a)) (Eventually.of_forall fun _ ↦ rfl) ?_ ?_
    · filter_upwards [hne] with t ht
      refine (((hF t).log ht).div_const 2).congr_deriv ?_
      ring
    · have := hS'.fun_div (hF 0) (by rwa [h0])
      simpa only [h0] using this
  rw [iteratedFDeriv_two_apply] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at key
  rw [key]
  have : S 0 = ∑ j, (conj ((R j).eval z) * ((R j).derivative.eval z * a)).re := by
    simp [hS]
  rw [this]
  ring

/-- The Laplacian of `log F / 2`. -/
theorem laplacian_halfLogSq (R : Fin k → ℂ[X]) {z : ℂ} (hz : famSq R z ≠ 0) :
    fderiv ℝ (fderiv ℝ (halfLogSq R)) z 1 1 +
        fderiv ℝ (fderiv ℝ (halfLogSq R)) z Complex.I Complex.I =
      2 * ((∑ j, ‖(R j).derivative.eval z‖ ^ 2) * famSq R z -
        ‖∑ j, conj ((R j).eval z) * (R j).derivative.eval z‖ ^ 2) / famSq R z ^ 2 := by
  rw [fderiv_fderiv_halfLogSq R hz, fderiv_fderiv_halfLogSq R hz, ← add_div]
  congr 1
  have h1 : ∑ j, (conj ((R j).eval z) * ((R j).derivative.eval z * 1)).re =
      (∑ j, conj ((R j).eval z) * (R j).derivative.eval z).re := by
    rw [Complex.re_sum]
    simp only [mul_one]
  have h2 : ∑ j, (conj ((R j).eval z) * ((R j).derivative.eval z * Complex.I)).re =
      -(∑ j, conj ((R j).eval z) * (R j).derivative.eval z).im := by
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Complex.mul_I_re]
  have h3 : (∑ j, (‖(R j).derivative.eval z * 1‖ ^ 2 + (conj ((R j).eval z) *
        ((R j).derivative.derivative.eval z * 1 ^ 2)).re)) +
      (∑ j, (‖(R j).derivative.eval z * Complex.I‖ ^ 2 + (conj ((R j).eval z) *
        ((R j).derivative.derivative.eval z * Complex.I ^ 2)).re)) =
      2 * ∑ j, ‖(R j).derivative.eval z‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.I_sq, norm_mul, norm_mul, norm_one, Complex.norm_I, one_pow, mul_one, mul_one,
      mul_neg_one, mul_neg, Complex.neg_re]
    ring
  rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
  linear_combination famSq R z * h3

/-- `log F / 2` is subharmonic. -/
theorem laplacian_halfLogSq_nonneg (R : Fin k → ℂ[X]) {z : ℂ} (hz : famSq R z ≠ 0) :
    0 ≤ fderiv ℝ (fderiv ℝ (halfLogSq R)) z 1 1 +
      fderiv ℝ (fderiv ℝ (halfLogSq R)) z Complex.I Complex.I := by
  rw [laplacian_halfLogSq R hz]
  refine div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 ?_)) (sq_nonneg _)
  have h1 : ‖∑ j, conj ((R j).eval z) * (R j).derivative.eval z‖ ≤
      ∑ j, ‖(R j).eval z‖ * ‖(R j).derivative.eval z‖ :=
    norm_sum_le_of_le _ fun j _ ↦ by rw [norm_mul, RCLike.norm_conj]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [mul_comm, famSq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end ConcStab
