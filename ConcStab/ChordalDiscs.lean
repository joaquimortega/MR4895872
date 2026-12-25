/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs

/-!
# The chordal measure and the discs

Facts about the chordal measure `m`: it charges open sets and has no atoms, and integrals with
respect to it are integrals with a density. The discs of measure `m(Ω) ∈ (0, 1)` in the definition
of the asymmetry `𝒜_m(Ω)` are the sets `{w | d(z, w) ≤ √m(Ω)}`, for the chordal distance `d`.
-/

public section

open MeasureTheory Set AnalysisToolkit
open scoped ENNReal

namespace ConcStab

/-! ### The chordal measure -/

/-- The Lebesgue measure is absolutely continuous with respect to `chordalMeasure`. -/
theorem volume_absolutelyContinuous_chordalMeasure :
    (volume : Measure ℂ) ≪ chordalMeasure :=
  withDensity_absolutelyContinuous' (by fun_prop)
    (ae_of_all _ fun z : ℂ ↦ (ENNReal.ofReal_pos.2 (by positivity)).ne')

/-- The chordal measure charges every non-empty open set. -/
instance isOpenPosMeasure_chordalMeasure : chordalMeasure.IsOpenPosMeasure :=
  volume_absolutelyContinuous_chordalMeasure.isOpenPosMeasure

/-- The chordal measure has no atoms. -/
instance nullSingletonClass_chordalMeasure : NullSingletonClass chordalMeasure := by
  unfold chordalMeasure
  exact nullSingletonClass_withDensity _

/-- An integral for the chordal measure is an integral with the density `1 / (π (1 + |z|²)²)`. -/
theorem setIntegral_chordalMeasure (F : ℂ → ℝ) (s : Set ℂ) :
    ∫ z in s, F z ∂chordalMeasure =
      ∫ z in s, 1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2) * F z := by
  rw [chordalMeasure, restrict_withDensity',
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-! ### The discs -/

/-- `d(z, 0)² = |z|² / (1 + |z|²)`. -/
theorem chordalDist_zero_sq (z : ℂ) : chordalDist z 0 ^ 2 = 1 - (1 + ‖z‖ ^ 2)⁻¹ := by
  rw [chordalDist_sq_eq, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_one]
  field_simp
  ring

/-- The discs of the chordal distance are measurable. -/
theorem measurableSet_setOf_chordalDist_le (z : ℂ) (r : ℝ) :
    MeasurableSet {w | chordalDist z w ≤ r} :=
  measurableSet_le (continuous_chordalDist.comp
    (continuous_const.prodMk continuous_id)).measurable measurable_const

/-- The discs `Ω*` are measurable. -/
theorem measurableSet_centredDisc (ℓ : ℝ) : MeasurableSet (centredDisc ℓ) := by
  have : Continuous fun z : ℂ ↦ chordalDist z 0 :=
    continuous_chordalDist.comp (continuous_id.prodMk continuous_const)
  exact measurableSet_le (this.measurable.pow_const 2) measurable_const

/-- The disc `{w | d(z, w) ≤ √σ}` has measure `σ`. -/
theorem chordalMeasure_setOf_chordalDist_le_sqrt (z : ℂ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    chordalMeasure {w | chordalDist z w ≤ √σ} = ENNReal.ofReal σ := by
  have h := chordalMeasure_setOf_chordalDist_le z (Real.sqrt_nonneg σ) (Real.sqrt_le_one.2 h1)
  simp_rw [chordalDist_comm _ z] at h
  rwa [Real.sq_sqrt h0] at h

/-- The disc of chordal radius `√σ` is a disc of the distance `d = chordalDist / √π`. -/
private lemma chordalDisc_sqrt_div (z : ℂ) (σ : ℝ) :
    chordalDisc z (√σ / √Real.pi) = {w | chordalDist z w ≤ √σ} := by
  ext w
  exact div_le_div_iff_of_pos_right (Real.sqrt_pos.2 Real.pi_pos)

/-- A chordal disc of measure `m(Ω) ∈ (0, 1)` is `{w | d(z, w) ≤ √m(Ω)}`. -/
private lemma chordalDisc_eq {Ω : Set ℂ} (h0 : 0 < chordalMeasure.real Ω)
    (h1 : chordalMeasure.real Ω < 1) {z : ℂ} {r : ℝ}
    (h : chordalMeasure (chordalDisc z r) = chordalMeasure Ω) :
    chordalDisc z r = {w | chordalDist z w ≤ √(chordalMeasure.real Ω)} := by
  have hD : chordalDisc z r = {w | chordalDist z w ≤ r * √Real.pi} := by
    ext w
    exact div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)
  rw [hD] at h ⊢
  have hr : (chordalMeasure {w | chordalDist z w ≤ r * √Real.pi}).toReal =
      chordalMeasure.real Ω := by rw [h, measureReal_def]
  rcases lt_or_ge (r * √Real.pi) 0 with hneg | hpos
  · have : {w | chordalDist z w ≤ r * √Real.pi} = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦
        (hw.trans_lt hneg).not_ge (chordalDist_nonneg z w)
    rw [this, measure_empty, ENNReal.toReal_zero] at hr
    exact absurd hr h0.ne
  rcases le_or_gt 1 (r * √Real.pi) with hbig | hsmall
  · have : {w | chordalDist z w ≤ r * √Real.pi} = univ :=
      eq_univ_of_forall fun w ↦ (chordalDist_le_one z w).trans hbig
    rw [this, measure_univ, ENNReal.toReal_one] at hr
    exact absurd hr h1.ne'
  have h2 := chordalMeasure_setOf_chordalDist_le z hpos hsmall.le
  simp_rw [chordalDist_comm _ z] at h2
  rw [h2, ENNReal.toReal_ofReal (sq_nonneg _)] at hr
  rw [← hr, Real.sqrt_sq hpos]

/-- For two sets of the same measure, the two parts of the symmetric difference are equal. -/
private lemma setDist_eq_two_mul {Ω D : Set ℂ} (hΩ : MeasurableSet Ω) (hD : MeasurableSet D)
    (h : chordalMeasure.real D = chordalMeasure.real Ω) :
    setDist chordalMeasure Ω D =
      2 * chordalMeasure.real (Ω \ D) / chordalMeasure.real Ω := by
  have h1 := measureReal_inter_add_sdiff (μ := chordalMeasure) (s := Ω) hD
  have h2 := measureReal_inter_add_sdiff (μ := chordalMeasure) (s := D) hΩ
  rw [inter_comm] at h2
  rw [setDist]
  congr 1
  linarith

/-- The asymmetry is at most the distance to each disc of the same measure. -/
theorem asymmetry_le_setDist (Ω : Set ℂ) (z : ℂ) :
    asymmetry Ω ≤
      setDist chordalMeasure Ω {w | chordalDist z w ≤ √(chordalMeasure.real Ω)} := by
  refine csInf_le ⟨0, ?_⟩ ⟨z, √(chordalMeasure.real Ω) / √Real.pi, ?_,
    by rw [chordalDisc_sqrt_div]⟩
  · rintro x ⟨w, r, -, rfl⟩
    unfold setDist
    positivity
  · rw [chordalDisc_sqrt_div, chordalMeasure_setOf_chordalDist_le_sqrt z measureReal_nonneg
      measureReal_le_one, ofReal_measureReal]

/-- The asymmetry is at most the distance to any disc, and at least any lower bound of them. -/
theorem asymmetry_bounds {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (h0 : 0 < chordalMeasure.real Ω) (h1 : chordalMeasure.real Ω < 1) :
    (∀ z, asymmetry Ω ≤ 2 * chordalMeasure.real
      (Ω \ {w | chordalDist z w ≤ √(chordalMeasure.real Ω)}) / chordalMeasure.real Ω) ∧
    ∀ b, (∀ z, b ≤ 2 * chordalMeasure.real
      (Ω \ {w | chordalDist z w ≤ √(chordalMeasure.real Ω)}) / chordalMeasure.real Ω) →
      b ≤ asymmetry Ω := by
  set m := chordalMeasure.real Ω with hm
  have hdisc (z : ℂ) : chordalMeasure {w | chordalDist z w ≤ √m} = chordalMeasure Ω := by
    rw [chordalMeasure_setOf_chordalDist_le_sqrt z h0.le h1.le, hm, ofReal_measureReal]
  have hval (z : ℂ) : setDist chordalMeasure Ω {w | chordalDist z w ≤ √m} =
      2 * chordalMeasure.real (Ω \ {w | chordalDist z w ≤ √m}) / m :=
    setDist_eq_two_mul hΩ (measurableSet_setOf_chordalDist_le z _)
      (by rw [measureReal_def, hdisc, ← measureReal_def])
  refine ⟨fun z ↦ (asymmetry_le_setDist Ω z).trans_eq (hval z), fun b hb ↦
    le_csInf ⟨_, 0, √m / √Real.pi, by rw [chordalDisc_sqrt_div, hdisc], rfl⟩ ?_⟩
  rintro x ⟨z, r, h, rfl⟩
  rw [chordalDisc_eq h0 h1 h, hval]
  exact hb z

end ConcStab
