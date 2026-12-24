/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs

/-!
# The discs in the asymmetry

The discs of measure `m(Ω) ∈ (0, 1)` in the definition of the asymmetry `𝒜_m(Ω)` are the sets
`{w | d(z, w) ≤ √m(Ω)}`, for the chordal distance `d`.
-/

public section

open MeasureTheory Set AnalysisToolkit
open scoped ENNReal

namespace ConcStab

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

/-- The discs of the chordal distance are measurable. -/
theorem measurableSet_setOf_chordalDist_le (z : ℂ) (r : ℝ) :
    MeasurableSet {w | chordalDist z w ≤ r} :=
  measurableSet_le (continuous_chordalDist.comp
    (continuous_const.prodMk continuous_id)).measurable measurable_const

private lemma chordalMeasure_real_disc (z : ℂ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    chordalMeasure {w | chordalDist z w ≤ √m} = ENNReal.ofReal m := by
  have h := chordalMeasure_setOf_chordalDist_le z (Real.sqrt_nonneg m) (Real.sqrt_le_one.2 h1)
  simp_rw [chordalDist_comm _ z] at h
  rwa [Real.sq_sqrt h0] at h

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
    rw [chordalMeasure_real_disc z h0.le h1.le, hm, ofReal_measureReal]
  have hval (z : ℂ) : setDist chordalMeasure Ω {w | chordalDist z w ≤ √m} =
      2 * chordalMeasure.real (Ω \ {w | chordalDist z w ≤ √m}) / m :=
    setDist_eq_two_mul hΩ (measurableSet_setOf_chordalDist_le z _)
      (by rw [measureReal_def, hdisc, ← measureReal_def])
  have hr (z : ℂ) : chordalDisc z (√m / √Real.pi) = {w | chordalDist z w ≤ √m} := by
    ext w
    exact div_le_div_iff_of_pos_right (Real.sqrt_pos.2 Real.pi_pos)
  have hmem (z : ℂ) : 2 * chordalMeasure.real (Ω \ {w | chordalDist z w ≤ √m}) / m ∈
      {x | ∃ z r, chordalMeasure (chordalDisc z r) = chordalMeasure Ω ∧
        x = setDist chordalMeasure Ω (chordalDisc z r)} :=
    ⟨z, √m / √Real.pi, by rw [hr, hdisc], by rw [hr, hval]⟩
  refine ⟨fun z ↦ csInf_le ⟨0, ?_⟩ (hmem z), fun b hb ↦ le_csInf ⟨_, hmem 0⟩ ?_⟩
  · rintro x ⟨w, r, -, rfl⟩
    unfold setDist
    positivity
  · rintro x ⟨z, r, h, rfl⟩
    rw [chordalDisc_eq h0 h1 h, hval]
    exact hb z

end ConcStab
