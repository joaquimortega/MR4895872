/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Concentration

/-!
# The generalized Wehrl entropy (Theorem 1.2), for normalized families
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {Φ : ℝ → ℝ}

/-- The right derivative `Φ'` of `Φ`, a monotone function on `(0, 1)`. -/
noncomputable def rightSlope (Φ : ℝ → ℝ) (t : ℝ) : ℝ := derivWithin Φ (Ioi t) t

/-- `Φ'` is monotone on `(0, 1)`. -/
theorem IsEntropyFunction.monotoneOn_rightSlope (hΦ : IsEntropyFunction Φ) :
    MonotoneOn (rightSlope Φ) (Ioo 0 1) := by
  have h := hΦ.convexOn.monotoneOn_rightDeriv
  rwa [interior_Icc] at h

/-- `rightSlope Φ` is the right derivative of `Φ` on `(0, 1)`. -/
private lemma IsEntropyFunction.hasDerivWithinAt_rightSlope (hΦ : IsEntropyFunction Φ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt Φ (rightSlope Φ t) (Ioi t) t :=
  hΦ.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Icc])

/-- `Φ'` is integrable on `(0, 1)`: `Φ' - Φ'(1/2)` has a constant sign on each half. -/
private lemma IsEntropyFunction.intervalIntegrable_rightSlope (hΦ : IsEntropyFunction Φ) :
    IntervalIntegrable (rightSlope Φ) volume 0 1 := by
  set c := rightSlope Φ (1 / 2)
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : ContinuousOn (fun x ↦ Φ x - c * x) (Icc 0 1) :=
    hΦ.continuousOn.sub (continuousOn_const.mul continuousOn_id)
  have hD : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ Φ x - c * x) (rightSlope Φ x - c) (Ioi x) x := fun x hx ↦ by
    have h2 := (hasDerivWithinAt_id x (Ioi x)).const_mul c
    rw [mul_one] at h2
    exact (hΦ.hasDerivWithinAt_rightSlope hx).sub h2
  have h01 : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hh.2.le
  have h12 : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hh.1.le
  have hr : IntegrableOn (fun x ↦ rightSlope Φ x - c) (Ioc (1 / 2) 1) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg
      (hG.mono (Icc_subset_Icc_left hh.1.le)) (fun x hx ↦ hD x (h12 hx)) fun x hx ↦
        sub_nonneg.2 (hΦ.monotoneOn_rightSlope hh (h12 hx) hx.1.le)
  have hl : IntegrableOn (fun x ↦ -(rightSlope Φ x - c)) (Ioc 0 (1 / 2)) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg
      (hG.mono (Icc_subset_Icc_right hh.2.le)).neg (fun x hx ↦ (hD x (h01 hx)).neg) fun x hx ↦
        neg_nonneg.2 (sub_nonpos.2 (hΦ.monotoneOn_rightSlope (h01 hx) hh hx.2.le))
  have hadd : IntervalIntegrable (fun x ↦ rightSlope Φ x - c) volume 0 1 := by
    refine IntervalIntegrable.trans (b := 1 / 2) ?_ ?_
    · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.le).2 ?_
      have h := hl.neg
      simp only [Pi.neg_def, neg_neg] at h
      exact h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.2.le).2 hr
  have := hadd.add (intervalIntegrable_const (c := c))
  simpa using this

/-- `∫_a^b Φ' = Φ(b) - Φ(a)` on `[0, 1]`. -/
private lemma IsEntropyFunction.integral_rightSlope (hΦ : IsEntropyFunction Φ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : ∫ t in a..b, rightSlope Φ t = Φ b - Φ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hΦ.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun x hx ↦ hΦ.hasDerivWithinAt_rightSlope ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩)
    (hΦ.intervalIntegrable_rightSlope.mono_set ?_)
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

/-- Since `Φ` is not linear, `Φ'(a) < Φ'(b)` for some `0 < a < b < 1`. -/
theorem IsEntropyFunction.exists_rightSlope_lt (hΦ : IsEntropyFunction Φ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ rightSlope Φ a < rightSlope Φ b := by
  by_contra hc
  push Not at hc
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set c := rightSlope Φ (1 / 2)
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, rightSlope Φ t = c := by
    intro t ht
    rcases lt_trichotomy t (1 / 2) with h | h | h
    · exact le_antisymm (hΦ.monotoneOn_rightSlope ht hh h.le) (hc t (1 / 2) ht.1 h hh.2)
    · rw [h]
    · exact le_antisymm (hc (1 / 2) t hh.1 h ht.2) (hΦ.monotoneOn_rightSlope hh ht h.le)
  refine hΦ.not_linear ⟨c, fun t ht ↦ ?_⟩
  have h1 := hΦ.integral_rightSlope le_rfl ht.1 ht.2
  rw [hΦ.map_zero, sub_zero] at h1
  have h2 : ∫ x in (0 : ℝ)..t, rightSlope Φ x = ∫ _ in (0 : ℝ)..t, c := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 1] with x hx hxm
    rw [uIoc_of_le ht.1] at hxm
    exact hconst x ⟨hxm.1, lt_of_le_of_ne (hxm.2.trans ht.2) hx⟩
  rw [← h1, h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- `∫_0^y 1_(l, r) f = ∫_{min y l}^{min y r} f`. -/
private lemma integral_indicator_Ioo {l r y : ℝ} (f : ℝ → ℝ) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hy : 0 ≤ y) :
    ∫ t in (0 : ℝ)..y, (Ioo l r).indicator f t = ∫ t in (min y l)..(min y r), f t := by
  have e : Ioc (max 0 l) (min y r) = Ioc (min y l) (min y r) := by
    rw [max_eq_right hl]
    rcases le_total y l with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hlr), Ioc_self,
        Ioc_eq_empty (not_lt.2 h)]
    · rw [min_eq_right h]
  rw [intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_of_le (min_le_min_left _ hlr),
    integral_congr_ae (ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Ioc)),
    setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, e]

/-- `∫_x^y (Φ' - c) = (Φ(y) - c y) - (Φ(x) - c x)`. -/
private lemma IsEntropyFunction.integral_rightSlope_sub (hΦ : IsEntropyFunction Φ) (c : ℝ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∫ t in x..y, (rightSlope Φ t - c) = (Φ y - c * y) - (Φ x - c * x) := by
  have hi : IntervalIntegrable (rightSlope Φ) volume x y := by
    refine hΦ.intervalIntegrable_rightSlope.mono_set ?_
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hx hy
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    hΦ.integral_rightSlope hx hxy hy, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- If `F(y) = -w(min y (1/2))` on `[0, 1]` and `w(u)` is integrable, then so is `F(u)`: the set
`{u > 1/2}` has finite measure. -/
private lemma integrable_comp_of_eq_min_half {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u : X → ℝ} {w F : ℝ → ℝ} (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) (hui : Integrable u ν)
    (hw : Integrable (fun x ↦ w (u x)) ν) (hF : Continuous F)
    (hFw : ∀ y ∈ Icc (0 : ℝ) 1, F y = -w (min y (1 / 2))) :
    Integrable (fun x ↦ F (u x)) ν := by
  have hfin : ν {x | 1 / 2 < u x} < ∞ := hui.measure_gt_lt_top (by norm_num)
  have hnm : NullMeasurableSet {x | 1 / 2 < u x} ν :=
    nullMeasurableSet_lt aemeasurable_const hui.aemeasurable
  have hbound : Integrable (fun x ↦ ‖w (u x)‖ +
      {x | 1 / 2 < u x}.indicator (fun _ ↦ ‖w (1 / 2)‖) x) ν :=
    hw.norm.add ((integrable_indicator_iff₀ hnm).2 (integrableOn_const hfin.ne))
  refine hbound.mono' (hF.comp_aestronglyMeasurable hui.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [hFw _ (hu01 x), norm_neg]
  rcases le_or_gt (u x) (1 / 2) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
  · rw [min_eq_right h.le, indicator_of_mem (show x ∈ {x | 1 / 2 < u x} from h)]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- The layer cake formula for `F(u)`, `F(y) = ∫_0^y g`, with `g ≥ 0` supported in `(0, 1)`. -/
private lemma layer_cake {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : X → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hui : Integrable u ν) {g : ℝ → ℝ} (hg : Integrable g)
    (hg0 : ∀ t, 0 ≤ g t) (hsupp : ∀ t ∉ Ioo (0 : ℝ) 1, g t = 0)
    (hF : Integrable (fun x ↦ ∫ t in (0 : ℝ)..(u x), g t) ν) :
    IntegrableOn (fun t ↦ ν.real {x | t < u x} * g t) (Ioc 0 1) ∧
      ∫ x, (∫ t in (0 : ℝ)..(u x), g t) ∂ν = ∫ t in (0 : ℝ)..1, ν.real {x | t < u x} * g t := by
  have hF0 : ∀ x, 0 ≤ ∫ t in (0 : ℝ)..(u x), g t := fun x ↦
    intervalIntegral.integral_nonneg (hu0 x) fun t _ ↦ hg0 t
  have key := lintegral_comp_eq_lintegral_meas_lt_mul ν (f := u) (g := g) (ae_of_all _ hu0)
    hui.aemeasurable (fun t _ ↦ hg.intervalIntegrable) (ae_of_all _ hg0)
  have hfin : ∀ t ∈ Ioi (0 : ℝ), ν {x | t < u x} < ∞ := fun t ht ↦ hui.measure_gt_lt_top ht
  have hmeas : AEStronglyMeasurable (fun t ↦ ν.real {x | t < u x} * g t)
      (volume.restrict (Ioi 0)) := by
    have : Antitone fun t : ℝ ↦ ν {x | t < u x} := fun _ _ hst ↦
      measure_mono fun _ hx ↦ lt_of_le_of_lt hst hx
    exact (this.measurable.ennreal_toReal.aestronglyMeasurable).mul
      hg.aestronglyMeasurable.restrict
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ ν.real {x | t < u x} * g t :=
    ae_of_all _ fun t ↦ mul_nonneg measureReal_nonneg (hg0 t)
  have e : ∫⁻ t in Ioi 0, ν {x | t < u x} * ENNReal.ofReal (g t) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (ν.real {x | t < u x} * g t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (hfin t ht).ne]
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF0)] at key
  have hint : IntegrableOn (fun t ↦ ν.real {x | t < u x} * g t) (Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).1 (key ▸ ENNReal.ofReal_ne_top)
  refine ⟨hint.mono_set Ioc_subset_Ioi_self, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF0) (integral_nonneg_of_ae hnn)] at key
  rw [key, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self fun t ht ↦ ?_
  rw [hsupp t fun h ↦ ht.2 (Ioo_subset_Ioc_self h), mul_zero]

/-- The part `-(Φ' - Φ'(1/2)) ≥ 0` of `Φ'` on `(0, 1/2)`. -/
private noncomputable def slopeBelow (Φ : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo (0 : ℝ) (1 / 2)).indicator fun t ↦ -(rightSlope Φ t - rightSlope Φ (1 / 2))

/-- The part `Φ' - Φ'(1/2) ≥ 0` of `Φ'` on `(1/2, 1)`. -/
private noncomputable def slopeAbove (Φ : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo (1 / 2 : ℝ) 1).indicator fun t ↦ rightSlope Φ t - rightSlope Φ (1 / 2)

private lemma half_mem_Ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- `Φ' - c` is integrable on `(0, 1)`. -/
private lemma IsEntropyFunction.integrableOn_rightSlope_sub (hΦ : IsEntropyFunction Φ) (c : ℝ) :
    IntegrableOn (fun t ↦ rightSlope Φ t - c) (Ioo 0 1) :=
  (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    hΦ.intervalIntegrable_rightSlope).mono_set Ioo_subset_Ioc_self).sub
    (integrableOn_const (by simp))

private lemma IsEntropyFunction.integrable_slopeBelow (hΦ : IsEntropyFunction Φ) :
    Integrable (slopeBelow Φ) :=
  ((hΦ.integrableOn_rightSlope_sub _).mono_set
    (Ioo_subset_Ioo_right half_mem_Ioo.2.le)).neg.integrable_indicator measurableSet_Ioo

private lemma IsEntropyFunction.integrable_slopeAbove (hΦ : IsEntropyFunction Φ) :
    Integrable (slopeAbove Φ) :=
  ((hΦ.integrableOn_rightSlope_sub _).mono_set
    (Ioo_subset_Ioo_left half_mem_Ioo.1.le)).integrable_indicator measurableSet_Ioo

private lemma IsEntropyFunction.slopeBelow_nonneg (hΦ : IsEntropyFunction Φ) (t : ℝ) :
    0 ≤ slopeBelow Φ t :=
  indicator_nonneg (fun _ hx ↦ neg_nonneg.2 (sub_nonpos.2 (hΦ.monotoneOn_rightSlope
    (Ioo_subset_Ioo_right half_mem_Ioo.2.le hx) half_mem_Ioo hx.2.le))) t

private lemma IsEntropyFunction.slopeAbove_nonneg (hΦ : IsEntropyFunction Φ) (t : ℝ) :
    0 ≤ slopeAbove Φ t :=
  indicator_nonneg (fun _ hx ↦ sub_nonneg.2 (hΦ.monotoneOn_rightSlope half_mem_Ioo
    (Ioo_subset_Ioo_left half_mem_Ioo.1.le hx) hx.1.le)) t

/-- The primitive of `slopeBelow`. -/
private lemma IsEntropyFunction.integral_slopeBelow (hΦ : IsEntropyFunction Φ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ∫ t in (0 : ℝ)..y, slopeBelow Φ t =
      -(Φ (min y (1 / 2)) - rightSlope Φ (1 / 2) * min y (1 / 2)) := by
  have h2 := half_mem_Ioo
  rw [slopeBelow, integral_indicator_Ioo _ le_rfl h2.1.le hy.1, min_eq_right hy.1,
    intervalIntegral.integral_neg,
    hΦ.integral_rightSlope_sub _ le_rfl (le_min hy.1 h2.1.le) ((min_le_left _ _).trans hy.2),
    hΦ.map_zero]
  ring

/-- The primitive of `slopeAbove`. -/
private lemma IsEntropyFunction.integral_slopeAbove (hΦ : IsEntropyFunction Φ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ∫ t in (0 : ℝ)..y, slopeAbove Φ t =
      (Φ y - rightSlope Φ (1 / 2) * y) + ∫ t in (0 : ℝ)..y, slopeBelow Φ t := by
  have h2 := half_mem_Ioo
  rw [hΦ.integral_slopeBelow hy, slopeAbove, integral_indicator_Ioo _ h2.1.le h2.2.le hy.1,
    min_eq_left hy.2,
    hΦ.integral_rightSlope_sub _ (le_min hy.1 h2.1.le) (min_le_left _ _) hy.2]
  ring

/-- `Φ' = Φ'(1/2) - slopeBelow + slopeAbove` on `(0, 1)`, except at `1/2`. -/
private lemma rightSlope_mul_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hth : t ≠ 1 / 2) (m : ℝ) :
    rightSlope Φ t * m = rightSlope Φ (1 / 2) * (m * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) t) -
      m * slopeBelow Φ t + m * slopeAbove Φ t := by
  rw [indicator_of_mem ht]
  rcases hth.lt_or_gt with h | h
  · rw [slopeBelow, slopeAbove, indicator_of_mem (show t ∈ Ioo (0 : ℝ) (1 / 2) from ⟨ht.1, h⟩),
      indicator_of_notMem fun hm : t ∈ Ioo (1 / 2 : ℝ) 1 ↦ lt_asymm h hm.1]
    ring
  · rw [slopeBelow, slopeAbove, indicator_of_notMem fun hm : t ∈ Ioo (0 : ℝ) (1 / 2) ↦
        lt_asymm h hm.2, indicator_of_mem (show t ∈ Ioo (1 / 2 : ℝ) 1 from ⟨h, ht.2⟩)]
    ring

/-- The layer cake formula for `Φ(u)`, on any measure space. -/
theorem IsEntropyFunction.integral_comp_eq (hΦ : IsEntropyFunction Φ) {X : Type*}
    [MeasurableSpace X] {ν : Measure X} {u : X → ℝ}
    (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) (hui : Integrable u ν) (hi : Integrable (fun x ↦ Φ (u x)) ν) :
    IntervalIntegrable (fun t ↦ rightSlope Φ t * ν.real {x | t < u x}) volume 0 1 ∧
      ∫ x, Φ (u x) ∂ν = ∫ t in (0 : ℝ)..1, rightSlope Φ t * ν.real {x | t < u x} := by
  set c := rightSlope Φ (1 / 2)
  set g₁ := slopeBelow Φ
  set g₂ := slopeAbove Φ
  set g₃ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun _ ↦ 1 with hg₃
  have hi₁ : Integrable g₁ := hΦ.integrable_slopeBelow
  have hi₃ : Integrable g₃ :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have hF₂ : ∀ y ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..y, g₂ t =
      (Φ y - c * y) + ∫ t in (0 : ℝ)..y, g₁ t := fun y hy ↦ hΦ.integral_slopeAbove hy
  have hF₃ : ∀ y ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..y, g₃ t = y := by
    intro y hy
    rw [hg₃, integral_indicator_Ioo _ le_rfl zero_le_one hy.1, min_eq_right hy.1, min_eq_left hy.2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  -- integrability
  have hw : Integrable (fun x ↦ Φ (u x) - c * u x) ν := hi.sub (hui.const_mul c)
  have hI₁ : Integrable (fun x ↦ ∫ t in (0 : ℝ)..(u x), g₁ t) ν :=
    integrable_comp_of_eq_min_half (w := fun y ↦ Φ y - c * y) hu01 hui hw
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hi₁.intervalIntegrable) 0)
      fun y hy ↦ hΦ.integral_slopeBelow hy
  have hI₂ : Integrable (fun x ↦ ∫ t in (0 : ℝ)..(u x), g₂ t) ν :=
    (hw.add hI₁).congr (ae_of_all _ fun x ↦ (hF₂ _ (hu01 x)).symm)
  have hI₃ : Integrable (fun x ↦ ∫ t in (0 : ℝ)..(u x), g₃ t) ν :=
    hui.congr (ae_of_all _ fun x ↦ (hF₃ _ (hu01 x)).symm)
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ (hu01 x).1
  obtain ⟨hA₁, hB₁⟩ := layer_cake hu0 hui hi₁ hΦ.slopeBelow_nonneg
    (fun t ht ↦ indicator_of_notMem
      (fun h ↦ ht (Ioo_subset_Ioo_right half_mem_Ioo.2.le h)) _) hI₁
  obtain ⟨hA₂, hB₂⟩ := layer_cake hu0 hui hΦ.integrable_slopeAbove hΦ.slopeAbove_nonneg
    (fun t ht ↦ indicator_of_notMem
      (fun h ↦ ht (Ioo_subset_Ioo_left half_mem_Ioo.1.le h)) _) hI₂
  obtain ⟨hA₃, hB₃⟩ := layer_cake hu0 hui hi₃
    (fun t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t)
    (fun t ht ↦ indicator_of_notMem ht _) hI₃
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hA₁ hA₂ hA₃
  have hae : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 →
      rightSlope Φ t * ν.real {x | t < u x} = c * (ν.real {x | t < u x} * g₃ t) -
        ν.real {x | t < u x} * g₁ t + ν.real {x | t < u x} * g₂ t := by
    filter_upwards [Measure.ae_ne volume 1, Measure.ae_ne volume (1 / 2)] with t ht1 hth htm
    rw [uIoc_of_le zero_le_one] at htm
    exact rightSlope_mul_eq ⟨htm.1, lt_of_le_of_ne htm.2 ht1⟩ hth _
  have hsum := ((hA₃.const_mul c).sub hA₁).add hA₂
  refine ⟨hsum.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
    (hae.mono fun t ht htm ↦ (ht htm).symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add ((hA₃.const_mul c).sub hA₁) hA₂,
    intervalIntegral.integral_sub (hA₃.const_mul c) hA₁, intervalIntegral.integral_const_mul,
    ← hB₁, ← hB₂, ← hB₃, ← integral_const_mul, ← integral_sub (hI₃.const_mul c) hI₁,
    ← integral_add ((hI₃.const_mul c).sub' hI₁) hI₂]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [hF₂ _ (hu01 x), hF₃ _ (hu01 x)]
  ring

/-- Integrability on `(0, 1)` passes to subintervals. -/
private lemma intervalIntegrable_sub_unit {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume x y :=
  hf.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

/-- The comparison when `d ≤ 0` on the whole of `(0, 1)`: then `d = 0` almost everywhere. -/
private lemma le_integral_mul_of_nonpos {sl d : ℝ → ℝ} {a b δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hsab : sl a ≤ sl b) (hdi : IntervalIntegrable d volume 0 1)
    (hd0 : ∫ t in (0 : ℝ)..1, d t = 0) (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, d t ≤ 0)
    (hδa : δ ≤ ∫ t in a..1, d t) :
    (sl b - sl a) * δ ≤ ∫ t in (0 : ℝ)..1, sl t * d t := by
  have hae : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 → d t = 0 := by
    have hneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t ↦ -d t := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦
        neg_nonneg.2 (h1 t ht))
    have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (f := fun t ↦ -d t)
      zero_le_one hneg hdi.neg).1 (by rw [intervalIntegral.integral_neg, hd0, neg_zero])
    refine (ae_restrict_iff' measurableSet_Ioc).1 (this.mono fun t ht ↦ ?_)
    exact neg_eq_zero.1 ht
  have hz : ∫ t in (0 : ℝ)..1, sl t * d t = 0 := by
    refine intervalIntegral.integral_zero_ae (hae.mono fun t ht htm ↦ ?_)
    rw [uIoc_of_le zero_le_one] at htm
    rw [ht htm, mul_zero]
  have hz' : ∫ t in a..1, d t = 0 := by
    refine intervalIntegral.integral_zero_ae (hae.mono fun t ht htm ↦ ?_)
    rw [uIoc_of_le ha1] at htm
    exact ht ⟨ha.trans htm.1, htm.2⟩
  rw [hz]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hsab) (hz' ▸ hδa)

/-- The lower bound of `∫_0^a (sl - sl ts) d` at the left of the change of sign `ts` of `d`. -/
private lemma mul_le_integral_left {sl d : ℝ → ℝ} (hsl : MonotoneOn sl (Ioo 0 1))
    {ts a δ e : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hats : a ≤ ts)
    (hdi : IntervalIntegrable d volume 0 1)
    (hqi : IntervalIntegrable (fun t ↦ (sl t - sl ts) * d t) volume 0 1)
    (hd0 : ∫ t in (0 : ℝ)..1, d t = 0) (h1 : ∀ t ∈ Ioo 0 ts, d t ≤ 0)
    (hδa : δ ≤ ∫ t in a..1, d t) (he : 0 ≤ e) (hec : e ≤ sl ts - sl a) :
    e * δ ≤ ∫ t in (0 : ℝ)..a, (sl t - sl ts) * d t := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ham : a ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_unit hdi h0m ham) (intervalIntegrable_sub_unit hdi ham h1m)
  have htail : ∫ t in (0 : ℝ)..a, -d t = ∫ t in a..1, d t := by
    rw [intervalIntegral.integral_neg]
    linarith
  refine (mul_le_mul_of_nonneg_left (htail ▸ hδa) he).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo ha.1.le
    ((intervalIntegrable_sub_unit hdi h0m ham).neg.const_mul e)
    (intervalIntegrable_sub_unit hqi h0m ham) fun t ht ↦ ?_
  have htm : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ha.2⟩
  have hdt : d t ≤ 0 := h1 t ⟨ht.1, ht.2.trans_le hats⟩
  have hst := hsl htm ha ht.2.le
  have := mul_le_mul_of_nonneg_right (show e ≤ sl ts - sl t by linarith) (neg_nonneg.2 hdt)
  linear_combination this

/-- The lower bound of `∫_b^1 (sl - sl ts) d` at the right of the change of sign `ts` of `d`. -/
private lemma mul_le_integral_right {sl d : ℝ → ℝ} (hsl : MonotoneOn sl (Ioo 0 1))
    {ts b δ e : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (htsb : ts ≤ b)
    (hdi : IntervalIntegrable d volume 0 1)
    (hqi : IntervalIntegrable (fun t ↦ (sl t - sl ts) * d t) volume 0 1)
    (h2 : ∀ t ∈ Ioo ts 1, 0 ≤ d t) (hδb : δ ≤ ∫ t in b..1, d t) (he : 0 ≤ e)
    (hec : e ≤ sl b - sl ts) : e * δ ≤ ∫ t in b..1, (sl t - sl ts) * d t := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbm : b ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hb
  refine (mul_le_mul_of_nonneg_left hδb he).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hb.2.le
    ((intervalIntegrable_sub_unit hdi hbm h1m).const_mul e)
    (intervalIntegrable_sub_unit hqi hbm h1m) fun t ht ↦ ?_
  have htm : t ∈ Ioo (0 : ℝ) 1 := ⟨hb.1.trans ht.1, ht.2⟩
  have hdt : 0 ≤ d t := h2 t ⟨htsb.trans_lt ht.1, ht.2⟩
  have hst := hsl hb htm ht.1.le
  exact mul_le_mul_of_nonneg_right (by linarith) hdt

/-- The integrals of `(sl - sl ts) d` are not negative if `d` changes sign at `ts`. -/
private lemma integral_sub_mul_nonneg {sl d : ℝ → ℝ} (hsl : MonotoneOn sl (Ioo 0 1)) {ts x y : ℝ}
    (hts : ts ∈ Ioo (0 : ℝ) 1) (h1 : ∀ t ∈ Ioo 0 ts, d t ≤ 0) (h2 : ∀ t ∈ Ioo ts 1, 0 ≤ d t)
    (hqi : IntervalIntegrable (fun t ↦ (sl t - sl ts) * d t) volume x y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : 0 ≤ ∫ t in x..y, (sl t - sl ts) * d t := by
  have hq0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (sl t - sl ts) * d t := by
    intro t ht
    rcases lt_trichotomy t ts with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hsl ht hts h.le)) (h1 t ⟨ht.1, h⟩)
    · rw [h, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.2 (hsl hts ht h.le)) (h2 t ⟨h, ht.2⟩)
  have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ (0 : ℝ)) hxy
    intervalIntegrable_const hqi fun t ht ↦ hq0 t ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩
  simpa using this

/-- The comparison when `d` changes sign at `ts < 1`: subtract `sl ts * ∫ d = 0`, so that the
integrand is not negative. -/
private lemma le_integral_mul_of_crossing {sl d : ℝ → ℝ} (hsl : MonotoneOn sl (Ioo 0 1))
    {ts a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (htsm : ts ∈ Ioo (0 : ℝ) 1)
    (hdi : IntervalIntegrable d volume 0 1)
    (hsdi : IntervalIntegrable (fun t ↦ sl t * d t) volume 0 1)
    (hd0 : ∫ t in (0 : ℝ)..1, d t = 0) (h1 : ∀ t ∈ Ioo 0 ts, d t ≤ 0)
    (h2 : ∀ t ∈ Ioo ts 1, 0 ≤ d t) (hδa : δ ≤ ∫ t in a..1, d t)
    (hδb : δ ≤ ∫ t in b..1, d t) :
    (sl b - sl a) * δ ≤ ∫ t in (0 : ℝ)..1, sl t * d t := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have ham : a ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha'
  have hbm : b ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hb'
  have hsab : sl a ≤ sl b := hsl ha' hb' hab.le
  set c := sl ts
  set q : ℝ → ℝ := fun t ↦ (sl t - c) * d t with hq
  have hqi : IntervalIntegrable q volume 0 1 := by
    simp only [hq, sub_mul]
    exact hsdi.sub (hdi.const_mul c)
  have hqint : ∫ t in (0 : ℝ)..1, sl t * d t = ∫ t in (0 : ℝ)..1, q t := by
    simp only [hq, sub_mul]
    rw [intervalIntegral.integral_sub hsdi (hdi.const_mul c),
      intervalIntegral.integral_const_mul, hd0, mul_zero, sub_zero]
  have hsub : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, IntervalIntegrable q volume x y :=
    fun _ hx _ hy ↦ intervalIntegrable_sub_unit hqi hx hy
  have hqpos : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ ∫ t in x..y, q t := fun x y hx hxy hy ↦
    integral_sub_mul_nonneg hsl htsm h1 h2
      (hsub x ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩) hx hxy hy
  have hleft : ∀ e, a ≤ ts → 0 ≤ e → e ≤ c - sl a → e * δ ≤ ∫ t in (0 : ℝ)..a, q t :=
    fun e hats he hec ↦ mul_le_integral_left hsl ha' hats hdi hqi hd0 h1 hδa he hec
  have hright : ∀ e, ts ≤ b → 0 ≤ e → e ≤ sl b - c → e * δ ≤ ∫ t in b..1, q t :=
    fun e htsb he hec ↦ mul_le_integral_right hsl hb' htsb hdi hqi h2 hδb he hec
  have hsplit := fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦
    (intervalIntegral.integral_add_adjacent_intervals (hsub 0 h0m x hx)
      (hsub x hx 1 h1m)).symm
  rw [hqint]
  rcases le_or_gt b ts with hbts | htsb
  · have hsc : sl b ≤ c := hsl hb' htsm hbts
    have h := hleft _ (hab.le.trans hbts) (sub_nonneg.2 hsab) (sub_le_sub_right hsc _)
    rw [hsplit a ham]
    exact h.trans (le_add_of_nonneg_right (hqpos a 1 ha.le ham.2 le_rfl))
  rcases le_or_gt ts a with htsa | hats
  · have hsc : c ≤ sl a := hsl htsm ha' htsa
    have h := hright _ htsb.le (sub_nonneg.2 hsab) (sub_le_sub_left hsc _)
    rw [hsplit b hbm]
    exact h.trans (le_add_of_nonneg_left (hqpos 0 b le_rfl hbm.1 hbm.2))
  · have hac : sl a ≤ c := hsl ha' htsm hats.le
    have hcb : c ≤ sl b := hsl htsm hb' htsb.le
    have hl := hleft _ hats.le (sub_nonneg.2 hac) le_rfl
    have hr := hright _ htsb.le (sub_nonneg.2 hcb) le_rfl
    have hmid := hqpos a b ha.le hab.le hbm.2
    have hsplit' := intervalIntegral.integral_add_adjacent_intervals
      (hsub 0 h0m a ham) (hsub a ham b hbm)
    rw [hsplit b hbm, ← hsplit']
    linear_combination hl + hr + hmid

/-- The comparison of two distribution functions `μ`, `ν` of total mass `1` that cross once, at
`ts`: `∫ Φ' (ν - μ)` is at least `(Φ'(b) - Φ'(a))` times one of the two tails. -/
theorem IsEntropyFunction.le_integral_rightSlope_mul (hΦ : IsEntropyFunction Φ) {μ ν : ℝ → ℝ}
    {ts a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hts : ts ∈ Ioc (0 : ℝ) 1)
    (hμ : IntervalIntegrable μ volume 0 1) (hν : IntervalIntegrable ν volume 0 1)
    (hΦμ : IntervalIntegrable (fun t ↦ rightSlope Φ t * μ t) volume 0 1)
    (hΦν : IntervalIntegrable (fun t ↦ rightSlope Φ t * ν t) volume 0 1)
    (heq : ∫ t in (0 : ℝ)..1, μ t = ∫ t in (0 : ℝ)..1, ν t)
    (h1 : ∀ t ∈ Ioo 0 ts, ν t ≤ μ t) (h2 : ∀ t ∈ Ioo ts 1, μ t ≤ ν t)
    (hδa : δ ≤ ∫ t in a..1, (ν t - μ t)) (hδb : δ ≤ ∫ t in b..1, (ν t - μ t)) :
    (rightSlope Φ b - rightSlope Φ a) * δ ≤ ∫ t in (0 : ℝ)..1, rightSlope Φ t * (ν t - μ t) := by
  set d : ℝ → ℝ := fun t ↦ ν t - μ t with hd
  have hdi : IntervalIntegrable d volume 0 1 := hν.sub hμ
  have hsdi : IntervalIntegrable (fun t ↦ rightSlope Φ t * d t) volume 0 1 := by
    simp only [hd, mul_sub]
    exact hΦν.sub hΦμ
  have hd0 : ∫ t in (0 : ℝ)..1, d t = 0 := by
    rw [intervalIntegral.integral_sub hν hμ, heq, sub_self]
  change (rightSlope Φ b - rightSlope Φ a) * δ ≤ ∫ t in (0 : ℝ)..1, rightSlope Φ t * d t
  change δ ≤ ∫ t in a..1, d t at hδa
  change δ ≤ ∫ t in b..1, d t at hδb
  have hneg : ∀ t ∈ Ioo 0 ts, d t ≤ 0 := fun t ht ↦ sub_nonpos.2 (h1 t ht)
  rcases hts.2.eq_or_lt with h1ts | hts1
  · exact le_integral_mul_of_nonpos ha (hab.trans hb).le
      (hΦ.monotoneOn_rightSlope ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab.le) hdi hd0
      (fun t ht ↦ hneg t (h1ts ▸ ht)) hδa
  · exact le_integral_mul_of_crossing hΦ.monotoneOn_rightSlope ha hab hb ⟨hts.1, hts1⟩ hdi hsdi
      hd0 hneg (fun t ht ↦ sub_nonneg.2 (h2 t ht)) hδa hδb

/-- The layer cake formula for `Φ(u) - Φ(u₀)`, where `u₀` is the density of the constant `1`. -/
private lemma IsEntropyFunction.integral_rightSlope_mul_sub (hΦ : IsEntropyFunction Φ)
    {N k : ℕ} {R : Fin k → ℂ[X]} (hN : N ≠ 0) (hR : IsNormalizedFamily N R) :
    IntervalIntegrable (fun t ↦ rightSlope Φ t * famSuperlevel N R t) volume 0 1 ∧
      IntervalIntegrable (fun t ↦ rightSlope Φ t * modelSuperlevel N t) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, rightSlope Φ t * (modelSuperlevel N t - famSuperlevel N R t) =
        (∫ z, Φ (density N 1 z) ∂chordalMeasure) -
          ∫ z, Φ (famDensity N R z) ∂chordalMeasure := by
  have h1deg : (1 : ℂ[X]).natDegree ≤ N := natDegree_one.trans_le (Nat.zero_le _)
  have hcomp : ∀ u : ℂ → ℝ, Continuous u → (∀ z, u z ∈ Icc (0 : ℝ) 1) →
      Integrable u chordalMeasure ∧ Integrable (fun z ↦ Φ (u z)) chordalMeasure := by
    intro u hu hu01
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ.continuousOn
    exact ⟨Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hu01 z).1]
        exact (hu01 z).2),
      Integrable.of_bound (hΦ.continuousOn.comp_continuous hu hu01).aestronglyMeasurable M
        (ae_of_all _ fun z ↦ hM _ (hu01 z))⟩
  have hu01 : ∀ z, famDensity N R z ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨famDensity_nonneg N R z, hR.density_le_one z⟩
  have hv01 : ∀ z, density N 1 z ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨density_nonneg N 1 z, (density_le h1deg z).trans_eq (by rw [polyNorm_one_eq_one, one_pow])⟩
  obtain ⟨hui, hΦui⟩ := hcomp _ (continuous_famDensity N R) hu01
  obtain ⟨hvi, hΦvi⟩ := hcomp _ (continuous_density N 1) hv01
  obtain ⟨hμs, hμe⟩ := hΦ.integral_comp_eq hu01 hui hΦui
  obtain ⟨hνs, hνe⟩ := hΦ.integral_comp_eq hv01 hvi hΦvi
  have hsup : EqOn (fun t ↦ rightSlope Φ t * chordalMeasure.real {z | t < density N 1 z})
      (fun t ↦ rightSlope Φ t * modelSuperlevel N t) (uIcc 0 1) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact congrArg _ (superlevel_one hN ht)
  replace hνs := hνs.congr (hsup.mono uIoc_subset_uIcc)
  rw [intervalIntegral.integral_congr hsup] at hνe
  change IntervalIntegrable (fun t ↦ rightSlope Φ t * famSuperlevel N R t) volume 0 1 at hμs
  change _ = ∫ t in (0 : ℝ)..1, rightSlope Φ t * famSuperlevel N R t at hμe
  refine ⟨hμs, hνs, ?_⟩
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub hνs hμs, ← hνe, ← hμe]

/-- **Theorem 1.2** for normalized families. -/
theorem IsEntropyFunction.exists_one_sub_famSup_le (hΦ : IsEntropyFunction Φ) :
    ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 → IsNormalizedFamily N R →
      1 - famSup N R ≤ C * (-((N + 1) * ∫ z, Φ (famDensity N R z) ∂chordalMeasure) -
        wehrlEntropy N Φ 1) := by
  obtain ⟨a, b, ha, hab, hb, hsab⟩ := hΦ.exists_rightSlope_lt
  obtain ⟨C, hC, HC⟩ := ConcStab.exists_le_rightMass
  obtain ⟨ca, hca, Ha⟩ := exists_le_integral_sub (t₀ := a) ⟨ha, hab.trans hb⟩ hC.1
  obtain ⟨cb, hcb, Hb⟩ := exists_le_integral_sub (t₀ := b) ⟨ha.trans hab, hb⟩ hC.1
  set c := min ca cb
  have hc0 : 0 < c := lt_min hca hcb
  have hS : 0 < rightSlope Φ b - rightSlope Φ a := sub_pos.2 hsab
  refine ⟨((rightSlope Φ b - rightSlope Φ a) * c)⁻¹, inv_pos.2 (mul_pos hS hc0),
    fun N k R hN hR ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hP := hR.isProfile hN
  set T := famSup N R
  have hT : 0 ≤ 1 - T := sub_nonneg.2 hP.mem_Ioc.2
  set μ := famSuperlevel N R
  set ν := modelSuperlevel N with hν
  have hνi : IntervalIntegrable ν volume 0 1 :=
    (continuous_modelSuperlevel N).intervalIntegrable _ _
  obtain ⟨hμs, hνs, hdiff⟩ := hΦ.integral_rightSlope_mul_sub hN hR
  -- the comparison
  have hR' : C / N * (1 - T) ≤ rightMass N μ := HC N k R hN hR
  have hcN : ∀ d : ℝ, c ≤ d → c / N * (1 - T) ≤ d / N * (1 - T) := fun d hd ↦
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd hNpos.le) hT
  have hcross := hP.crossing_mem
  have key := hΦ.le_integral_rightSlope_mul (μ := μ) (ν := ν) (ts := crossing N μ)
    (δ := c / N * (1 - T)) ha hab hb ⟨hcross.1, hcross.2.trans hP.mem_Ioc.2⟩
    hP.antitone.intervalIntegrable hνi hμs hνs
    (by rw [hP.integral_eq, hν, integral_modelSuperlevel hN])
    (fun t ht ↦ hP.le_of_lt_crossing ht)
    (fun t ht ↦ hP.le_of_crossing_lt ⟨ht.1, ht.2.le⟩)
    ((hcN ca (min_le_left _ _)).trans (Ha N μ T hP hR'))
    ((hcN cb (min_le_right _ _)).trans (Hb N μ T hP hR'))
  rw [hdiff] at key
  have hent : wehrlEntropy N Φ 1 = -((N + 1) * ∫ z, Φ (density N 1 z) ∂chordalMeasure) := by
    simp only [wehrlEntropy, polyNorm_one_eq_one, one_pow, div_one]
  rw [hent, inv_mul_eq_div, le_div_iff₀ (mul_pos hS hc0)]
  have hX : 0 ≤ (rightSlope Φ b - rightSlope Φ a) * (c / N * (1 - T)) :=
    mul_nonneg hS.le (mul_nonneg (div_nonneg hc0.le hNpos.le) hT)
  have h2 := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ N + 1 by positivity)
  have h3 : (1 - T) * ((rightSlope Φ b - rightSlope Φ a) * c) =
      N * ((rightSlope Φ b - rightSlope Φ a) * (c / N * (1 - T))) := by
    field_simp
  rw [h3]
  refine (mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ N + 1 by linarith) hX).trans
    (h2.trans_eq ?_)
  ring

end ConcStab
