/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs

/-!
# Distribution functions of the profiles

The part of Section 2 and of the proof of Theorem 1.2 that uses only the distribution function `μ`:
the crossing of `μ` and `μ₀` (Lemma 2.3), Lemma 2.4 and the lower bound of `∫ (μ₀ - μ)`. All is
stated for an abstract function `μ` with the properties of Lemma 2.2. It can have jumps.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- The properties of the distribution function `μ` of `u`, with `T = sup u`. -/
structure IsProfile (N : ℕ) (μ : ℝ → ℝ) (T : ℝ) : Prop where
  ne_zero : N ≠ 0
  mem_Ioc : T ∈ Ioc (0 : ℝ) 1
  antitone : Antitone μ
  nonneg : ∀ t, 0 ≤ μ t
  le_one : ∀ t, μ t ≤ 1
  eq_zero : ∀ t, T ≤ t → μ t = 0
  monotoneOn : MonotoneOn (fun t ↦ (1 - μ t) / t ^ (1 / (N : ℝ))) (Ioo 0 T)
  integral_eq : ∫ t in (0 : ℝ)..1, μ t = 1 / (N + 1)

/-- The crossing point `t*` of `μ` and `μ₀`. -/
noncomputable def crossing (N : ℕ) (μ : ℝ → ℝ) : ℝ :=
  sSup {t ∈ Ioo (0 : ℝ) 1 | modelSuperlevel N t ≤ μ t}

/-- `∫_{t*}^1 (μ₀ - μ) dt`. -/
noncomputable def rightMass (N : ℕ) (μ : ℝ → ℝ) : ℝ :=
  ∫ t in (crossing N μ)..1, (modelSuperlevel N t - μ t)

variable {N : ℕ} {μ : ℝ → ℝ} {T : ℝ}

/-! ### Elementary facts on `μ₀` and on profiles -/

private lemma modelSuperlevel_eq (N : ℕ) (t : ℝ) :
    modelSuperlevel N t = 1 - t ^ (1 / (N : ℝ)) := rfl

/-- The exponent `1 / N` is positive. -/
theorem one_div_natCast_pos (hN : N ≠ 0) : (0 : ℝ) < 1 / (N : ℝ) :=
  one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))

private lemma one_div_natCast_le_one (N : ℕ) : 1 / (N : ℝ) ≤ 1 :=
  (one_div (N : ℝ)).trans_le (Nat.cast_inv_le_one N)

/-- The distribution function `μ₀` of the constant `1` is continuous. -/
theorem continuous_modelSuperlevel (N : ℕ) : Continuous (modelSuperlevel N) :=
  continuous_const.sub (Real.continuous_rpow_const (by positivity))

/-- `μ₀(t) ≥ (1 - t) / N`. -/
theorem one_sub_div_le_modelSuperlevel (hN : N ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (1 - t) / N ≤ modelSuperlevel N t := by
  have := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) (one_div_natCast_pos hN).le
    (one_div_natCast_le_one N)
  rw [add_sub_cancel] at this
  rw [modelSuperlevel_eq, div_eq_inv_mul, ← one_div]
  linarith

private lemma modelSuperlevel_anti (N : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    modelSuperlevel N t ≤ modelSuperlevel N s :=
  sub_le_sub_left (Real.rpow_le_rpow hs hst (by positivity)) 1

private lemma IsProfile.intervalIntegrable (h : IsProfile N μ T) (a b : ℝ) :
    IntervalIntegrable μ volume a b :=
  h.antitone.intervalIntegrable

private lemma IsProfile.intervalIntegrable_sub (h : IsProfile N μ T) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ μ t - modelSuperlevel N t) volume a b :=
  (h.intervalIntegrable a b).sub ((continuous_modelSuperlevel N).intervalIntegrable a b)

/-- `∫_0^1 μ₀ = 1 / (N + 1)`. -/
theorem integral_modelSuperlevel (hN : N ≠ 0) :
    ∫ t in (0 : ℝ)..1, modelSuperlevel N t = 1 / (N + 1) := by
  have hα := one_div_natCast_pos hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  unfold modelSuperlevel
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((Real.continuous_rpow_const hα.le).intervalIntegrable _ _),
    integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by positivity)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  field_simp
  ring

/-- `μ` and `μ₀` have the same integral on `(0, 1)`. -/
theorem IsProfile.integral_sub_modelSuperlevel (h : IsProfile N μ T) :
    ∫ t in (0 : ℝ)..1, (μ t - modelSuperlevel N t) = 0 := by
  rw [intervalIntegral.integral_sub (h.intervalIntegrable 0 1)
    ((continuous_modelSuperlevel N).intervalIntegrable _ _),
    integral_modelSuperlevel h.ne_zero, h.integral_eq, sub_self]

/-- Lemma 2.2, second part: `(μ - μ₀) / t^(1/N)` does not increase on `(0, T)`. -/
theorem IsProfile.antitoneOn_sub_div (h : IsProfile N μ T) :
    AntitoneOn (fun t ↦ (μ t - modelSuperlevel N t) / t ^ (1 / (N : ℝ))) (Ioo 0 T) := by
  intro a ha b hb hab
  have key : ∀ t ∈ Ioo 0 T, (μ t - modelSuperlevel N t) / t ^ (1 / (N : ℝ)) =
      1 - (1 - μ t) / t ^ (1 / (N : ℝ)) := by
    intro t ht
    have : t ^ (1 / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
    rw [modelSuperlevel_eq]
    field_simp
    ring
  simp only [key a ha, key b hb]
  exact sub_le_sub_left (h.monotoneOn ha hb hab) 1

/-- Lemma 2.2, third part: `∫_0^t (μ - μ₀) / t^(1 + 1/N)` does not increase on `(0, T)`. -/
theorem IsProfile.antitoneOn_integral_div (h : IsProfile N μ T) :
    AntitoneOn (fun t ↦ (∫ τ in (0 : ℝ)..t, (μ τ - modelSuperlevel N τ)) /
      t ^ (1 + 1 / (N : ℝ))) (Ioo 0 T) := by
  have key : ∀ t ∈ Ioo 0 T, (∫ τ in (0 : ℝ)..t, (μ τ - modelSuperlevel N τ)) /
      t ^ (1 + 1 / (N : ℝ)) =
      ∫ s in (0 : ℝ)..1, (μ (t * s) - modelSuperlevel N (t * s)) / t ^ (1 / (N : ℝ)) := by
    intro t ht
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left
      (fun τ ↦ μ τ - modelSuperlevel N τ) ht.1.ne', mul_zero, mul_one, smul_eq_mul,
      Real.rpow_add ht.1, Real.rpow_one]
    field_simp
  have hint : ∀ t : ℝ, t ≠ 0 → IntervalIntegrable
      (fun s ↦ (μ (t * s) - modelSuperlevel N (t * s)) / t ^ (1 / (N : ℝ))) volume 0 1 := by
    intro t ht
    have := (h.intervalIntegrable_sub 0 t).comp_mul_left (c := t)
    rw [zero_div, div_self ht] at this
    exact this.div_const _
  intro a ha b hb hab
  simp only [key a ha, key b hb]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hint b hb.1.ne')
    (hint a ha.1.ne') fun s hs ↦ ?_
  have haS : a * s ∈ Ioo 0 T :=
    ⟨mul_pos ha.1 hs.1, (mul_le_of_le_one_right ha.1.le hs.2.le).trans_lt ha.2⟩
  have hbS : b * s ∈ Ioo 0 T :=
    ⟨mul_pos hb.1 hs.1, (mul_le_of_le_one_right hb.1.le hs.2.le).trans_lt hb.2⟩
  have hmono := h.antitoneOn_sub_div haS hbS (mul_le_mul_of_nonneg_right hab hs.1.le)
  have e : ∀ t : ℝ, 0 < t → (μ (t * s) - modelSuperlevel N (t * s)) / t ^ (1 / (N : ℝ)) =
      s ^ (1 / (N : ℝ)) *
        ((μ (t * s) - modelSuperlevel N (t * s)) / (t * s) ^ (1 / (N : ℝ))) := by
    intro t ht
    have h1 : t ^ (1 / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have h2 : s ^ (1 / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs.1 _).ne'
    rw [Real.mul_rpow ht.le hs.1.le]
    field_simp
  rw [e a ha.1, e b hb.1]
  exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hs.1.le _)

/-- Somewhere in `(0, 1)` the profile is at least `μ₀`: both have the same integral. -/
private lemma IsProfile.nonempty_crossingSet (h : IsProfile N μ T) :
    {t ∈ Ioo (0 : ℝ) 1 | modelSuperlevel N t ≤ μ t}.Nonempty := by
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  have hlt : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < modelSuperlevel N t - μ t := by
    intro t ht
    have : t ∉ {t ∈ Ioo (0 : ℝ) 1 | modelSuperlevel N t ≤ μ t} := by
      rw [hc]; exact notMem_empty t
    exact sub_pos.2 (not_le.1 fun hle ↦ this ⟨ht, hle⟩)
  have hm := (continuous_modelSuperlevel N).intervalIntegrable (μ := volume) 0 1
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (hm.sub (h.intervalIntegrable 0 1))
    hlt one_pos
  rw [intervalIntegral.integral_sub hm (h.intervalIntegrable 0 1),
    integral_modelSuperlevel h.ne_zero, h.integral_eq, sub_self] at this
  exact lt_irrefl _ this

/-- The points with `μ₀ ≤ μ` are below `T`. -/
private lemma IsProfile.lt_of_mem_crossingSet (h : IsProfile N μ T) {t : ℝ}
    (ht : t ∈ {t ∈ Ioo (0 : ℝ) 1 | modelSuperlevel N t ≤ μ t}) : t < T := by
  by_contra hc
  have h0 : μ t = 0 := h.eq_zero t (not_lt.1 hc)
  have hlt : t ^ (1 / (N : ℝ)) < 1 :=
    Real.rpow_lt_one ht.1.1.le ht.1.2 (one_div_natCast_pos h.ne_zero)
  have := ht.2
  rw [h0, modelSuperlevel_eq] at this
  linarith

private lemma bddAbove_crossingSet (N : ℕ) (μ : ℝ → ℝ) :
    BddAbove {t ∈ Ioo (0 : ℝ) 1 | modelSuperlevel N t ≤ μ t} :=
  ⟨1, fun _ ht ↦ ht.1.2.le⟩

/-- The crossing point lies in `(0, T]`. -/
theorem IsProfile.crossing_mem (h : IsProfile N μ T) : crossing N μ ∈ Ioc 0 T := by
  obtain ⟨t, ht⟩ := h.nonempty_crossingSet
  exact ⟨ht.1.1.trans_le (le_csSup (bddAbove_crossingSet N μ) ht),
    csSup_le ⟨t, ht⟩ fun s hs ↦ (h.lt_of_mem_crossingSet hs).le⟩

/-- `μ ≥ μ₀` before the crossing point. -/
theorem IsProfile.le_of_lt_crossing (h : IsProfile N μ T) {t : ℝ} (ht : t ∈ Ioo 0 (crossing N μ)) :
    modelSuperlevel N t ≤ μ t := by
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup h.nonempty_crossingSet ht.2
  have hsT := h.lt_of_mem_crossingSet hs
  have hmono := h.monotoneOn ⟨ht.1, hts.trans hsT⟩ ⟨hs.1.1, hsT⟩ hts.le
  have hs1 : (1 - μ s) / s ^ (1 / (N : ℝ)) ≤ 1 := by
    rw [div_le_one (Real.rpow_pos_of_pos hs.1.1 _)]
    have := hs.2
    rw [modelSuperlevel_eq] at this
    linarith
  have := (div_le_one (Real.rpow_pos_of_pos ht.1 _)).1 (hmono.trans hs1)
  rw [modelSuperlevel_eq]
  linarith

/-- `μ ≤ μ₀` after the crossing point. -/
theorem IsProfile.le_of_crossing_lt (h : IsProfile N μ T) {t : ℝ} (ht : t ∈ Ioc (crossing N μ) 1) :
    μ t ≤ modelSuperlevel N t := by
  have h0 := h.crossing_mem.1
  rcases ht.2.lt_or_eq with h1 | rfl
  · by_contra hc
    exact ht.1.not_ge (le_csSup (bddAbove_crossingSet N μ) ⟨⟨h0.trans ht.1, h1⟩, (not_le.1 hc).le⟩)
  · rw [h.eq_zero 1 h.mem_Ioc.2, modelSuperlevel_eq, Real.one_rpow, sub_self]

/-- (5) at the crossing point. -/
theorem IsProfile.rightMass_eq (h : IsProfile N μ T) :
    rightMass N μ = ∫ t in (0 : ℝ)..(crossing N μ), (μ t - modelSuperlevel N t) := by
  have htot := h.integral_sub_modelSuperlevel
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_sub 0 (crossing N μ)) (h.intervalIntegrable_sub _ 1)] at htot
  have : rightMass N μ = -∫ t in (crossing N μ)..1, (μ t - modelSuperlevel N t) := by
    rw [rightMass, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ (neg_sub _ _).symm
  linarith

/-- After the crossing point the integral of `μ₀ - μ` is not negative. -/
theorem IsProfile.integral_modelSuperlevel_sub_nonneg (h : IsProfile N μ T) {a b : ℝ}
    (ha : crossing N μ ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ ∫ t in a..b, (modelSuperlevel N t - μ t) := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ (0 : ℝ))
    (g := fun t ↦ modelSuperlevel N t - μ t) hab intervalIntegrable_const
    (((continuous_modelSuperlevel N).intervalIntegrable _ _).sub (h.intervalIntegrable _ _))
    fun t ht ↦ sub_nonneg.2 (h.le_of_crossing_lt ⟨ha.trans_lt ht.1, ht.2.le.trans hb⟩)
  simpa using this

/-- `0 ≤ ∫_{t*}^1 (μ₀ - μ)`. -/
theorem IsProfile.rightMass_nonneg (h : IsProfile N μ T) : 0 ≤ rightMass N μ :=
  h.integral_modelSuperlevel_sub_nonneg le_rfl (h.crossing_mem.2.trans h.mem_Ioc.2) le_rfl

/-- Above the supremum `T` the integral of `μ₀ - μ` is at least `(1 - a)² / (2N)`. -/
theorem IsProfile.sq_div_le_integral_sub (h : IsProfile N μ T) {a : ℝ} (ha : T ≤ a)
    (ha1 : a ≤ 1) : (1 - a) ^ 2 / 2 / N ≤ ∫ t in a..1, (modelSuperlevel N t - μ t) := by
  have h1 : ∫ t in a..1, (1 - t) / (N : ℝ) ≤ ∫ t in a..1, (modelSuperlevel N t - μ t) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ha1
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) / N).intervalIntegrable _ _)
      (((continuous_modelSuperlevel N).intervalIntegrable _ _).sub (h.intervalIntegrable _ _))
      fun t ht ↦ ?_
    rw [h.eq_zero t (ha.trans ht.1.le), sub_zero]
    exact one_sub_div_le_modelSuperlevel h.ne_zero
      (h.mem_Ioc.1.le.trans (ha.trans ht.1.le))
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x),
    integral_id, sub_self, zero_pow two_ne_zero, sub_zero] at h1
  exact h1

/-! ### The generalized inverse of `μ` -/

/-- The generalized inverse `u*(s) = sup {t ∈ (0, 1) | s < μ t}` of `μ`. -/
private noncomputable def invProfile (μ : ℝ → ℝ) (s : ℝ) : ℝ := sSup {t ∈ Ioo (0 : ℝ) 1 | s < μ t}

/-- The set in the definition of `invProfile` is bounded above. -/
private lemma bddAbove_invSet (μ : ℝ → ℝ) (s : ℝ) : BddAbove {t ∈ Ioo (0 : ℝ) 1 | s < μ t} :=
  ⟨1, fun _ ht ↦ ht.1.2.le⟩

private lemma invProfile_nonneg (μ : ℝ → ℝ) (s : ℝ) : 0 ≤ invProfile μ s :=
  Real.sSup_nonneg fun _ ht ↦ ht.1.1.le

private lemma invProfile_le {μ : ℝ → ℝ} {s v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, s < μ t → t ≤ v) : invProfile μ s ≤ v :=
  Real.sSup_le (fun t ht ↦ h t ht.1 ht.2) hv

private lemma le_invProfile {μ : ℝ → ℝ} {s t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : s < μ t) :
    t ≤ invProfile μ s :=
  le_csSup (bddAbove_invSet μ s) ⟨ht, h⟩

/-- Below the generalized inverse `u*(s)` the profile is larger than `s`. -/
private lemma lt_of_lt_invProfile {μ : ℝ → ℝ} (hμ : Antitone μ) {s t : ℝ} (ht : 0 < t)
    (h : t < invProfile μ s) : s < μ t := by
  have hne : {t ∈ Ioo (0 : ℝ) 1 | s < μ t}.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    rw [invProfile, hc, Real.sSup_empty] at h
    exact lt_asymm ht h
  obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup hne h
  exact hr.2.trans_le (hμ htr.le)

/-- The generalized inverse does not increase. -/
private lemma antitone_invProfile (μ : ℝ → ℝ) : Antitone (invProfile μ) := fun _ _ hab ↦
  invProfile_le (invProfile_nonneg _ _) fun _ ht h ↦ le_invProfile ht (hab.trans_lt h)

/-- Fubini: the integral of `min (μ t) σ` is the integral of the inverse on `(0, σ)`. -/
private lemma integral_min_eq {μ : ℝ → ℝ} (hμ : Antitone μ) (h0 : ∀ t, 0 ≤ μ t) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, min (μ t) σ = ∫ s in (0 : ℝ)..σ, invProfile μ s := by
  set E : Set (ℝ × ℝ) := {p | p.2 < μ p.1}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_snd (hμ.measurable.comp measurable_fst)
  set F : ℝ → ℝ → ℝ := fun t s ↦ E.indicator (fun _ ↦ (1 : ℝ)) (t, s)
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) σ))) :=
    (integrable_const (1 : ℝ)).indicator hE
  have h1 : ∀ t, ∫ s in Ioo (0 : ℝ) σ, F t s = min (μ t) σ := by
    intro t
    have e : (fun s ↦ F t s) = (Iio (μ t)).indicator (fun _ ↦ (1 : ℝ)) := by
      funext s
      simp [F, E, indicator_apply]
    rw [e, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, setIntegral_const,
      Real.volume_real_Ioo_of_le (le_min hσ.1 (h0 t)), smul_eq_mul, mul_one, sub_zero, min_comm]
  have h2 : ∀ s ∈ Ioo (0 : ℝ) σ, ∫ t in Ioo (0 : ℝ) 1, F t s = invProfile μ s := by
    intro s _
    have hv0 := invProfile_nonneg μ s
    have hv1 : invProfile μ s ≤ 1 := invProfile_le zero_le_one fun t ht _ ↦ ht.2.le
    have e : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        F t s = (Iio (invProfile μ s)).indicator (fun _ ↦ (1 : ℝ)) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (Measure.ae_ne volume (invProfile μ s))] with t ht hne
      rcases hne.lt_or_gt with hlt | hlt
      · have := lt_of_lt_invProfile hμ ht.1 hlt
        simp [F, E, hlt, this]
      · have : ¬ s < μ t := fun hc ↦ hlt.not_ge (le_invProfile ht hc)
        simp [F, E, hlt.le.not_gt, this]
    rw [integral_congr_ae e, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio,
      min_eq_right hv1, setIntegral_const, Real.volume_real_Ioo_of_le hv0, smul_eq_mul, mul_one,
      sub_zero]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hσ.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← setIntegral_congr_fun measurableSet_Ioo h2]
  simp only [← h1]
  exact integral_integral_swap hF

/-! ### Lemma 2.4 -/

/-- The mean of `g` with the weight `w` on `(a, b)` against the one on `(b, c)`, for monotone `g`:
here `f = w g`, and the hypotheses say that `g` is below `d` on the left and above it on the
right. -/
private lemma weighted_mean_le {f w : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c)
    (hw : Continuous w) (hf : ∀ x y, IntervalIntegrable f volume x y)
    (hw0 : ∀ t ∈ Ioo a c, 0 ≤ w t) (hl : ∀ t ∈ Ioo a b, f t ≤ d * w t)
    (hr : ∀ t ∈ Ioo b c, d * w t ≤ f t) :
    (∫ t in a..b, f t) * (∫ t in b..c, w t) ≤ (∫ t in b..c, f t) * ∫ t in a..b, w t := by
  have hwi : ∀ x y, IntervalIntegrable (fun t ↦ d * w t) volume x y := fun x y ↦
    (hw.intervalIntegrable x y).const_mul d
  have h1 : ∫ t in a..b, f t ≤ d * ∫ t in a..b, w t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hab (hf _ _) (hwi _ _) hl
  have h2 : d * ∫ t in b..c, w t ≤ ∫ t in b..c, f t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hbc (hwi _ _) (hf _ _) hr
  have hA : 0 ≤ ∫ t in a..b, w t := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ (0 : ℝ)) hab
      intervalIntegrable_const (hw.intervalIntegrable a b)
      fun t ht ↦ hw0 t ⟨ht.1, ht.2.trans_le hbc⟩
    simpa using this
  have hB : 0 ≤ ∫ t in b..c, w t := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ (0 : ℝ)) hbc
      intervalIntegrable_const (hw.intervalIntegrable b c)
      fun t ht ↦ hw0 t ⟨hab.trans_lt ht.1, ht.2⟩
    simpa using this
  nlinarith [mul_le_mul_of_nonneg_right h1 hB, mul_le_mul_of_nonneg_right h2 hA]

/-- `u*(s) / (1 - s)^N` does not decrease on `(0, 1)`. -/
private lemma IsProfile.monotoneOn_invProfile_div (h : IsProfile N μ T) :
    MonotoneOn (fun s ↦ invProfile μ s / (1 - s) ^ N) (Ioo 0 1) := by
  intro s hs s' hs' hss
  have h1s : 0 < 1 - s := sub_pos.2 hs.2
  have h1s' : 0 < 1 - s' := sub_pos.2 hs'.2
  rw [div_le_div_iff₀ (pow_pos h1s _) (pow_pos h1s' _)]
  set a := invProfile μ s with ha
  set a' := invProfile μ s'
  have haa : a' ≤ a := antitone_invProfile μ hss
  rcases haa.eq_or_lt with heq | hlt
  · rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1s'.le (by linarith) N)
      (invProfile_nonneg _ _)
  have ha'0 : 0 ≤ a' := invProfile_nonneg _ _
  have haT : a ≤ T := invProfile_le h.mem_Ioc.1.le fun t _ ht ↦ by
    by_contra hc
    rw [h.eq_zero t (not_le.1 hc).le] at ht
    exact lt_asymm hs.1 ht
  have ha1 : a ≤ 1 := haT.trans h.mem_Ioc.2
  set α : ℝ := 1 / (N : ℝ) with hα
  have hα0 : 0 < α := one_div_natCast_pos h.ne_zero
  have key : ∀ p ∈ Ioo a' ((a' + a) / 2) ×ˢ Ioo ((a' + a) / 2) a,
      (1 - s') * p.2 ^ α ≤ (1 - s) * p.1 ^ α := by
    rintro ⟨t', t⟩ ⟨ht', ht⟩
    dsimp only at ht' ht ⊢
    have ht'0 : 0 < t' := ha'0.trans_lt ht'.1
    have htt : t' < t := ht'.2.trans ht.1
    have ht0 : 0 < t := ht'0.trans htt
    have htT : t < T := ht.2.trans_le haT
    have hμt : s < μ t := lt_of_lt_invProfile h.antitone ht0 (ha ▸ ht.2)
    have hμt' : μ t' ≤ s' := not_lt.1 fun hc ↦
      ht'.1.not_ge (le_invProfile ⟨ht'0, htt.trans (ht.2.trans_le ha1)⟩ hc)
    have hmono := h.monotoneOn ⟨ht'0, htt.trans htT⟩ ⟨ht0, htT⟩ htt.le
    have hmono' : (1 - μ t') / t' ^ α ≤ (1 - μ t) / t ^ α := hmono
    have h3 : (1 - s') / t' ^ α ≤ (1 - s) / t ^ α :=
      ((div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg ht'0.le _)).trans hmono').trans
        (div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg ht0.le _))
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos ht'0 _) (Real.rpow_pos_of_pos ht0 _)).1 h3
  have hmem : ((a', a) : ℝ × ℝ) ∈ closure (Ioo a' ((a' + a) / 2) ×ˢ Ioo ((a' + a) / 2) a) := by
    rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]
    exact ⟨left_mem_Icc.2 (by linarith), right_mem_Icc.2 (by linarith)⟩
  have hlim : (1 - s') * a ^ α ≤ (1 - s) * a' ^ α :=
    le_on_closure key
      (continuous_const.mul ((Real.continuous_rpow_const hα0.le).comp continuous_snd)).continuousOn
      (continuous_const.mul ((Real.continuous_rpow_const hα0.le).comp continuous_fst)).continuousOn
      hmem
  have hpow := pow_le_pow_left₀ (mul_nonneg h1s'.le (Real.rpow_nonneg (ha'0.trans haa) _)) hlim N
  have e : ∀ x : ℝ, 0 ≤ x → (x ^ α) ^ N = x := fun x hx ↦ by
    rw [hα, one_div, Real.rpow_inv_natCast_pow hx h.ne_zero]
  rw [mul_pow, mul_pow, e a (ha'0.trans haa), e a' ha'0] at hpow
  linarith

private lemma integral_one_sub_pow (N : ℕ) (a b : ℝ) :
    ∫ s in a..b, (1 - s) ^ N = ((1 - a) ^ (N + 1) - (1 - b) ^ (N + 1)) / (N + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ N), integral_pow]

/-- The value of `D(s*)`, where `D(σ) = ∫_0^σ ((1 - s)^N - u*(s)) ds` and `s* = μ₀(t*)`. -/
private lemma IsProfile.integral_pow_sub_invProfile (h : IsProfile N μ T) :
    ∫ s in (0 : ℝ)..(modelSuperlevel N (crossing N μ)), ((1 - s) ^ N - invProfile μ s) =
      rightMass N μ := by
  have hα := one_div_natCast_pos h.ne_zero
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.ne_zero
  have ht := h.crossing_mem
  set ts := crossing N μ with hts
  have ht1 : ts ≤ 1 := ht.2.trans h.mem_Ioc.2
  set σ := modelSuperlevel N ts with hσ
  have hpow : ts ^ (1 / (N : ℝ)) ≤ 1 := Real.rpow_le_one ht.1.le ht1 hα.le
  have hσ01 : σ ∈ Icc (0 : ℝ) 1 := by
    rw [hσ, modelSuperlevel_eq]
    exact ⟨sub_nonneg.2 hpow, sub_le_self _ (Real.rpow_nonneg ht.1.le _)⟩
  have hw : ∫ s in (0 : ℝ)..σ, (1 - s) ^ N = (1 - ts ^ (1 / (N : ℝ) + 1)) / (N + 1) := by
    rw [integral_one_sub_pow, sub_zero, one_pow, hσ, modelSuperlevel_eq, sub_sub_cancel,
      pow_succ, one_div, Real.rpow_inv_natCast_pow ht.1.le h.ne_zero, Real.rpow_add_one ht.1.ne',
      mul_comm]
  have hmin : ∀ x y, IntervalIntegrable (fun t ↦ min (μ t) σ) volume x y := fun x y ↦
    (h.antitone.min antitone_const).intervalIntegrable
  have hI1 : ∫ t in (0 : ℝ)..ts, min (μ t) σ = ts * σ := by
    have : ∫ t in (0 : ℝ)..ts, min (μ t) σ = ∫ _ in (0 : ℝ)..ts, σ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume ts] with t hne htm
      rw [uIoc_of_le ht.1.le] at htm
      refine min_eq_right ((modelSuperlevel_anti N htm.1.le htm.2).trans ?_)
      exact h.le_of_lt_crossing ⟨htm.1, lt_of_le_of_ne htm.2 hne⟩
    rw [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hI2 : ∫ t in ts..1, min (μ t) σ = ∫ t in ts..1, μ t := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t htm ↦ ?_)
    rw [uIoc_of_le ht1] at htm
    exact min_eq_left ((h.le_of_crossing_lt htm).trans (modelSuperlevel_anti N ht.1.le htm.1.le))
  have hm : ∫ t in ts..1, modelSuperlevel N t =
      (1 - ts) - (1 - ts ^ (1 / (N : ℝ) + 1)) / (1 / (N : ℝ) + 1) := by
    unfold modelSuperlevel
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((Real.continuous_rpow_const hα.le).intervalIntegrable _ _),
      integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    simp
  have hR : rightMass N μ = (∫ t in ts..1, modelSuperlevel N t) - ∫ t in ts..1, μ t := by
    rw [rightMass, ← hts]
    exact intervalIntegral.integral_sub
      ((continuous_modelSuperlevel N).intervalIntegrable _ _) (h.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ N).intervalIntegrable _ _)
      (antitone_invProfile μ).intervalIntegrable,
    ← integral_min_eq h.antitone h.nonneg hσ01,
    ← intervalIntegral.integral_add_adjacent_intervals (hmin 0 ts) (hmin ts 1), hI1, hI2, hw,
    hR, hm, hσ, modelSuperlevel_eq, Real.rpow_add_one ht.1.ne']
  field_simp
  ring

/-- The weight `(1 - s)^N` minus the generalized inverse `u*(s)` of `μ`. -/
private noncomputable def invGap (N : ℕ) (μ : ℝ → ℝ) (s : ℝ) : ℝ := (1 - s) ^ N - invProfile μ s

private lemma intervalIntegrable_invGap (N : ℕ) (μ : ℝ → ℝ) (a b : ℝ) :
    IntervalIntegrable (invGap N μ) volume a b :=
  ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ N).intervalIntegrable a b).sub
    (antitone_invProfile μ).intervalIntegrable

private lemma integral_invGap (N : ℕ) (μ : ℝ → ℝ) (a b : ℝ) :
    ∫ s in a..b, invGap N μ s =
      (∫ s in a..b, (1 - s) ^ N) - ∫ s in a..b, invProfile μ s :=
  intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ N).intervalIntegrable a b)
    (antitone_invProfile μ).intervalIntegrable

/-- Since `invGap / (1 - s)^N` does not increase, its mean with the weight `(1 - s)^N` on `(b, c)`
is at most the one on `(a, b)`. -/
private lemma IsProfile.integral_invGap_mul_le (h : IsProfile N μ T) {a b c : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ∈ Ioo (0 : ℝ) 1) (hbc : b ≤ c) (hc : c ≤ 1) :
    (∫ s in b..c, invGap N μ s) * (∫ s in a..b, (1 - s) ^ N) ≤
      (∫ s in a..b, invGap N μ s) * ∫ s in b..c, (1 - s) ^ N := by
  set g : ℝ → ℝ := fun s ↦ 1 - invProfile μ s / (1 - s) ^ N
  have hg : AntitoneOn g (Ioo 0 1) := fun x hx y hy hxy ↦
    sub_le_sub_left (h.monotoneOn_invProfile_div hx hy hxy) 1
  have hfg : ∀ s : ℝ, s < 1 → invGap N μ s = g s * (1 - s) ^ N := fun s hs ↦ by
    simp only [invGap, g]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_pos (sub_pos.2 hs) _).ne']
  have hmean := weighted_mean_le (f := fun s ↦ -invGap N μ s)
    (w := fun s ↦ (1 - s) ^ N)
    (d := -g b) hab hbc (by fun_prop) (fun x y ↦ (intervalIntegrable_invGap N μ x y).neg)
    (fun s hs ↦ pow_nonneg (sub_nonneg.2 (hs.2.le.trans hc)) _)
    (fun s hs ↦ by
      have hs' : s < 1 := hs.2.trans hb.2
      rw [hfg s hs', neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hg ⟨ha.trans_lt hs.1, hs'⟩ hb hs.2.le)
        (pow_nonneg (sub_nonneg.2 hs'.le) _)))
    (fun s hs ↦ by
      have hs' : s < 1 := hs.2.trans_le hc
      rw [hfg s hs', neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hg hb ⟨hb.1.trans hs.1, hs'⟩ hs.1.le)
        (pow_nonneg (sub_nonneg.2 hs'.le) _)))
  rwa [intervalIntegral.integral_neg, intervalIntegral.integral_neg, neg_mul, neg_mul,
    neg_le_neg_iff] at hmean

/-- `u*(s) ≤ (1 - s)^N` for `s < s* = μ₀(t*)`. -/
private lemma IsProfile.invProfile_le_pow (h : IsProfile N μ T) {s : ℝ} (hs1 : s < 1)
    (hs : s < modelSuperlevel N (crossing N μ)) : invProfile μ s ≤ (1 - s) ^ N := by
  have hv0 : 0 < (1 - s) ^ N := pow_pos (sub_pos.2 hs1) _
  have hs0 : 0 ≤ 1 - s := by linarith
  have hv : modelSuperlevel N ((1 - s) ^ N) = s := by
    rw [modelSuperlevel_eq, one_div, Real.pow_rpow_inv_natCast hs0 h.ne_zero, sub_sub_cancel]
  have htv : crossing N μ < (1 - s) ^ N := by
    by_contra hc
    have := modelSuperlevel_anti N hv0.le (not_lt.1 hc)
    rw [hv] at this
    linarith
  refine invProfile_le hv0.le fun t ht hst ↦ not_lt.1 fun hc ↦ ?_
  have h1 := h.le_of_crossing_lt ⟨htv.trans hc, ht.2.le⟩
  have h2 := modelSuperlevel_anti N hv0.le hc.le
  rw [hv] at h2
  linarith

/-- Lemma 2.4, the case `σ ≤ s* = μ₀(t*)`. -/
private lemma IsProfile.rightMass_mul_le_of_le (h : IsProfile N μ T) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hcase : σ ≤ modelSuperlevel N (crossing N μ)) :
    rightMass N μ * ((1 - σ) ^ (N + 1) * (1 - (1 - σ) ^ (N + 1))) ≤
      ∫ s in (0 : ℝ)..σ, invGap N μ s := by
  have ht := h.crossing_mem
  set s₀ := modelSuperlevel N (crossing N μ)
  have hs1 : s₀ < 1 := sub_lt_self _ (Real.rpow_pos_of_pos ht.1 _)
  have hR : ∫ s in (0 : ℝ)..s₀, invGap N μ s = rightMass N μ := h.integral_pow_sub_invProfile
  have hR0 := h.rightMass_nonneg
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  set q := (1 - σ) ^ (N + 1) with hq
  have hq1 : q ≤ 1 := pow_le_one₀ (by linarith [hσ.2]) (by linarith [hσ.1])
  have hD : 0 ≤ ∫ s in (0 : ℝ)..σ, invGap N μ s := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ (0 : ℝ))
      hσ.1.le intervalIntegrable_const (intervalIntegrable_invGap N μ 0 σ) fun s hs ↦
        sub_nonneg.2 (h.invProfile_le_pow (hs.2.trans hσ.2) (hs.2.trans_le hcase))
    simpa using this
  have h1 : rightMass N μ * (∫ s in (0 : ℝ)..σ, (1 - s) ^ N) ≤
      (∫ s in (0 : ℝ)..σ, invGap N μ s) * ∫ s in (0 : ℝ)..s₀, (1 - s) ^ N := by
    have hw : Continuous fun s : ℝ ↦ (1 - s) ^ N := by fun_prop
    rw [← hR, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_invGap N μ 0 σ) (intervalIntegrable_invGap N μ σ s₀),
      ← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable (μ := volume) 0 σ)
        (hw.intervalIntegrable σ s₀)]
    linear_combination h.integral_invGap_mul_le le_rfl hσ.1.le hσ hcase hs1.le
  rw [integral_one_sub_pow, integral_one_sub_pow, sub_zero, one_pow, ← hq, div_eq_mul_inv,
    div_eq_mul_inv] at h1
  have h2 : rightMass N μ * (1 - q) ≤
      (∫ s in (0 : ℝ)..σ, invGap N μ s) * (1 - (1 - s₀) ^ (N + 1)) := by
    refine le_of_mul_le_mul_right ?_ (inv_pos.2 hN1)
    rw [mul_assoc, mul_assoc]
    exact h1
  have h3 : (∫ s in (0 : ℝ)..σ, invGap N μ s) * (1 - (1 - s₀) ^ (N + 1)) ≤
      ∫ s in (0 : ℝ)..σ, invGap N μ s :=
    mul_le_of_le_one_right hD (sub_le_self _ (pow_nonneg (by linarith) _))
  have h4 : q * (rightMass N μ * (1 - q)) ≤ rightMass N μ * (1 - q) :=
    mul_le_of_le_one_left (mul_nonneg hR0 (by linarith)) hq1
  linear_combination h4 + h2 + h3

/-- Lemma 2.4, the case `s* = μ₀(t*) < σ`. -/
private lemma IsProfile.rightMass_mul_le_of_lt (h : IsProfile N μ T) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hcase : modelSuperlevel N (crossing N μ) < σ) :
    rightMass N μ * ((1 - σ) ^ (N + 1) * (1 - (1 - σ) ^ (N + 1))) ≤
      ∫ s in (0 : ℝ)..σ, invGap N μ s := by
  have ht := h.crossing_mem
  have ht1 : crossing N μ ≤ 1 := ht.2.trans h.mem_Ioc.2
  set s₀ := modelSuperlevel N (crossing N μ)
  have hs0 : 0 ≤ s₀ :=
    sub_nonneg.2 (Real.rpow_le_one ht.1.le ht1 (one_div_natCast_pos h.ne_zero).le)
  have hs1 : s₀ < 1 := sub_lt_self _ (Real.rpow_pos_of_pos ht.1 _)
  have hR : ∫ s in (0 : ℝ)..s₀, invGap N μ s = rightMass N μ := h.integral_pow_sub_invProfile
  have hR0 := h.rightMass_nonneg
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  set q := (1 - σ) ^ (N + 1) with hq
  have hq0 : 0 < q := pow_pos (sub_pos.2 hσ.2) _
  have htot : ∫ s in (0 : ℝ)..1, invGap N μ s = 0 := by
    rw [integral_invGap, integral_one_sub_pow,
      ← integral_min_eq h.antitone h.nonneg (right_mem_Icc.2 zero_le_one)]
    simp only [min_eq_left (h.le_one _), h.integral_eq]
    simp
  have h1 : rightMass N μ * (∫ s in σ..1, (1 - s) ^ N) ≤
      (∫ s in (0 : ℝ)..σ, invGap N μ s) * ∫ s in s₀..1, (1 - s) ^ N := by
    have hw : Continuous fun s : ℝ ↦ (1 - s) ^ N := by fun_prop
    have hmean := h.integral_invGap_mul_le hs0 hcase.le hσ hσ.2.le le_rfl
    have e1 : ∫ s in s₀..σ, invGap N μ s =
        (∫ s in (0 : ℝ)..σ, invGap N μ s) - rightMass N μ := by
      rw [← hR]
      linear_combination intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_invGap N μ 0 s₀) (intervalIntegrable_invGap N μ s₀ σ)
    have e2 : ∫ s in σ..1, invGap N μ s = -∫ s in (0 : ℝ)..σ, invGap N μ s := by
      linear_combination htot + intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_invGap N μ 0 σ) (intervalIntegrable_invGap N μ σ 1)
    rw [e1, e2] at hmean
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable (μ := volume) s₀ σ) (hw.intervalIntegrable σ 1)]
    linear_combination hmean
  rw [integral_one_sub_pow, integral_one_sub_pow, sub_self, zero_pow (Nat.succ_ne_zero N),
    sub_zero, sub_zero, ← hq, div_eq_mul_inv, div_eq_mul_inv] at h1
  have h2 : rightMass N μ * q ≤ (∫ s in (0 : ℝ)..σ, invGap N μ s) * (1 - s₀) ^ (N + 1) := by
    refine le_of_mul_le_mul_right ?_ (inv_pos.2 hN1)
    rw [mul_assoc, mul_assoc]
    exact h1
  have hD : 0 ≤ ∫ s in (0 : ℝ)..σ, invGap N μ s :=
    nonneg_of_mul_nonneg_left ((mul_nonneg hR0 hq0.le).trans h2) (pow_pos (sub_pos.2 hs1) _)
  have h3 : (∫ s in (0 : ℝ)..σ, invGap N μ s) * (1 - s₀) ^ (N + 1) ≤
      ∫ s in (0 : ℝ)..σ, invGap N μ s :=
    mul_le_of_le_one_right hD (pow_le_one₀ (by linarith) (by linarith))
  have h4 : rightMass N μ * q * (1 - q) ≤ rightMass N μ * q :=
    mul_le_of_le_one_right (mul_nonneg hR0 hq0.le) (by linarith)
  linear_combination h4 + h2 + h3

/-- `D(σ) ≥ D(s*) (1 - σ)^(N + 1) (1 - (1 - σ)^(N + 1))`, where
`D(σ) = ∫_0^σ ((1 - s)^N - u*(s)) ds`. -/
private lemma IsProfile.rightMass_mul_le (h : IsProfile N μ T) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    rightMass N μ * ((1 - σ) ^ (N + 1) * (1 - (1 - σ) ^ (N + 1))) ≤
      ∫ s in (0 : ℝ)..σ, invGap N μ s := by
  rcases le_or_gt σ (modelSuperlevel N (crossing N μ)) with hcase | hcase
  · exact h.rightMass_mul_le_of_le hσ hcase
  · exact h.rightMass_mul_le_of_lt hσ hcase

/-- **Lemma 2.4**, for a measure `σ ∈ (0, 1)`. Here `∫_0^1 min (μ t) σ dt = ∫_0^σ μ⁻¹(s) ds`, which
is `∫_{u > t₀} u dm` if `σ = μ(t₀)`. -/
theorem IsProfile.rightMass_le (h : IsProfile N μ T) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    rightMass N μ ≤ ((1 - σ) ^ (N + 1))⁻¹ *
      (1 / (N + 1) - (∫ t in (0 : ℝ)..1, min (μ t) σ) / (1 - (1 - σ) ^ (N + 1))) := by
  have hq0 : 0 < (1 - σ) ^ (N + 1) := pow_pos (sub_pos.2 hσ.2) _
  have hq1 : 0 < 1 - (1 - σ) ^ (N + 1) :=
    sub_pos.2 (pow_lt_one₀ (by linarith [hσ.2]) (by linarith [hσ.1]) (Nat.succ_ne_zero N))
  have key := h.rightMass_mul_le hσ
  rw [integral_invGap, integral_one_sub_pow, sub_zero, one_pow,
    ← integral_min_eq h.antitone h.nonneg ⟨hσ.1.le, hσ.2.le⟩] at key
  rw [le_inv_mul_iff₀ hq0]
  have e : 1 / (N + 1 : ℝ) - (∫ t in (0 : ℝ)..1, min (μ t) σ) / (1 - (1 - σ) ^ (N + 1)) =
      ((1 - (1 - σ) ^ (N + 1)) / (N + 1) - ∫ t in (0 : ℝ)..1, min (μ t) σ) /
        (1 - (1 - σ) ^ (N + 1)) := by
    rw [sub_div, div_right_comm, div_self hq1.ne']
  rw [e, le_div_iff₀ hq1]
  linear_combination key

/-! ### The key estimate of Theorem 1.2 -/

/-- The case `t₀ ≤ t*`: `∫_{t₀}^1 (μ₀ - μ) ≥ t₀² ∫_{t*}^1 (μ₀ - μ)`. -/
private lemma IsProfile.sq_mul_rightMass_le (h : IsProfile N μ T) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hcase : t₀ ≤ crossing N μ) :
    t₀ ^ 2 * rightMass N μ ≤ ∫ t in t₀..1, (modelSuperlevel N t - μ t) := by
  set α : ℝ := 1 / (N : ℝ)
  have hα0 : 0 < α := one_div_natCast_pos h.ne_zero
  have hα1 : α ≤ 1 := one_div_natCast_le_one N
  set F : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, (μ τ - modelSuperlevel N τ)
  have hFc : Continuous F := intervalIntegral.continuous_primitive h.intervalIntegrable_sub 0
  have htot : F 1 = 0 := h.integral_sub_modelSuperlevel
  have hFt : ∫ t in t₀..1, (modelSuperlevel N t - μ t) = F t₀ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable_sub 0 t₀) (h.intervalIntegrable_sub t₀ 1)
    change F t₀ + _ = F 1 at h1
    have h2 : ∫ t in t₀..1, (modelSuperlevel N t - μ t) =
        -∫ t in t₀..1, (μ t - modelSuperlevel N t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ (neg_sub _ _).symm
    linarith
  have hts := h.crossing_mem
  set ts := crossing N μ
  have hFts : F ts = rightMass N μ := h.rightMass_eq.symm
  have hR0 := h.rightMass_nonneg
  have key : F ts * t₀ ^ (1 + α) ≤ F t₀ * ts ^ (1 + α) := by
    rcases hcase.eq_or_lt with heq | hlt
    · rw [heq]
    have hc : Continuous fun t : ℝ ↦ t ^ (1 + α) := Real.continuous_rpow_const (by positivity)
    have hmem : ts ∈ closure (Ioo t₀ ts) := by
      rw [closure_Ioo hlt.ne]
      exact right_mem_Icc.2 hlt.le
    refine le_on_closure (s := Ioo t₀ ts) (f := fun t ↦ F t * t₀ ^ (1 + α))
      (g := fun t ↦ F t₀ * t ^ (1 + α)) (fun t ht ↦ ?_)
      (hFc.mul continuous_const).continuousOn (continuous_const.mul hc).continuousOn hmem
    have htT : t < T := ht.2.trans_le hts.2
    have ht0 : 0 < t := ht₀.1.trans ht.1
    have := h.antitoneOn_integral_div ⟨ht₀.1, ht.1.trans htT⟩ ⟨ht0, htT⟩ ht.1.le
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos ht₀.1 _)).1 this
  have h1 : ts ^ (1 + α) ≤ 1 :=
    Real.rpow_le_one hts.1.le (hts.2.trans h.mem_Ioc.2) (by positivity)
  have h2 : t₀ ^ 2 ≤ t₀ ^ (1 + α) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht₀.1 ht₀.2.le (by push_cast; linarith)
  have hkey' : rightMass N μ * t₀ ^ (1 + α) ≤ F t₀ * ts ^ (1 + α) := hFts ▸ key
  have hF0 : 0 ≤ F t₀ := nonneg_of_mul_nonneg_left
    ((mul_nonneg hR0 (Real.rpow_nonneg ht₀.1.le _)).trans hkey')
    (Real.rpow_pos_of_pos hts.1 _)
  rw [hFt, mul_comm]
  exact (mul_le_mul_of_nonneg_left h2 hR0).trans (hkey'.trans (mul_le_of_le_one_right hF0 h1))

/-- The case `t* < t₀` and `T ≤ (1 + t₀) / 2`. -/
private lemma IsProfile.le_integral_of_le (h : IsProfile N μ T) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hcase : crossing N μ < t₀) (hTm : T ≤ (1 + t₀) / 2) :
    (1 - t₀) ^ 2 / 8 / N ≤ ∫ t in t₀..1, (modelSuperlevel N t - μ t) := by
  set m := (1 + t₀) / 2 with hm
  have htm : t₀ ≤ m := by linarith [ht₀.2]
  have hm1 : m ≤ 1 := by linarith [ht₀.2]
  have hi : ∀ a b, IntervalIntegrable (fun t ↦ modelSuperlevel N t - μ t) volume a b :=
    fun a b ↦ ((continuous_modelSuperlevel N).intervalIntegrable a b).sub
      (h.intervalIntegrable a b)
  have h1 := h.integral_modelSuperlevel_sub_nonneg hcase.le htm hm1
  have h2 := h.sq_div_le_integral_sub hTm hm1
  have h3 : (1 - m) ^ 2 / 2 / (N : ℝ) = (1 - t₀) ^ 2 / 8 / N := by
    rw [hm]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi t₀ m) (hi m 1)]
  linarith

/-- The mean of a nondecreasing function on `(a, x)` is at most its mean on `(b, x)`,
for `a ≤ b ≤ x ≤ a + 1`, if it is not negative at `b`. -/
private lemma mean_le_of_monotoneOn {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b) (hbx : b < x)
    (h1 : x - a ≤ 1) (hg : MonotoneOn g (Ioo a x ∪ {b})) (hgb : 0 ≤ g b)
    (hi1 : IntervalIntegrable g volume a b) (hi2 : IntervalIntegrable g volume b x) :
    (x - b) * ((∫ t in a..b, g t) + ∫ t in b..x, g t) ≤ ∫ t in b..x, g t := by
  have hbm : b ∈ Ioo a x ∪ {b} := Or.inr rfl
  set A := ∫ t in a..b, g t
  set B := ∫ t in b..x, g t
  have hA : A ≤ (b - a) * g b := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (g := fun _ ↦ g b)
      hab hi1 intervalIntegrable_const fun t ht ↦
        hg (Or.inl ⟨ht.1, ht.2.trans hbx⟩) hbm ht.2.le
    simpa using this
  have hB : (x - b) * g b ≤ B := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ g b)
      hbx.le intervalIntegrable_const hi2 fun t ht ↦
        hg hbm (Or.inl ⟨hab.trans_lt ht.1, ht.2⟩) ht.1.le
    simpa using this
  have hB0 : 0 ≤ B := (mul_nonneg (sub_nonneg.2 hbx.le) hgb).trans hB
  have h2 : (x - b) * A ≤ (b - a) * B := by
    refine (mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hbx.le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hB (sub_nonneg.2 hab)
  have h3 : B * (x - a) ≤ B := mul_le_of_le_one_right hB0 h1
  linear_combination h2 + h3

/-- `(1 - μ t) / t^(1/N) - 1`, that is, `(μ₀ t - μ t) / t^(1/N)`. -/
private noncomputable def ratioExcess (N : ℕ) (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - μ t) / t ^ (1 / (N : ℝ)) - 1

/-- `μ₀ - μ = t^(1/N) ratioExcess`. -/
private lemma modelSuperlevel_sub_eq_mul (N : ℕ) (μ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    modelSuperlevel N t - μ t = t ^ (1 / (N : ℝ)) * ratioExcess N μ t := by
  have : t ^ (1 / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  simp only [ratioExcess, modelSuperlevel_eq]
  field_simp
  ring

private lemma IsProfile.intervalIntegrable_ratioExcess (h : IsProfile N μ T) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (ratioExcess N μ) volume a b := by
  refine IntervalIntegrable.sub ?_ intervalIntegrable_const
  refine (intervalIntegrable_const.sub (h.intervalIntegrable a b)).mul_continuousOn
    (f := fun t ↦ 1 - μ t) (g := fun t ↦ (t ^ (1 / (N : ℝ)))⁻¹) ?_
  refine (Real.continuous_rpow_const (one_div_natCast_pos h.ne_zero).le).continuousOn.inv₀
    fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact (Real.rpow_pos_of_pos (ha.trans_le ht.1) _).ne'

/-- After the crossing point `ratioExcess` is not negative. -/
private lemma IsProfile.ratioExcess_nonneg (h : IsProfile N μ T) {t : ℝ}
    (ht : t ∈ Ioo (crossing N μ) T) : 0 ≤ ratioExcess N μ t := by
  have ht0 : 0 < t := h.crossing_mem.1.trans ht.1
  have h1 : 0 ≤ modelSuperlevel N t - μ t :=
    sub_nonneg.2 (h.le_of_crossing_lt ⟨ht.1, ht.2.le.trans h.mem_Ioc.2⟩)
  rw [modelSuperlevel_sub_eq_mul N μ ht0] at h1
  exact nonneg_of_mul_nonneg_right h1 (Real.rpow_pos_of_pos ht0 _)

/-- The mean of `ratioExcess` on `(t₀, T)` is at least its mean on `(t*, T)`. -/
private lemma IsProfile.mul_integral_ratioExcess_le (h : IsProfile N μ T) {t₀ : ℝ}
    (hcase : crossing N μ < t₀) (htT : t₀ < T) :
    (T - t₀) * (∫ t in (crossing N μ)..T, ratioExcess N μ t) ≤
      ∫ t in t₀..T, ratioExcess N μ t := by
  have hts := h.crossing_mem
  have ht00 : 0 < t₀ := hts.1.trans hcase
  have hgm : MonotoneOn (ratioExcess N μ) (Ioo 0 T) := fun x hx y hy hxy ↦
    sub_le_sub_right (h.monotoneOn hx hy hxy) 1
  have hi₁ := h.intervalIntegrable_ratioExcess hts.1 hcase.le
  have hi₂ := h.intervalIntegrable_ratioExcess ht00 htT.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  refine mean_le_of_monotoneOn hcase.le htT (by linarith [hts.1, h.mem_Ioc.2]) (hgm.mono ?_)
    (h.ratioExcess_nonneg ⟨hcase, htT⟩) hi₁ hi₂
  exact union_subset (Ioo_subset_Ioo_left hts.1.le) (singleton_subset_iff.2 ⟨ht00, htT⟩)

/-- The case `t* < t₀` and `(1 + t₀) / 2 < T`. -/
private lemma IsProfile.mul_rightMass_le (h : IsProfile N μ T) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hcase : crossing N μ < t₀) (hTm : (1 + t₀) / 2 < T) :
    t₀ * (1 - t₀) / 2 * rightMass N μ ≤ ∫ t in t₀..1, (modelSuperlevel N t - μ t) := by
  have hts := h.crossing_mem
  set ts := crossing N μ
  have hα0 := one_div_natCast_pos h.ne_zero
  have ht00 := ht₀.1
  have htT : t₀ < T := by linarith [ht₀.2]
  have hT1 := h.mem_Ioc.2
  set f : ℝ → ℝ := fun t ↦ modelSuperlevel N t - μ t
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦
    ((continuous_modelSuperlevel N).intervalIntegrable a b).sub (h.intervalIntegrable a b)
  set g := ratioExcess N μ
  have hgi : ∀ a b, 0 < a → a ≤ b → IntervalIntegrable g volume a b :=
    fun a b ↦ h.intervalIntegrable_ratioExcess
  have hfg : ∀ t, 0 < t → f t = t ^ (1 / (N : ℝ)) * g t :=
    fun t ↦ modelSuperlevel_sub_eq_mul N μ
  have htsT : ts ≤ T := hts.2
  set B := ∫ t in t₀..T, g t
  have hmean : (T - t₀) * (∫ t in ts..T, g t) ≤ B := h.mul_integral_ratioExcess_le hcase htT
  have hfg' : ∫ t in ts..T, f t ≤ ∫ t in ts..T, g t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo htsT (hi _ _) (hgi _ _ hts.1 htsT)
      fun t ht ↦ ?_
    have ht0 : 0 < t := hts.1.trans ht.1
    rw [hfg t ht0]
    exact mul_le_of_le_one_left (h.ratioExcess_nonneg ht)
      (Real.rpow_le_one ht0.le (ht.2.le.trans hT1) hα0.le)
  have hBf : t₀ * B ≤ ∫ t in t₀..T, f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo htT.le
      ((hgi _ _ ht00 htT.le).const_mul _) (hi _ _) fun t ht ↦ ?_
    have ht0 : 0 < t := ht00.trans ht.1
    rw [hfg t ht0]
    refine mul_le_mul_of_nonneg_right (ht.1.le.trans ?_)
      (h.ratioExcess_nonneg ⟨hcase.trans ht.1, ht.2⟩)
    exact Real.self_le_rpow_of_le_one ht0.le (ht.2.le.trans hT1) (one_div_natCast_le_one N)
  have htail : 0 ≤ ∫ t in T..1, f t :=
    h.integral_modelSuperlevel_sub_nonneg htsT hT1 le_rfl
  have hR : rightMass N μ = (∫ t in ts..T, f t) + ∫ t in T..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have hk : t₀ * (1 - t₀) / 2 ≤ 1 := by nlinarith [ht₀.2]
  have hk0 : 0 ≤ t₀ * (1 - t₀) / 2 := by nlinarith [ht₀.2]
  have h1 : t₀ * (1 - t₀) / 2 * (∫ t in ts..T, f t) ≤ ∫ t in t₀..T, f t := by
    have hG : 0 ≤ ∫ t in ts..T, g t := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ (0 : ℝ))
        htsT intervalIntegrable_const (hgi _ _ hts.1 htsT) fun t ht ↦ h.ratioExcess_nonneg ht
      simpa using this
    calc t₀ * (1 - t₀) / 2 * (∫ t in ts..T, f t)
        ≤ t₀ * (1 - t₀) / 2 * ∫ t in ts..T, g t := mul_le_mul_of_nonneg_left hfg' hk0
      _ = t₀ * ((1 - t₀) / 2 * ∫ t in ts..T, g t) := by ring
      _ ≤ t₀ * ((T - t₀) * ∫ t in ts..T, g t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hG) ht00.le
      _ ≤ t₀ * B := mul_le_mul_of_nonneg_left hmean ht00.le
      _ ≤ _ := hBf
  rw [hR, ← intervalIntegral.integral_add_adjacent_intervals (hi t₀ T) (hi T 1), mul_add]
  exact add_le_add h1 (mul_le_of_le_one_left htail hk)

/-- The estimate of the proof of Theorem 1.2: `∫_{t₀}^1 (μ₀ - μ)` is at least `c (1 - T) / N`, if
Lemma 2.5 holds for `μ` with the constant `C`; `c` depends only on `t₀` and `C`. -/
theorem exists_le_integral_sub {t₀ C : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hC : 0 < C) :
    ∃ c > 0, ∀ (N : ℕ) (μ : ℝ → ℝ) (T : ℝ), IsProfile N μ T → C / N * (1 - T) ≤ rightMass N μ →
      c / N * (1 - T) ≤ ∫ t in t₀..1, (modelSuperlevel N t - μ t) := by
  set c := min (C * t₀ ^ 2) (min (C * t₀ * (1 - t₀) / 2) ((1 - t₀) ^ 2 / 8)) with hc
  have h1t : 0 < 1 - t₀ := sub_pos.2 ht₀.2
  have ht00 := ht₀.1
  have hc1 : c ≤ C * t₀ ^ 2 := min_le_left _ _
  have hc2 : c ≤ C * t₀ * (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ (1 - t₀) ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c, hc0, fun N μ T h hR ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.ne_zero)
  have hT := h.mem_Ioc
  have hcε : ∀ d : ℝ, c ≤ d → c / N * (1 - T) ≤ d * ((1 - T) / N) := fun d hd ↦ by
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sub_nonneg.2 hT.2)) hNpos.le
  rcases le_or_gt t₀ (crossing N μ) with hcase | hcase
  · refine (hcε _ hc1).trans ?_
    have := h.sq_mul_rightMass_le ht₀ hcase
    refine le_trans ?_ this
    rw [mul_comm C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rwa [← mul_div_assoc, ← div_mul_eq_mul_div]
  rcases le_or_gt T ((1 + t₀) / 2) with hTm | hTm
  · refine le_trans ?_ (h.le_integral_of_le ht₀ hcase hTm)
    refine (hcε _ hc3).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (by linarith [hT.1])) hNpos.le
  · refine le_trans ?_ (h.mul_rightMass_le ht₀ hcase hTm)
    refine (hcε _ hc2).trans ?_
    have e : C * t₀ * (1 - t₀) / 2 * ((1 - T) / N) = t₀ * (1 - t₀) / 2 * (C / N * (1 - T)) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hR (by positivity)

end ConcStab
