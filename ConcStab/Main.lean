/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Rigidity
public import ConcStab.Entropy

/-!
# The main results for polynomials

The lemmas of Section 2, Lemma 3.1, Theorem 1.1, Proposition 1.1 and Theorem 1.2, as in the paper.
All hold for `N ≥ 1` (the paper assumes `N ≥ 2`, since `D_1 = 0`).
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ} {P : ℂ[X]}

/-! ### One polynomial as a family -/

private lemma famSup_single (N : ℕ) (P : ℂ[X]) : famSup N ![P] = supDensity N P := by
  rw [famSup, supDensity, famDensity_single]

private lemma famSuperlevel_single (N : ℕ) (P : ℂ[X]) :
    famSuperlevel N ![P] = superlevel N P := by
  funext t
  rw [famSuperlevel, superlevel, famDensity_single]

private lemma isProfile_superlevel (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    IsProfile N (superlevel N P) (supDensity N P) := by
  rw [← famSuperlevel_single, ← famSup_single]
  exact (isNormalizedFamily_single hP h1).isProfile hN

/-- The crossing point of `Profile` satisfies (27). -/
private lemma isCrossingPoint_crossing (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1)
    (hT : supDensity N P < 1) : IsCrossingPoint N P (crossing N (superlevel N P)) := by
  have h := isProfile_superlevel hN hP h1
  have hcont := continuous_superlevel hN hP h1
  have hmc : Continuous (modelSuperlevel N) :=
    continuous_const.sub (Real.continuous_rpow_const (by positivity))
  have hmem := h.crossing_mem
  set c := crossing N (superlevel N P)
  have hle : ∀ t ∈ Ioc 0 c, modelSuperlevel N t ≤ superlevel N P t := by
    intro t ht
    have hsub : Ioc 0 c ⊆ closure (Ioo 0 c) := by
      rw [closure_Ioo hmem.1.ne]
      exact Ioc_subset_Icc_self
    exact le_on_closure (s := Ioo 0 c) (fun s hs ↦ h.le_of_lt_crossing hs) hmc.continuousOn
      hcont.continuousOn (hsub ht)
  have hcT : c < supDensity N P := by
    refine lt_of_le_of_ne hmem.2 fun heq ↦ ?_
    have h2 := hle c ⟨hmem.1, le_rfl⟩
    rw [heq, h.eq_zero _ le_rfl, modelSuperlevel] at h2
    have := Real.rpow_lt_one h.mem_Ioc.1.le hT
      (one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)))
    linarith
  refine ⟨⟨hmem.1, hcT⟩, hle, fun t ht ↦ ?_⟩
  have hlt1 : c < 1 := hcT.trans hT
  have hsub : Icc c 1 ⊆ closure (Ioc c 1) := by rw [closure_Ioc hlt1.ne]
  exact le_on_closure (s := Ioc c 1) (fun s hs ↦ h.le_of_crossing_lt hs) hcont.continuousOn
    hmc.continuousOn (hsub ⟨ht.1, ht.2.trans hT.le⟩)

/-- (1): the concentration is largest for the discs and the reproducing kernels. -/
theorem concentration_le (hN : N ≠ 0) (hP : P.natDegree ≤ N) (Ω : Set ℂ) :
    concentration N Ω P ≤ concentration N (centredDisc (chordalMeasure.real Ω)) 1 := by
  have hℓ : chordalMeasure.real Ω ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [concentration_centredDisc_one N hℓ]
  have hrhs : 0 ≤ 1 - (1 - chordalMeasure.real Ω) ^ (N + 1) :=
    sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hℓ.2) (sub_le_self _ hℓ.1))
  rcases eq_or_ne P 0 with h0 | h0
  · rw [concentration, (polyNorm_eq_zero_iff hP).2 h0, zero_pow two_ne_zero, div_zero]
    exact hrhs
  rcases eq_or_ne (chordalMeasure Ω) 0 with hΩ | hΩ
  · rw [concentration, setIntegral_measure_zero _ hΩ, mul_zero, zero_div]
    exact hrhs
  have hΩ0 : 0 < chordalMeasure Ω := pos_iff_ne_zero.2 hΩ
  have hσ0 : 0 < chordalMeasure.real Ω := ENNReal.toReal_pos hΩ (measure_ne_top _ _)
  have hn0 : 0 < polyNorm N P := lt_of_le_of_ne (Real.sqrt_nonneg _)
    (Ne.symm ((polyNorm_eq_zero_iff hP).not.2 h0))
  set n := polyNorm N P with hn
  set Q : ℂ[X] := C ((n⁻¹ : ℝ) : ℂ) * P
  have hQ : Q.natDegree ≤ N := (natDegree_C_mul_le _ _).trans hP
  have hQ1 : polyNorm N Q = 1 := by
    rw [polyNorm_C_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn0.le), ← hn,
      inv_mul_cancel₀ hn0.ne']
  have hd : density N Q = fun z ↦ (n ^ 2)⁻¹ * density N P z := by
    funext z
    simp only [Q, density, eval_mul, eval_C, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hn0.le), mul_pow, inv_pow, mul_div_assoc]
  have h := (isNormalizedFamily_single hQ hQ1).famDeficit_nonneg hΩ0
  have hpos : 0 < 1 - (1 - chordalMeasure.real Ω) ^ (N + 1) :=
    sub_pos.2 (pow_lt_one₀ (sub_nonneg.2 hℓ.2) (sub_lt_self _ hσ0) (Nat.succ_ne_zero N))
  rw [famDeficit, famDensity_single, sub_nonneg, div_le_one hpos, hd, integral_const_mul] at h
  refine le_of_eq_of_le ?_ h
  rw [concentration, ← hn]
  ring

/-- (5). -/
theorem integral_sub_eq (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ τ in (0 : ℝ)..t, (modelSuperlevel N τ - superlevel N P τ) =
      ∫ τ in t..1, (superlevel N P τ - modelSuperlevel N τ) := by
  have h := isProfile_superlevel hN hP h1
  have hm : ∀ a b : ℝ, IntervalIntegrable (modelSuperlevel N) volume a b := fun a b ↦
    (continuous_const.sub (Real.continuous_rpow_const (by positivity))).intervalIntegrable _ _
  have hμ : ∀ a b : ℝ, IntervalIntegrable (superlevel N P) volume a b := fun _ _ ↦
    h.antitone.intervalIntegrable
  have htot : (∫ τ in (0 : ℝ)..1, modelSuperlevel N τ) = ∫ τ in (0 : ℝ)..1, superlevel N P τ := by
    rw [integral_modelSuperlevel hN, h.integral_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hm 0 t) (hm t 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hμ 0 t) (hμ t 1)] at htot
  rw [intervalIntegral.integral_sub (hm _ _) (hμ _ _),
    intervalIntegral.integral_sub (hμ _ _) (hm _ _)]
  linarith

/-- **Lemma 2.1.** The threshold and the constant do not depend on `N`. -/
theorem lemma2_1 {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ T₀ ∈ Ioo t₀ 1, ∃ C₀ > 0, ∀ (N : ℕ) (P : ℂ[X]), N ≠ 0 → P.natDegree ≤ N → polyNorm N P = 1 →
      T₀ ≤ supDensity N P → ∀ t ∈ Icc t₀ (supDensity N P),
        superlevel N P t ≤ (1 + C₀ * (1 - supDensity N P)) *
          (1 - (t / supDensity N P) ^ (1 / (N : ℝ))) := by
  obtain ⟨T₀, hT₀, C₀, hC₀, H⟩ := exists_famSuperlevel_le ht₀
  refine ⟨T₀, hT₀, C₀, hC₀, fun N P hN hP h1 hT t ht ↦ ?_⟩
  have h := H N 1 ![P] hN (isNormalizedFamily_single hP h1)
  rw [famSup_single, famSuperlevel_single] at h
  exact h hT t ht

/-- **Lemma 2.2.** The inequality (26) holds for almost every `t`. -/
theorem lemma2_2 (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    (∀ᵐ t : ℝ, t ∈ Ioo 0 (supDensity N P) → DifferentiableAt ℝ (superlevel N P) t ∧
      deriv (superlevel N P) t ≤ -(1 / (N * t)) * (1 - superlevel N P t)) ∧
    AntitoneOn (fun t ↦ (superlevel N P t - modelSuperlevel N t) / t ^ (1 / (N : ℝ)))
      (Ioo 0 (supDensity N P)) ∧
    AntitoneOn (fun t ↦ (∫ τ in (0 : ℝ)..t, (superlevel N P τ - modelSuperlevel N τ)) /
      t ^ (1 + 1 / (N : ℝ))) (Ioo 0 (supDensity N P)) := by
  have h := isProfile_superlevel hN hP h1
  refine ⟨?_, h.antitoneOn_sub_div, h.antitoneOn_integral_div⟩
  have hmono : Monotone fun t ↦ -superlevel N P t := fun _ _ hst ↦ neg_le_neg (h.antitone hst)
  filter_upwards [hmono.ae_differentiableAt] with t hd' ht
  have hd : DifferentiableAt ℝ (superlevel N P) t := differentiableAt_fun_neg_iff.1 hd'
  refine ⟨hd, ?_⟩
  have ht0 : 0 < t := ht.1
  set α : ℝ := 1 / (N : ℝ) with hα
  have hv : 0 < t ^ α := Real.rpow_pos_of_pos ht0 _
  have hψ : HasDerivAt (fun s ↦ (1 - superlevel N P s) / s ^ α)
      (((-deriv (superlevel N P) t) * t ^ α - (1 - superlevel N P t) * (α * t ^ (α - 1))) /
        (t ^ α) ^ 2) t :=
    (hd.hasDerivAt.const_sub 1).div (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')) hv.ne'
  have hnn := h.monotoneOn.derivWithin_nonneg (x := t)
  rw [← hα, derivWithin_of_isOpen isOpen_Ioo ht, hψ.deriv] at hnn
  have h2 : 0 ≤ (-deriv (superlevel N P) t) * t ^ α -
      (1 - superlevel N P t) * (α * t ^ (α - 1)) := by
    have := mul_nonneg hnn (sq_nonneg (t ^ α))
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')] at this
  have h3 : α * (1 - superlevel N P t) ≤ -deriv (superlevel N P) t * t := by
    rw [Real.rpow_sub_one ht0.ne'] at h2
    have e : -deriv (superlevel N P) t * t ^ α - (1 - superlevel N P t) * (α * (t ^ α / t)) =
        (t ^ α / t) * (-deriv (superlevel N P) t * t - α * (1 - superlevel N P t)) := by
      field_simp
    rw [e] at h2
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 (div_pos hv ht0))
  have e : -(1 / (N * t)) * (1 - superlevel N P t) = -(α * (1 - superlevel N P t) / t) := by
    rw [hα]
    ring
  rw [e, le_neg, div_le_iff₀ ht0]
  exact h3

/-- **Lemma 2.3**, first part: there is exactly one crossing point. -/
theorem lemma2_3 (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1)
    (hT : supDensity N P < 1) : ∃! ts, IsCrossingPoint N P ts := by
  have huniq : ∀ a b, IsCrossingPoint N P a → IsCrossingPoint N P b → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨t, ht, hne⟩ := exists_superlevel_ne hN hP hT ha.mem_Ioo.1 hab
    exact hne (le_antisymm (ha.le_of_ge t ⟨ht.1.le, ht.2.le.trans hb.mem_Ioo.2.le⟩)
      (hb.le_of_le t ⟨ha.mem_Ioo.1.trans ht.1, ht.2.le⟩))
  have hex := isCrossingPoint_crossing hN hP h1 hT
  exact ⟨_, hex, fun y hy ↦
    le_antisymm (not_lt.1 (huniq _ _ hex hy)) (not_lt.1 (huniq _ _ hy hex))⟩

/-- A crossing point is the crossing point of `Profile`. -/
private lemma eq_crossing (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1)
    (hT : supDensity N P < 1) {ts : ℝ} (hts : IsCrossingPoint N P ts) :
    ts = crossing N (superlevel N P) :=
  (lemma2_3 hN hP h1 hT).unique hts (isCrossingPoint_crossing hN hP h1 hT)

/-- **Lemma 2.3**, second part: the crossing points are bounded by a universal constant. -/
theorem lemma2_3_bound : ∃ Ts ∈ Ioo (0 : ℝ) 1, ∀ (N : ℕ) (P : ℂ[X]) (ts : ℝ), N ≠ 0 →
    P.natDegree ≤ N → polyNorm N P = 1 → supDensity N P < 1 → IsCrossingPoint N P ts → ts ≤ Ts := by
  obtain ⟨Ts, hTs, H⟩ := exists_crossing_le
  refine ⟨Ts, hTs, fun N P ts hN hP h1 hT hts ↦ ?_⟩
  have h := H N 1 ![P] hN (isNormalizedFamily_single hP h1) (by rwa [famSup_single])
  rw [famSuperlevel_single, ← eq_crossing hN hP h1 hT hts] at h
  exact h

/-- `u` takes values smaller than `t` on a non-empty open set, so `μ(t) < 1` for `t > 0`. -/
private lemma superlevel_lt_one (hN : N ≠ 0) {t : ℝ} (ht : 0 < t) : superlevel N P t < 1 := by
  have hV : ∃ z, density N P z < t := by
    by_contra hc
    push Not at hc
    have hroot : ∀ z, P.eval z ≠ 0 := fun z h0 ↦ by
      have := hc z
      rw [density, h0, norm_zero, zero_pow two_ne_zero, zero_div] at this
      exact ht.not_ge this
    have hdeg : P.degree ≤ 0 := by
      by_contra h
      obtain ⟨z, hz⟩ := Complex.exists_root (not_le.1 h)
      exact hroot z hz
    have hC := eq_C_of_degree_le_zero hdeg
    set A := ‖P.coeff 0‖ ^ 2 with hA
    set x : ℝ := A / t + 1 with hx
    have hA0 : 0 ≤ A := sq_nonneg _
    have hx1 : 1 ≤ x := le_add_of_nonneg_left (div_nonneg hA0 ht.le)
    have hz := hc (x : ℂ)
    rw [density, hC, eval_C, ← hA, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      le_div_iff₀ (by positivity)] at hz
    have h2 : x ≤ (1 + x ^ 2) ^ N := by
      refine le_trans ?_ (le_self_pow₀ (by nlinarith) hN)
      nlinarith
    have h3 : t * x = A + t := by
      rw [hx]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 ht.le]
  have hopen : IsOpen {z | density N P z < t} :=
    isOpen_lt (continuous_density N P) continuous_const
  have hpos : chordalMeasure {z | density N P z < t} ≠ 0 := fun h0 ↦ by
    have hac : volume ≪ chordalMeasure := by
      refine withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact (hopen.measure_pos volume hV).ne' (hac h0)
  have hsub : {z | t < density N P z} ⊆ {z | density N P z < t}ᶜ := fun _ hz hlt ↦
    lt_asymm (α := ℝ) hz hlt
  have h1 := measureReal_mono (μ := chordalMeasure) hsub
  rw [probReal_compl_eq_one_sub hopen.measurableSet] at h1
  have h2 : 0 < chordalMeasure.real {z | density N P z < t} :=
    ENNReal.toReal_pos hpos (measure_ne_top _ _)
  rw [superlevel]
  linarith

/-- **Lemma 2.4**, for `0 < t₀ < T`. -/
theorem lemma2_4 (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1)
    (hT : supDensity N P < 1) {ts : ℝ} (hts : IsCrossingPoint N P ts) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 (supDensity N P)) :
    ∫ t in ts..1, (modelSuperlevel N t - superlevel N P t) ≤
      ((1 - superlevel N P t₀) ^ (N + 1))⁻¹ *
        (1 / (N + 1) - (∫ z in {z | t₀ < density N P z}, density N P z ∂chordalMeasure) /
          (1 - (1 - superlevel N P t₀) ^ (N + 1))) := by
  have h := isProfile_superlevel hN hP h1
  have hR := isNormalizedFamily_single hP h1
  set σ := superlevel N P t₀ with hσ
  -- `σ > 0`
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne (h.nonneg _) fun h0 ↦ ?_
    obtain ⟨t, ht1, htT⟩ := exists_between ht₀.2
    have hμt : superlevel N P t = 0 :=
      le_antisymm ((h.antitone ht1.le).trans_eq h0.symm) (h.nonneg _)
    have htpos : 0 < t := ht₀.1.trans ht1
    have hm := h.monotoneOn ht₀ ⟨htpos, htT⟩ ht1.le
    dsimp only at hm
    rw [← hσ, ← h0, hμt, sub_zero] at hm
    have hα0 : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
    exact (one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos ht₀.1 _)
      (Real.rpow_lt_rpow ht₀.1.le ht1 hα0)).not_ge hm
  have hσ1 : σ < 1 := superlevel_lt_one hN ht₀.1
  have hint : ∫ z in {z | t₀ < density N P z}, density N P z ∂chordalMeasure =
      ∫ t in (0 : ℝ)..1, min (superlevel N P t) σ := by
    have e := hR.setIntegral_density {z | t₀ < density N P z}
    rw [famDensity_single] at e
    rw [e]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hanti : Antitone (superlevel N P) := h.antitone
    change _ = min (superlevel N P t) (superlevel N P t₀)
    rcases le_total t t₀ with htt | htt
    · rw [min_eq_right (hanti htt), inter_eq_right.2 (fun z hz ↦ lt_of_le_of_lt htt hz)]
      rfl
    · rw [min_eq_left (hanti htt), inter_eq_left.2 (fun z hz ↦ lt_of_le_of_lt htt hz)]
      rfl
  rw [hint, eq_crossing hN hP h1 hT hts]
  exact h.rightMass_le ⟨hσ0, hσ1⟩

/-- **Lemma 2.5.** -/
theorem lemma2_5 : ∃ C ∈ Ioo (0 : ℝ) 1, ∀ (N : ℕ) (P : ℂ[X]) (ts : ℝ), N ≠ 0 →
    P.natDegree ≤ N → polyNorm N P = 1 → supDensity N P < 1 → IsCrossingPoint N P ts →
      C / N * (1 - supDensity N P) ≤
        ∫ t in ts..1, (modelSuperlevel N t - superlevel N P t) := by
  obtain ⟨C, hC, H⟩ := exists_le_rightMass
  refine ⟨C, hC, fun N P ts hN hP h1 hT hts ↦ ?_⟩
  have h := H N 1 ![P] hN (isNormalizedFamily_single hP h1)
  rw [famSup_single, famSuperlevel_single, rightMass, ← eq_crossing hN hP h1 hT hts] at h
  exact h

/-- **Theorem 1.1**, in its two forms. The second one needs `m(Ω) < 1`. -/
theorem theorem1_1 : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 → P.natDegree ≤ N →
    polyNorm N P = 1 → MeasurableSet Ω → 0 < chordalMeasure Ω →
      concentration N Ω P ≤
        (1 - c * (1 - chordalMeasure.real Ω) ^ (N + 1) * kernelDist N P ^ 2) *
          concentration N (centredDisc (chordalMeasure.real Ω)) 1 ∧
      (chordalMeasure Ω < 1 → kernelDist N P ≤
        √(c⁻¹ * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ * deficit N P Ω)) := by
  obtain ⟨C₁, hC₁, H⟩ := exists_one_sub_famSup_le
  refine ⟨(2 * C₁)⁻¹, by positivity, fun N P Ω hN hP h1 _ hΩ0 ↦ ?_⟩
  have hℓ : chordalMeasure.real Ω ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hσ0 : 0 < chordalMeasure.real Ω := ENNReal.toReal_pos hΩ0.ne' (measure_ne_top _ _)
  set c := (2 * C₁)⁻¹ with hc
  set q := (1 - chordalMeasure.real Ω) ^ (N + 1) with hq
  have hC0 : concentration N (centredDisc (chordalMeasure.real Ω)) 1 = 1 - q :=
    concentration_centredDisc_one N hℓ
  have hC0pos : 0 < 1 - q := sub_pos.2
    (pow_lt_one₀ (sub_nonneg.2 hℓ.2) (sub_lt_self _ hσ0) (Nat.succ_ne_zero N))
  have hmain : chordalMeasure Ω < 1 → kernelDist N P ^ 2 ≤ c⁻¹ * q⁻¹ * deficit N P Ω := by
    intro hΩ1
    have h := H N 1 ![P] Ω hN (isNormalizedFamily_single hP h1) hΩ0 hΩ1
    rw [famSup_single, famDeficit_single hP h1, ← hq] at h
    rw [kernelDist_sq hP h1, hc, inv_inv, mul_assoc, mul_assoc, ← mul_assoc C₁]
    have hT1 : supDensity N P ≤ 1 := by
      rw [← famSup_single]
      exact (isNormalizedFamily_single hP h1).famSup_mem.2
    have hT0 : 0 ≤ supDensity N P := by
      rw [← famSup_single]
      exact (isNormalizedFamily_single hP h1).famSup_mem.1.le
    have hsq : supDensity N P ≤ √(supDensity N P) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  refine ⟨?_, fun hΩ1 ↦ ?_⟩
  swap
  · exact Real.le_sqrt_of_sq_le (hmain hΩ1)
  rcases (prob_le_one (μ := chordalMeasure) (s := Ω)).lt_or_eq with hΩ1 | hΩ1
  · have hq0 : 0 < q := by
      refine pow_pos (sub_pos.2 ?_) _
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hΩ1
      rwa [ENNReal.toReal_one] at this
    have h := hmain hΩ1
    have h2 : c * q * kernelDist N P ^ 2 ≤ deficit N P Ω := by
      have hc0 : 0 < c := by positivity
      have := mul_le_mul_of_nonneg_left h (mul_pos hc0 hq0).le
      refine this.trans_eq ?_
      field_simp
    have h3 : concentration N Ω P = (1 - deficit N P Ω) * (1 - q) := by
      rw [deficit, hC0, sub_sub_cancel, div_mul_cancel₀ _ hC0pos.ne']
    rw [h3, hC0]
    exact mul_le_mul_of_nonneg_right (by linarith) hC0pos.le
  · have h0 : q = 0 := by
      rw [hq, measureReal_def, hΩ1, ENNReal.toReal_one, sub_self, zero_pow (Nat.succ_ne_zero N)]
    rw [h0, mul_zero, zero_mul, sub_zero, one_mul]
    exact concentration_le hN hP Ω

/-- **Proposition 1.1.** -/
theorem proposition1_1 : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 → P.natDegree ≤ N →
    polyNorm N P = 1 → MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      asymmetry Ω ≤ c * (1 - chordalMeasure.real Ω) ^ (-(3 * (N + 1) / 2 : ℝ)) /
        chordalMeasure.real Ω * √(deficit N P Ω) := by
  obtain ⟨c, hc, H⟩ := exists_asymmetry_le
  refine ⟨2 * c, by positivity, fun N P Ω hN hP h1 hΩ hΩ0 hΩ1 ↦ ?_⟩
  have hσ : chordalMeasure.real Ω ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_pos hΩ0.ne' (measure_ne_top _ _), ?_⟩
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hΩ1
    rwa [ENNReal.toReal_one] at this
  have h := H N 1 ![P] Ω hN (isNormalizedFamily_single hP h1) hΩ hΩ0 hΩ1
  rw [famDeficit_single hP h1] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (inv_pow_mul_one_add_le N hσ) hc.le).trans_eq ?_
  ring

/-- **Proposition 1.1** in a stronger form, with `1 + 1 / ((N + 1) m(Ω))` instead of `1 / m(Ω)`. It
is the inequality that passes to the limit `N → ∞`. -/
theorem proposition1_1_refined : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 →
    P.natDegree ≤ N → polyNorm N P = 1 → MeasurableSet Ω → 0 < chordalMeasure Ω →
    chordalMeasure Ω < 1 → asymmetry Ω ≤ c * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ *
      (1 + 1 / ((N + 1) * chordalMeasure.real Ω)) * √(deficit N P Ω) := by
  obtain ⟨c, hc, H⟩ := exists_asymmetry_le
  refine ⟨c, hc, fun N P Ω hN hP h1 hΩ hΩ0 hΩ1 ↦ ?_⟩
  have h := H N 1 ![P] Ω hN (isNormalizedFamily_single hP h1) hΩ hΩ0 hΩ1
  rwa [famDeficit_single hP h1] at h

/-- **Theorem 1.2.** The constant depends only on `Φ`. -/
theorem theorem1_2 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ) : ∃ c > 0, ∀ (N : ℕ) (P : ℂ[X]),
    N ≠ 0 → P.natDegree ≤ N → polyNorm N P = 1 →
      kernelDist N P ^ 2 ≤ c * (wehrlEntropy N Φ P - wehrlEntropy N Φ 1) := by
  obtain ⟨C, hC, H⟩ := hΦ.exists_one_sub_famSup_le
  refine ⟨2 * C, by positivity, fun N P hN hP h1 ↦ ?_⟩
  have hR := isNormalizedFamily_single hP h1
  have h := H N 1 ![P] hN hR
  have hent : wehrlEntropy N Φ P =
      -((N + 1) * ∫ z, Φ (famDensity N ![P] z) ∂chordalMeasure) := by
    simp only [wehrlEntropy, h1, one_pow, div_one, famDensity_single]
  rw [← hent, famSup_single] at h
  have hT := hR.famSup_mem
  rw [famSup_single] at hT
  have hsq : supDensity N P ≤ √(supDensity N P) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hT.1, hT.2])
  rw [kernelDist_sq hP h1, mul_assoc]
  linarith

end ConcStab
