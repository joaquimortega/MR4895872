/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.LevelSetBound
public import ConcStab.Isoperimetry

/-!
# The concentration inequality and its stability

The universal bound of Lemma 2.3, Lemma 2.5, Lemma 3.1 and Theorem 1.1, for normalized families.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]} {P : ℂ[X]}

/-- The deficit of a normalized family. -/
noncomputable def famDeficit (N : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ) : ℝ :=
  1 - (N + 1) * (∫ z in Ω, famDensity N R z ∂chordalMeasure) /
    (1 - (1 - chordalMeasure.real Ω) ^ (N + 1))

/-- The deficit of one polynomial. -/
theorem famDeficit_single (h1 : polyNorm N P = 1) (Ω : Set ℂ) :
    famDeficit N ![P] Ω = deficit N P Ω := by
  have hℓ : chordalMeasure.real Ω ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [famDeficit, deficit, concentration_centredDisc_one N hℓ, concentration, h1,
    famDensity_single, one_pow, div_one]

/-- `1 + α (1 - T) ≤ T^(-α)`. -/
private lemma one_add_mul_le_inv_rpow {T α : ℝ} (hT0 : 0 < T) (hα0 : 0 ≤ α) :
    1 + α * (1 - T) ≤ (T ^ α)⁻¹ := by
  have h1 : Real.log T ≤ -(1 - T) := by
    have := Real.log_le_sub_one_of_pos hT0
    linarith
  have h2 : α * (1 - T) ≤ -(Real.log T * α) := by
    have := mul_le_mul_of_nonneg_right h1 hα0
    linarith
  rw [Real.rpow_def_of_pos hT0, ← Real.exp_neg]
  linarith [Real.add_one_le_exp (-(Real.log T * α))]

/-- `1 - t^α ≤ α log (1 / t)`. -/
private lemma one_sub_rpow_le_mul_log {t : ℝ} (ht0 : 0 < t) (α : ℝ) :
    1 - t ^ α ≤ α * Real.log t⁻¹ := by
  have := Real.add_one_le_exp (Real.log t * α)
  rw [← Real.rpow_def_of_pos ht0] at this
  rw [Real.log_inv]
  linarith

/-- Near the maximum, `μ₀ - μ ≥ (1 - T) / (2N)` above a universal level `Ts`. -/
private lemma exists_div_le_modelSuperlevel_sub :
    ∃ Ts ∈ Ioo (0 : ℝ) 1, ∀ (N k : ℕ) (R : Fin k → ℂ[X]),
    N ≠ 0 → IsNormalizedFamily N R → ∀ t ∈ Icc Ts (famSup N R), Ts < famSup N R →
      (1 - famSup N R) / (2 * N) ≤ modelSuperlevel N t - famSuperlevel N R t := by
  obtain ⟨T₀, hT₀, C₀, hC₀, H⟩ :=
    exists_famSuperlevel_le (t₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
  set Ts := max T₀ (max (3 / 4) (1 - 1 / (8 * C₀)))
  have h34 : 3 / 4 ≤ Ts := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 1 - 1 / (8 * C₀) ≤ Ts := (le_max_right _ _).trans (le_max_right _ _)
  have hTs1 : Ts < 1 := max_lt hT₀.2 (max_lt (by norm_num) (sub_lt_self _ (by positivity)))
  refine ⟨Ts, ⟨by linarith, hTs1⟩, fun N k R hN hR t ht hlt ↦ ?_⟩
  set T := famSup N R with hT
  have hT1 : T ≤ 1 := hR.famSup_mem.2
  have hT0 : 0 < T := hR.famSup_mem.1
  have htTs : Ts ≤ t := ht.1
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 1 := ht.2.trans hT1
  set α : ℝ := 1 / (N : ℝ) with hα
  have hα0 : 0 < α := one_div_natCast_pos hN
  have hα1 : α ≤ 1 := by
    rw [hα, one_div]
    exact Nat.cast_inv_le_one N
  have hH := H N k R hN hR ((le_max_left _ _).trans hlt.le) t ⟨by linarith, ht.2⟩
  rw [← hT, ← hα] at hH
  set ε := 1 - T
  have hε0 : 0 ≤ ε := sub_nonneg.2 hT1
  set v := t ^ α with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg ht0.le _
  have htv : t ≤ v := Real.self_le_rpow_of_le_one ht0.le ht1 hα1
  have hinv : 1 + α * ε ≤ (T ^ α)⁻¹ := one_add_mul_le_inv_rpow hT0 hα0.le
  have hdiv : v * (1 + α * ε) ≤ (t / T) ^ α := by
    rw [Real.div_rpow ht0.le hT0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hv0
  have hμ : famSuperlevel N R t ≤ (1 + C₀ * ε) * (1 - v - v * (α * ε)) :=
    hH.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 ht0)
  have hμ0 : 1 - v ≤ α * Real.log t⁻¹ := one_sub_rpow_le_mul_log ht0 α
  have hsmall : C₀ * Real.log t⁻¹ ≤ 1 / 6 := by
    have h1 : C₀ * (1 - t) ≤ 1 / 8 := by
      have h2 : 1 - t ≤ 1 / (8 * C₀) := by linarith
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have h3 : t⁻¹ - 1 = (1 - t) / t := by field_simp
    refine (mul_le_mul_of_nonneg_left (hlog.trans_eq h3) hC₀.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ ht0]
    linarith
  have hmain : ε * (α * (1 / 2)) ≤ ε * (α * v - C₀ * (1 - v)) := by
    refine mul_le_mul_of_nonneg_left ?_ hε0
    have h1 : C₀ * (1 - v) ≤ α * (1 / 6) := by
      refine (mul_le_mul_of_nonneg_left hμ0 hC₀.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hsmall hα0.le
    have h2 : α * (2 / 3) ≤ α * v := mul_le_mul_of_nonneg_left (by linarith) hα0.le
    linarith
  have hextra : 0 ≤ C₀ * ε * (v * (α * ε)) := by positivity
  have e : ε / (2 * N) = ε * (α * (1 / 2)) := by
    rw [hα]
    ring
  rw [e, modelSuperlevel, ← hα, ← hv]
  linear_combination hμ + hmain + hextra

/-- **Lemma 2.3**, the universal bound of the crossing point, for families with `T < 1`. -/
theorem exists_crossing_le : ∃ Ts ∈ Ioo (0 : ℝ) 1, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 →
    IsNormalizedFamily N R → famSup N R < 1 → crossing N (famSuperlevel N R) ≤ Ts := by
  obtain ⟨Ts, hTs, H⟩ := exists_div_le_modelSuperlevel_sub
  refine ⟨Ts, hTs, fun N k R hN hR hT ↦ Real.sSup_le (fun t ht ↦ ?_) hTs.1.le⟩
  by_contra hc
  rw [not_le] at hc
  have hP := hR.isProfile hN
  rcases lt_or_ge t (famSup N R) with htT | htT
  · have h1 := H N k R hN hR t ⟨hc.le, htT.le⟩ (hc.trans htT)
    have h2 : 0 < (1 - famSup N R) / (2 * N) :=
      div_pos (sub_pos.2 hT) (mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)))
    linarith [ht.2]
  · have h1 := ht.2
    rw [hP.eq_zero t htT, modelSuperlevel] at h1
    have : t ^ (1 / (N : ℝ)) < 1 :=
      Real.rpow_lt_one ht.1.1.le ht.1.2 (one_div_natCast_pos hN)
    linarith

/-- Lemma 2.5 when the supremum `T` is far above the level `S` of the estimate for `μ₀ - μ`. -/
private lemma le_rightMass_of_le_sup {N : ℕ} {μ : ℝ → ℝ} {T S : ℝ} (h : IsProfile N μ T)
    (hS1 : S < 1) (hts : crossing N μ ≤ S) (hT1 : T < 1) (hcase : (1 + S) / 2 ≤ T)
    (hgap : ∀ t ∈ Icc S T, (1 - T) / (2 * N) ≤ modelSuperlevel N t - μ t) :
    (1 - S) / 4 / N * (1 - T) ≤ rightMass N μ := by
  have hi : ∀ a b, IntervalIntegrable (fun t ↦ modelSuperlevel N t - μ t) volume a b :=
    fun a b ↦ ((continuous_modelSuperlevel N).intervalIntegrable a b).sub
      h.antitone.intervalIntegrable
  have hST : S ≤ T := by linarith
  have h1 : ∫ _ in S..T, (1 - T) / (2 * N) ≤ ∫ t in S..T, (modelSuperlevel N t - μ t) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hST intervalIntegrable_const (hi _ _)
      fun t ht ↦ hgap t (Ioo_subset_Icc_self ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (1 - S) / 2 * ((1 - T) / (2 * N)) ≤ (T - S) * ((1 - T) / (2 * N)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (by positivity))
  have h3 := h.integral_modelSuperlevel_sub_nonneg le_rfl hts hS1.le
  have h4 := h.integral_modelSuperlevel_sub_nonneg (hts.trans hST) hT1.le le_rfl
  rw [rightMass, ← intervalIntegral.integral_add_adjacent_intervals (hi _ S) (hi S 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi S T) (hi T 1)]
  have e : (1 - S) / 4 / N * (1 - T) = (1 - S) / 2 * ((1 - T) / (2 * N)) := by ring
  linarith

/-- Lemma 2.5 when the supremum `T` is near the level `S`: the part of the
integral above `T` is enough. -/
private lemma le_rightMass_of_sup_le {N : ℕ} {μ : ℝ → ℝ} {T S : ℝ} (h : IsProfile N μ T)
    (hS1 : S < 1) (hcase : T < (1 + S) / 2) :
    (1 - S) / 4 / N * (1 - T) ≤ rightMass N μ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.ne_zero)
  have hT1 : T ≤ 1 := h.mem_Ioc.2
  have hcross := h.crossing_mem
  have hi : ∀ a b, IntervalIntegrable (fun t ↦ modelSuperlevel N t - μ t) volume a b :=
    fun a b ↦ ((continuous_modelSuperlevel N).intervalIntegrable a b).sub
      h.antitone.intervalIntegrable
  have h1 := h.sq_div_le_integral_sub le_rfl hT1
  have h2 := h.integral_modelSuperlevel_sub_nonneg le_rfl hcross.2 hT1
  have h3 : (1 - S) / 2 * (1 - T) ≤ (1 - T) * (1 - T) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : (1 - S) / 4 / N * (1 - T) ≤ (1 - T) ^ 2 / 2 / N := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    linarith
  rw [rightMass, ← intervalIntegral.integral_add_adjacent_intervals (hi _ T) (hi T 1)]
  linarith

/-- **Lemma 2.5** for normalized families. -/
theorem exists_le_rightMass : ∃ C ∈ Ioo (0 : ℝ) 1, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 →
    IsNormalizedFamily N R →
      C / N * (1 - famSup N R) ≤ rightMass N (famSuperlevel N R) := by
  obtain ⟨Ts, hTs, H⟩ := exists_div_le_modelSuperlevel_sub
  obtain ⟨Tc, hTc, Hc⟩ := exists_crossing_le
  -- a common level
  set S := max Ts Tc
  have hS1 : S < 1 := max_lt hTs.2 hTc.2
  have hS0 : 0 < S := hTs.1.trans_le (le_max_left _ _)
  refine ⟨(1 - S) / 4, ⟨by linarith, by linarith⟩, fun N k R hN hR ↦ ?_⟩
  have hP := hR.isProfile hN
  rcases hP.mem_Ioc.2.eq_or_lt with hT1 | hT1
  · rw [hT1, sub_self, mul_zero]
    exact hP.rightMass_nonneg
  rcases le_or_gt ((1 + S) / 2) (famSup N R) with hcase | hcase
  · refine le_rightMass_of_le_sup hP hS1 ((Hc N k R hN hR hT1).trans (le_max_right _ _)) hT1
      hcase fun t ht ↦ H N k R hN hR t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
        ((le_max_left _ _).trans_lt (by linarith))
  · exact le_rightMass_of_sup_le hP hS1 hcase

/-- The integral of `u` on a set of measure `σ` is at most `∫_0^1 min (μ t) σ dt`. -/
theorem IsNormalizedFamily.setIntegral_le (hR : IsNormalizedFamily N R) (Ω : Set ℂ) :
    ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤
      ∫ t in (0 : ℝ)..1, min (famSuperlevel N R t) (chordalMeasure.real Ω) := by
  rw [hR.setIntegral_density Ω]
  have h1 : Antitone fun t ↦ chordalMeasure.real ({z | t < famDensity N R z} ∩ Ω) :=
    fun _ _ hst ↦ measureReal_mono
      (inter_subset_inter_left _ fun _ hz ↦ lt_of_le_of_lt hst hz)
  exact intervalIntegral.integral_mono_on zero_le_one h1.intervalIntegrable
    ((antitone_famSuperlevel N R).min antitone_const).intervalIntegrable fun t _ ↦
      le_min (measureReal_mono inter_subset_left) (measureReal_mono inter_subset_right)

/-- Lemma 2.4 with `σ = m(Ω) < 1`: `∫_{t*}^1 (μ₀ - μ) ≤ (1 - σ)^(-(N+1)) δ / (N + 1)`. -/
private lemma IsNormalizedFamily.rightMass_le_famDeficit (hR : IsNormalizedFamily N R)
    (hN : N ≠ 0) {Ω : Set ℂ} (hσ : chordalMeasure.real Ω ∈ Ioo (0 : ℝ) 1) :
    rightMass N (famSuperlevel N R) ≤
      ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ * (famDeficit N R Ω / (N + 1)) := by
  set σ := chordalMeasure.real Ω with hσdef
  have hq0 : 0 < (1 - σ) ^ (N + 1) := pow_pos (sub_pos.2 hσ.2) _
  have hq1 : 0 < 1 - (1 - σ) ^ (N + 1) :=
    sub_pos.2 (pow_lt_one₀ (by linarith [hσ.2]) (by linarith [hσ.1]) (Nat.succ_ne_zero N))
  refine ((hR.isProfile hN).rightMass_le hσ).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hq0.le))
  have e : famDeficit N R Ω / (N + 1) = 1 / (N + 1) -
      (∫ z in Ω, famDensity N R z ∂chordalMeasure) / (1 - (1 - σ) ^ (N + 1)) := by
    rw [famDeficit, ← hσdef]
    field_simp
  rw [e]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (hR.setIntegral_le Ω) hq1.le) _

/-- The deficit is not negative, that is, (1) for families. -/
theorem IsNormalizedFamily.famDeficit_nonneg (hR : IsNormalizedFamily N R)
    {Ω : Set ℂ} (hΩ : 0 < chordalMeasure Ω) : 0 ≤ famDeficit N R Ω := by
  have hσ0 : 0 < chordalMeasure.real Ω := ENNReal.toReal_pos hΩ.ne' (measure_ne_top _ _)
  have hσ1 : chordalMeasure.real Ω ≤ 1 := measureReal_le_one
  have hui := integrable_famDensity_of_natDegree_le hR.natDegree_le
  rcases eq_or_ne N 0 with hN | hN
  · have h1 : ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤ chordalMeasure.real Ω := by
      have := integral_mono (μ := chordalMeasure.restrict Ω) hui.restrict (integrable_const 1)
        hR.density_le_one
      simpa using this
    rw [famDeficit, hN, Nat.cast_zero, zero_add, one_mul, zero_add, pow_one, sub_sub_cancel,
      sub_nonneg, div_le_one hσ0]
    exact hN ▸ h1
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  rcases hσ1.lt_or_eq with hσ1 | hσ1
  · have h := ((hR.isProfile hN).rightMass_nonneg).trans
      (hR.rightMass_le_famDeficit hN ⟨hσ0, hσ1⟩)
    have h' := nonneg_of_mul_nonneg_right h (inv_pos.2 (pow_pos (sub_pos.2 hσ1) _))
    have := mul_nonneg h' hN1.le
    rwa [div_mul_cancel₀ _ hN1.ne'] at this
  · have h1 : ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤ 1 / (N + 1) := by
      rw [← hR.integral_density]
      exact setIntegral_le_integral hui (ae_of_all _ (famDensity_nonneg N R))
    rw [famDeficit, hσ1, sub_self, zero_pow (Nat.succ_ne_zero N), sub_zero, div_one, sub_nonneg]
    rw [le_div_iff₀ hN1] at h1
    linarith

/-- **Theorem 1.1** for normalized families: `1 - T ≤ C (1 - m(Ω))^(-(N+1)) δ`. -/
theorem exists_one_sub_famSup_le : ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ), N ≠ 0 →
    IsNormalizedFamily N R → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      1 - famSup N R ≤ C * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ * famDeficit N R Ω := by
  obtain ⟨C, hC, H⟩ := exists_le_rightMass
  refine ⟨C⁻¹, inv_pos.2 hC.1, fun N k R Ω hN hR hΩ0 hΩ1 ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hσ := chordalMeasure_real_mem_Ioo hΩ0 hΩ1
  have hq : 0 < ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ :=
    inv_pos.2 (pow_pos (sub_pos.2 hσ.2) _)
  have hδ := hR.famDeficit_nonneg hΩ0
  have h := (H N k R hN hR).trans (hR.rightMass_le_famDeficit hN hσ)
  set δ := famDeficit N R Ω
  set q := ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹
  have h1 : q * (δ / (N + 1)) ≤ q * δ / N := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg hq.le hδ) hNpos (by linarith)
  have h2 := h.trans h1
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hNpos] at h2
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hC.1, mul_comm]
  exact h2

/-- `‖P - e^{iθ} κ_{N,a}‖² = 2 - 2 Re (e^{-iθ} P(a) / (1 + |a|²)^(N/2))`. -/
private lemma exists_polyNorm_sub_sq (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) (a : ℂ) :
    ∃ w : ℂ, ‖w‖ = √(density N P a) ∧ ∀ θ : ℝ,
      polyNorm N (P - C (Complex.exp (θ * Complex.I)) * normKernel N a) ^ 2 =
        2 - 2 * (conj (Complex.exp (θ * Complex.I)) * w).re := by
  set s : ℝ := √(1 + ‖a‖ ^ 2) ^ N with hs
  have hs0 : 0 < s := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  refine ⟨((s⁻¹ : ℝ) : ℂ) * P.eval a, ?_, fun θ ↦ ?_⟩
  · have hs2 : s ^ 2 = (1 + ‖a‖ ^ 2) ^ N := by
      rw [hs, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), density,
      ← hs2, ← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) hs0.le), inv_mul_eq_div]
  · have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hdeg : (C (Complex.exp (θ * Complex.I)) * normKernel N a).natDegree ≤ N :=
      (natDegree_C_mul_le _ _).trans (natDegree_normKernel_le N a)
    have hk : polyInner N P (normKernel N a) = ((s⁻¹ : ℝ) : ℂ) * P.eval a := by
      rw [normKernel, polyInner_C_mul_right, polyInner_reprKernel hP, ← hs, ← Complex.ofReal_inv,
        Complex.conj_ofReal]
    rw [polyNorm_sub_sq hP hdeg, polyNorm_C_mul, he, polyNorm_normKernel, h1,
      polyInner_C_mul_right, hk]
    ring

/-- **Lemma 3.1.** -/
theorem kernelDist_sq (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    kernelDist N P ^ 2 = 2 * (1 - √(supDensity N P)) := by
  have hb : BddAbove (range (density N P)) :=
    ⟨1, fun _ ⟨z, hz⟩ ↦ hz ▸ (density_le hP z).trans_eq (by rw [h1, one_pow])⟩
  set T := supDensity N P
  have huT : ∀ z, density N P z ≤ T := fun z ↦ le_ciSup hb z
  set f : ℂ × ℝ → ℝ := fun p ↦
    polyNorm N (P - C (Complex.exp (p.2 * Complex.I)) * normKernel N p.1) with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p ↦ Real.sqrt_nonneg _
  have hbf : BddBelow (range f) := ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ hf0 p⟩
  change (⨅ p, f p) ^ 2 = _
  set D := ⨅ p, f p
  have hD0 : 0 ≤ D := le_ciInf hf0
  have hlow : √(2 - 2 * √T) ≤ D := by
    refine le_ciInf fun p ↦ Real.sqrt_le_iff.2 ⟨hf0 p, ?_⟩
    obtain ⟨w, hw, he⟩ := exists_polyNorm_sub_sq hP h1 p.1
    have h2 : (conj (Complex.exp (p.2 * Complex.I)) * w).re ≤ √T := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul, hw]
      exact Real.sqrt_le_sqrt (huT _)
    change _ ≤ f p ^ 2
    rw [hf]
    dsimp only
    rw [he]
    linarith
  have hup : ∀ a, √(density N P a) ≤ 1 - D ^ 2 / 2 := by
    intro a
    obtain ⟨w, hw, he⟩ := exists_polyNorm_sub_sq hP h1 a
    have h2 : (conj (Complex.exp (w.arg * Complex.I)) * w).re = ‖w‖ := by
      conv_lhs => arg 1; arg 2; rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [mul_left_comm, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
      simp
    have h3 : D ^ 2 ≤ f (a, w.arg) ^ 2 := pow_le_pow_left₀ hD0 (ciInf_le hbf _) 2
    rw [hf] at h3
    dsimp only at h3
    rw [he, h2, hw] at h3
    linarith
  have hD2 : 0 ≤ 1 - D ^ 2 / 2 := (Real.sqrt_nonneg _).trans (hup 0)
  have hTup : √T ≤ 1 - D ^ 2 / 2 :=
    Real.sqrt_le_iff.2 ⟨hD2, ciSup_le fun z ↦ (Real.sqrt_le_iff.1 (hup z)).2⟩
  have hlow' := (Real.sqrt_le_iff.1 hlow).2
  linarith

end ConcStab
