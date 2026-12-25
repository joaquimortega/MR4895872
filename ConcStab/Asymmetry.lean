/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Concentration
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# The closeness of the set to a disc (Proposition 1.1), for normalized families

Deviation from the paper: the transport map between `A_Ω \ Ω` and `Ω \ A_Ω` given by Brenier's
theorem is replaced by the product coupling of the two sets. The estimates keep the exponent `N` and
the factor `√u₀`, which the paper drops: Corollary 4.1 does not follow from the printed inequality.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]}

/-- The real part of a polynomial with complex coefficients, as a real polynomial. -/
private noncomputable def reMvPolynomial (Q : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).re

/-- At real points `reMvPolynomial Q` is the real part of `Q`. -/
private theorem eval_reMvPolynomial (Q : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (reMvPolynomial Q) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q).re := by
  rw [reMvPolynomial, map_sum, MvPolynomial.eval_eq (fun i ↦ (x i : ℂ)) Q, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h : (∏ i ∈ d.support, (x i : ℂ) ^ d i) = ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [MvPolynomial.eval_monomial, h, Complex.re_mul_ofReal]
  rfl

/-- `∑ |P_j(x + iy)|² - t (1 + x² + y²)^N` is a real polynomial in `x` and `y`. -/
private theorem exists_mvPolynomial_level (N : ℕ) (R : Fin k → ℂ[X]) (t : ℝ) :
    ∃ F : MvPolynomial (Fin 2) ℝ, ∀ z : ℂ, MvPolynomial.eval ![z.re, z.im] F =
      ∑ j, ‖(R j).eval z‖ ^ 2 - t * (1 + ‖z‖ ^ 2) ^ N := by
  set w : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
  set w' : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1
  refine ⟨reMvPolynomial (∑ j, Polynomial.aeval w (R j) *
      Polynomial.aeval w' ((R j).map (starRingEnd ℂ)) - MvPolynomial.C (t : ℂ) *
      (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ N), fun z ↦ ?_⟩
  set e := MvPolynomial.aeval (R := ℂ) fun i ↦ ((![z.re, z.im] i : ℝ) : ℂ)
  have he (Q : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.eval (fun i ↦ ((![z.re, z.im] i : ℝ) : ℂ)) Q = e Q := rfl
  have hw : e w = z := by
    simp [w, e, mul_comm Complex.I]
  have hw' : e w' = conj z := by
    simp [w', e, mul_comm Complex.I, Complex.ext_iff]
  have h1 (p : ℂ[X]) : e (Polynomial.aeval w p) = p.eval z := by
    rw [← Polynomial.aeval_algHom_apply, hw, Polynomial.coe_aeval_eq_eval]
  have h2 (p : ℂ[X]) : e (Polynomial.aeval w' (p.map (starRingEnd ℂ))) = conj (p.eval z) := by
    rw [← Polynomial.aeval_algHom_apply, hw', Polynomial.coe_aeval_eq_eval,
      Polynomial.eval_map_apply]
  have h3 : e (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [e]
    ring
  have h4 : e (MvPolynomial.C (t : ℂ)) = t := by simp [e]
  rw [eval_reMvPolynomial, he, map_sub, map_sum, map_mul e, map_pow, h3, h4]
  simp only [map_mul, h1, h2, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- The level sets of `u` are null sets, unless `u` is constant. -/
theorem IsNormalizedFamily.measure_level_eq_zero (hR : IsNormalizedFamily N R)
    (hT : 1 / (N + 1 : ℝ) < famSup N R) (t : ℝ) :
    chordalMeasure {z | famDensity N R z = t} = 0 := by
  obtain ⟨F, hF⟩ := exists_mvPolynomial_level N R t
  have hlev (z : ℂ) : famDensity N R z = t ↔ MvPolynomial.eval ![z.re, z.im] F = 0 := by
    have hx : (1 + ‖z‖ ^ 2) ^ N ≠ 0 := by positivity
    simp only [famDensity, density, ← Finset.sum_div]
    rw [hF, sub_eq_zero, div_eq_iff hx]
  have hF0 : F ≠ 0 := by
    intro h
    have hu : famDensity N R = fun _ ↦ t :=
      funext fun z ↦ (hlev z).2 (by rw [h, map_zero])
    have h1 := hR.integral_density
    have h2 : famSup N R = t := by rw [famSup, hu, ciSup_const]
    rw [hu, integral_const, probReal_univ, one_smul] at h1
    rw [h2, h1] at hT
    exact hT.false
  refine (withDensity_absolutelyContinuous _ _ : chordalMeasure ≪ volume) ?_
  have h0 := MvPolynomial.volume_setOfPred_eval_eq_zero F hF0
  have hmp := Complex.volume_preserving_equiv_pi
  rw [← hmp.measure_preimage_equiv] at h0
  refine measure_mono_null (fun z (hz : famDensity N R z = t) ↦ ?_) h0
  have he : Complex.measurableEquivPi z = ![z.re, z.im] := rfl
  simp only [mem_preimage, mem_ofPred_eq, he]
  exact (hlev z).1 hz

/-- (33), in a stronger form: `|u - T u₀| ≤ 2 ε √u₀ + ε²`, with `ε² = 1 - T`, if the supremum is
attained at `0`. -/
theorem IsNormalizedFamily.abs_density_sub_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (z : ℂ) :
    |famDensity N R z - famSup N R * density N 1 z| ≤
      2 * √(1 - famSup N R) * √(density N 1 z) + (1 - famSup N R) := by
  have hTm := hR.famSup_mem
  set T := famSup N R
  set S : Fin k → ℂ := fun j ↦ tailEval N (R j) z
  set x : ℝ := (1 + ‖z‖ ^ 2) ^ N with hx
  have hx0 : 0 < x := by positivity
  have : 1 ≤ x := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  have hu₀ : density N 1 z = x⁻¹ := by simp [density, hx]
  set V : ℝ := ∑ j, ‖S j‖ ^ 2
  set L : ℝ := ∑ j, (conj ((R j).coeff 0) * S j).re
  have hV0 : 0 ≤ V := by positivity
  have hVu : V / x ≤ 1 - T := by
    rw [div_le_iff₀ hx0]
    exact (hR.sum_norm_sq_tailEval_le h0 z).trans
      (mul_le_mul_of_nonneg_left (by rw [← hx]; linarith) (sub_nonneg.2 hTm.2))
  have hL : |L| ≤ √T * √V := by
    have h1 : |L| ≤ ∑ j, ‖(R j).coeff 0‖ * ‖S j‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
    rw [IsNormalizedFamily.sum_norm_sq_coeff_zero h0]
  have heq : famDensity N R z - T * density N 1 z = 2 * L / x + V / x := by
    rw [hR.famDensity_eq_tail h0 z, hu₀]
    ring
  have h2 : |2 * L / x| ≤ 2 * √(1 - T) * √(density N 1 z) := by
    have h3 : √V / x ≤ √(1 - T) * √(x⁻¹) := by
      have h4 : √V / x = √(V / x) * √(x⁻¹) := by
        rw [Real.sqrt_div hV0, Real.sqrt_inv, ← div_eq_mul_inv, div_div,
          Real.mul_self_sqrt hx0.le]
      rw [h4]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVu) (Real.sqrt_nonneg _)
    rw [abs_div, abs_mul, abs_two, abs_of_pos hx0, hu₀]
    calc 2 * |L| / x ≤ 2 * (1 * √V) / x := by
          gcongr
          exact hL.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 hTm.2)
            (Real.sqrt_nonneg _))
      _ = 2 * (√V / x) := by ring
      _ ≤ 2 * (√(1 - T) * √(x⁻¹)) := by gcongr
      _ = _ := by ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add h2 ?_)
  rwa [abs_of_nonneg (div_nonneg hV0 hx0.le)]

/-- The closed disc `{chordalDist z w ≤ √σ}`, of measure `σ`. -/
private abbrev discAt (σ : ℝ) (z : ℂ) : Set ℂ := {w | chordalDist z w ≤ √σ}

/-- The disc `Ω*` is `discAt σ 0`. -/
private theorem centredDisc_eq_discAt {σ : ℝ} (h0 : 0 ≤ σ) : centredDisc σ = discAt σ 0 := by
  ext w
  rw [centredDisc, discAt, mem_ofPred_eq, mem_ofPred_eq, chordalDist_comm,
    Real.le_sqrt (chordalDist_nonneg _ _) h0]

/-- The circle `{(1 + |w|²)^(-1/2) = c}` is a null set. -/
private theorem ae_inv_sqrt_one_add_ne (c : ℝ) :
    ∀ᵐ w : ℂ ∂chordalMeasure, (√(1 + ‖w‖ ^ 2))⁻¹ ≠ c := by
  refine (withDensity_absolutelyContinuous _ _ : chordalMeasure ≪ volume).ae_le (ae_iff.2 ?_)
  refine measure_mono_null (t := Metric.sphere (0 : ℂ) (√((c ^ 2)⁻¹ - 1)))
    (fun w (hw : ¬ (√(1 + ‖w‖ ^ 2))⁻¹ ≠ c) ↦ ?_) (Measure.addHaar_sphere _ _ _)
  have h : (√(1 + ‖w‖ ^ 2))⁻¹ = c := not_not.1 hw
  have h2 := congrArg (· ^ 2) h
  simp only [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖w‖ ^ 2)] at h2
  rw [mem_sphere_zero_iff_norm, ← h2, inv_inv, add_sub_cancel_left,
    Real.sqrt_sq (norm_nonneg _)]

/-- The chordal distance to a point that goes to infinity. -/
private theorem tendsto_chordalDist_natCast (w : ℂ) :
    Tendsto (fun n : ℕ ↦ chordalDist n w) atTop (𝓝 (√(1 + ‖w‖ ^ 2))⁻¹) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hinv
    simpa [Function.comp_def] using this
  have h : Tendsto (fun n : ℕ ↦ ‖1 - w * (n : ℂ)⁻¹‖ /
      (√(((n : ℝ))⁻¹ ^ 2 + 1) * √(1 + ‖w‖ ^ 2))) atTop
      (𝓝 (‖1 - w * 0‖ / (√(0 ^ 2 + 1) * √(1 + ‖w‖ ^ 2)))) := by
    refine ((hc.const_mul w).const_sub 1).norm.div
      (((hinv.pow 2).add_const 1).sqrt.mul_const _) ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_one, one_mul]
    positivity
  simp only [mul_zero, sub_zero, norm_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Real.sqrt_one, one_mul, one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ‖(n : ℂ) - w‖ = n * ‖1 - w * (n : ℂ)⁻¹‖ := by
    rw [show (n : ℂ) - w = n * (1 - w * (n : ℂ)⁻¹) by field_simp, norm_mul, Complex.norm_natCast]
  have h2 : √(1 + (n : ℝ) ^ 2) = n * √(((n : ℝ))⁻¹ ^ 2 + 1) := by
    rw [show 1 + (n : ℝ) ^ 2 = n ^ 2 * ((n : ℝ)⁻¹ ^ 2 + 1) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
  rw [chordalDist, h1, Complex.norm_natCast, h2, mul_assoc, mul_div_mul_left _ _ hn'.ne']

/-- The asymmetry is at most the distance to the disc of centre `∞`. -/
private theorem asymmetry_le_disc_infty {Ω E : Set ℂ} (hΩ : MeasurableSet Ω)
    (hE : E = {w | (√(1 + ‖w‖ ^ 2))⁻¹ ≤ √(chordalMeasure.real Ω)}) :
    asymmetry Ω ≤ setDist chordalMeasure Ω E := by
  set σ := chordalMeasure.real Ω
  have hEm : MeasurableSet E := by
    rw [hE]
    exact measurableSet_le (by fun_prop) measurable_const
  have hmem : ∀ᵐ w ∂chordalMeasure, ∀ᶠ n : ℕ in atTop, w ∈ discAt σ n ↔ w ∈ E := by
    filter_upwards [ae_inv_sqrt_one_add_ne (√σ)] with w hw
    rcases hw.lt_or_gt with h | h
    · filter_upwards [(tendsto_chordalDist_natCast w).eventually_lt_const h] with n hn
      simp only [hE, mem_ofPred_eq, h.le, iff_true]
      exact hn.le
    · filter_upwards [(tendsto_chordalDist_natCast w).eventually_const_lt h] with n hn
      simp only [hE, mem_ofPred_eq, h.not_ge, iff_false, not_le]
      exact hn
  have hlim (A : ℕ → Set ℂ) (B : Set ℂ) (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
      (h : ∀ᵐ w ∂chordalMeasure, ∀ᶠ n in atTop, w ∈ A n ↔ w ∈ B) :
      Tendsto (fun n ↦ chordalMeasure.real (A n)) atTop (𝓝 (chordalMeasure.real B)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hB hA h)
  have h1 := hlim (fun n ↦ Ω \ discAt σ n) (Ω \ E)
    (fun n ↦ hΩ.diff (measurableSet_setOf_chordalDist_le _ _)) (hΩ.diff hEm)
    (hmem.mono fun w hw ↦ hw.mono fun n hn ↦ by simp only [Set.mem_sdiff, hn])
  have h2 := hlim (fun n ↦ discAt σ n \ Ω) (E \ Ω)
    (fun n ↦ (measurableSet_setOf_chordalDist_le _ _).diff hΩ) (hEm.diff hΩ)
    (hmem.mono fun w hw ↦ hw.mono fun n hn ↦ by simp only [Set.mem_sdiff, hn])
  have h3 := (h1.add h2).div_const σ
  exact ge_of_tendsto' h3 fun n ↦ asymmetry_le_setDist Ω n

/-- Two rotated sets have the same distance. -/
private theorem setDist_preimage {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {Ω D E : Set ℂ}
    (hΩ : MeasurableSet Ω) (hE : MeasurableSet E)
    (hD : D =ᵐ[chordalMeasure] chordalRotation a b ⁻¹' E) :
    setDist chordalMeasure (chordalRotation a b ⁻¹' Ω) D = setDist chordalMeasure Ω E := by
  have hmp := measurePreserving_chordalRotation h
  have key (A : Set ℂ) (hA : MeasurableSet A) :
      chordalMeasure.real (chordalRotation a b ⁻¹' A) = chordalMeasure.real A :=
    congrArg ENNReal.toReal (hmp.measure_preimage hA.nullMeasurableSet)
  have h1 : chordalMeasure.real (chordalRotation a b ⁻¹' Ω \ D) = chordalMeasure.real (Ω \ E) := by
    rw [← key _ (hΩ.diff hE), preimage_sdiff]
    exact measureReal_congr ((Filter.EventuallyEqSet.refl _ _).diff hD)
  have h2 : chordalMeasure.real (D \ chordalRotation a b ⁻¹' Ω) = chordalMeasure.real (E \ Ω) := by
    rw [← key _ (hE.diff hΩ), preimage_sdiff]
    exact measureReal_congr (hD.diff (Filter.EventuallyEqSet.refl _ _))
  rw [setDist, setDist, h1, h2, key _ hΩ]

/-- The asymmetry is at most the distance to any rotation of the disc `Ω*`, also if the centre of
the rotated disc is the point at infinity. -/
theorem asymmetry_le_of_rotation {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    asymmetry Ω ≤ setDist chordalMeasure (chordalRotation a b ⁻¹' Ω)
      (centredDisc (chordalMeasure.real Ω)) := by
  set σ := chordalMeasure.real Ω
  have h0 : 0 ≤ σ := measureReal_nonneg
  have hmp := measurePreserving_chordalRotation h
  have hpre : chordalMeasure.real (chordalRotation a b ⁻¹' Ω) = σ :=
    congrArg ENNReal.toReal (hmp.measure_preimage hΩ.nullMeasurableSet)
  rw [centredDisc_eq_discAt h0]
  rcases eq_or_ne a 0 with rfl | ha
  · set E : Set ℂ := {w | (√(1 + ‖w‖ ^ 2))⁻¹ ≤ √σ} with hE
    have hEm : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
    have hb : ‖b‖ = 1 := by
      have : ‖b‖ ^ 2 = 1 := by simpa using h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have hD : discAt σ 0 =ᵐ[chordalMeasure] chordalRotation 0 b ⁻¹' E := by
      refine Filter.eventuallyEqSet_iff.2 ((ae_ne_pole_chordalRotation h).mono fun z hz ↦ ?_)
      have hz0 : z ≠ 0 := by
        rintro rfl
        simp at hz
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hr : ‖chordalRotation 0 b z‖ = ‖z‖⁻¹ := by
        rw [chordalRotation, zero_mul, zero_add, map_zero, add_zero, norm_div, norm_mul, norm_neg,
          Complex.norm_conj, hb, one_mul, one_div]
      have he : (√(1 + ‖chordalRotation 0 b z‖ ^ 2))⁻¹ = chordalDist 0 z := by
        have h2 : √(1 + ‖z‖⁻¹ ^ 2) = √(1 + ‖z‖ ^ 2) / ‖z‖ := by
          rw [show 1 + ‖z‖⁻¹ ^ 2 = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 by field_simp; ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq hn.le]
        rw [hr, h2, inv_div, chordalDist, zero_sub, norm_neg, norm_zero]
        norm_num
      simp only [discAt, hE, mem_preimage, mem_ofPred_eq, he]
    rw [setDist_preimage h hΩ hEm hD]
    exact asymmetry_le_disc_infty hΩ hE
  · set c := chordalRotation a b 0
    have hD : discAt σ 0 =ᵐ[chordalMeasure] chordalRotation a b ⁻¹' discAt σ c := by
      refine Filter.eventuallyEqSet_iff.2 ((ae_ne_pole_chordalRotation h).mono fun z hz ↦ ?_)
      have h0' : -conj b * 0 + conj a ≠ 0 := by simpa using ha
      simp only [discAt, mem_preimage, mem_ofPred_eq, c,
        chordalDist_chordalRotation h h0' hz]
    rw [setDist_preimage h hΩ (measurableSet_setOf_chordalDist_le _ _) hD]
    exact asymmetry_le_setDist Ω c

/-- `𝒜_m(Ω) ≤ 1 / m(Ω)`. -/
theorem asymmetry_le_inv (Ω : Set ℂ) :
    asymmetry Ω ≤ (chordalMeasure.real Ω)⁻¹ := by
  refine (asymmetry_le_setDist Ω 0).trans ?_
  set D := discAt (chordalMeasure.real Ω) 0
  have hDm : MeasurableSet D := measurableSet_setOf_chordalDist_le _ _
  have h1 : chordalMeasure.real (Ω \ D) + chordalMeasure.real (D \ Ω) ≤ 1 := by
    calc _ ≤ chordalMeasure.real Dᶜ + chordalMeasure.real D :=
          add_le_add (measureReal_mono (sdiff_subset_compl _ _)) (measureReal_mono sdiff_subset)
      _ = 1 := by rw [add_comm, measureReal_add_measureReal_compl hDm, probReal_univ]
  rw [setDist, ← one_div]
  exact div_le_div_of_nonneg_right h1 measureReal_nonneg

/-- The factor of the paper is larger than the factor of `exists_asymmetry_le`. -/
theorem inv_pow_mul_one_add_le (N : ℕ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ((1 - σ) ^ (N + 1))⁻¹ * (1 + 1 / ((N + 1) * σ)) ≤
      2 * (1 - σ) ^ (-(3 * (N + 1) / 2 : ℝ)) / σ := by
  obtain ⟨h0, h1⟩ := hσ
  have hb : 0 < 1 - σ := by linarith
  set K := ((1 - σ) ^ (N + 1))⁻¹
  have h2 : K ≤ (1 - σ) ^ (-(3 * (N + 1) / 2 : ℝ)) := by
    have h3 : K = (1 - σ) ^ (-((N + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hb.le, Real.rpow_natCast]
    rw [h3]
    refine Real.rpow_le_rpow_of_exponent_ge hb (by linarith) ?_
    push_cast
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have h4 : 1 + 1 / ((N + 1) * σ) ≤ 2 / σ := by
    have h5 : 1 ≤ 1 / σ := (one_le_div h0).2 h1.le
    have h6 : 1 / ((N + 1) * σ) ≤ 1 / σ := by
      refine one_div_le_one_div_of_le h0 (le_mul_of_one_le_left h0.le ?_)
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    have : 2 / σ = 1 / σ + 1 / σ := by ring
    linarith
  calc K * (1 + 1 / ((N + 1) * σ)) ≤ (1 - σ) ^ (-(3 * (N + 1) / 2 : ℝ)) * (2 / σ) :=
        mul_le_mul h2 h4 (by positivity) (Real.rpow_nonneg hb.le _)
    _ = _ := by ring

/-! ### The proof of Proposition 1.1 -/

/-- (4): the measure of `{u₀ > κ}`. -/
private theorem measureReal_lt_density_one (hN : N ≠ 0) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) :
    chordalMeasure.real {z | κ < density N 1 z} = 1 - κ ^ (1 / (N : ℝ)) :=
  superlevel_one hN hκ

/-- The width of the ring in the variable `chordalDist z 0 ^ 2`. -/
private theorem one_sub_mul_rpow_sub_le {σ y p : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hy0 : 0 ≤ y)
    (hy : y ≤ 3 / 4) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - σ) * ((1 + y) ^ p - (1 - y) ^ p) ∈ Icc 0 (5 * (p * y)) := by
  have h1y : 0 < 1 - y := by linarith
  have h1 : (1 + y) ^ p ≤ 1 + p * y :=
    rpow_one_add_le_one_add_mul_self (by linarith) hp0 hp1
  have h2 : 1 - 4 * (p * y) ≤ (1 - y) ^ p := by
    have h3 : ((1 - y)⁻¹) ^ p ≤ 1 + 4 * (p * y) := by
      have h4 : (1 - y)⁻¹ ≤ 1 + 4 * y := by
        rw [inv_le_iff_one_le_mul₀ h1y]
        nlinarith
      refine (Real.rpow_le_rpow (by positivity) h4 hp0).trans ?_
      refine (rpow_one_add_le_one_add_mul_self (by linarith) hp0 hp1).trans_eq (by ring)
    rw [Real.inv_rpow h1y.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos h1y _)] at h3
    have : 0 ≤ p * y := mul_nonneg hp0 hy0
    have h5 : (1 - y) ^ p ≤ 1 := Real.rpow_le_one h1y.le (by linarith) hp0
    nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * (p * y))]
  have h7 : 0 ≤ (1 + y) ^ p - (1 - y) ^ p :=
    sub_nonneg.2 (Real.rpow_le_rpow h1y.le (by linarith) hp0)
  refine ⟨mul_nonneg (by linarith [hσ.2]) h7, ?_⟩
  exact (mul_le_of_le_one_left h7 (by linarith [hσ.1])).trans (by linarith)

/-- `chordalDist z 0 ^ 2` is uniformly distributed: the measure of a ring is at most its width. -/
private theorem chordalMeasure_sq_chordalDist_mem_Icc_le (lo hi : ℝ) :
    chordalMeasure {z : ℂ | chordalDist z 0 ^ 2 ∈ Icc lo hi} ≤ ENNReal.ofReal (hi - lo) := by
  have h := lintegral_comp_chordalDist_sq (φ := (Icc lo hi).indicator 1)
    (measurable_one.indicator measurableSet_Icc) 0
  have hmeas : MeasurableSet {z : ℂ | chordalDist z 0 ^ 2 ∈ Icc lo hi} :=
    (((continuous_chordalDist.comp (continuous_id.prodMk continuous_const)).pow 2).measurable)
      measurableSet_Icc
  have h2 (z : ℂ) : (Icc lo hi).indicator (1 : ℝ → ℝ≥0∞) (chordalDist z 0 ^ 2) =
      {z : ℂ | chordalDist z 0 ^ 2 ∈ Icc lo hi}.indicator 1 z := rfl
  simp only [h2] at h
  rw [lintegral_indicator_one hmeas] at h
  rw [h, lintegral_indicator_one measurableSet_Icc, ← Real.volume_Icc]
  exact Measure.restrict_apply_le _ _

/-- The measure of the ring `{b (1 - y) ≤ u₀ ≤ b (1 + y)}`, `b = (1 - σ)^N`. -/
private theorem measureReal_ring_le (hN : N ≠ 0) {σ y : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hy0 : 0 ≤ y) (hy : y ≤ 3 / 4) :
    chordalMeasure.real {z | (1 - σ) ^ N * (1 - y) ≤ density N 1 z ∧
      density N 1 z ≤ (1 - σ) ^ N * (1 + y)} ≤ 5 * y / N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set p : ℝ := 1 / (N : ℝ) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hN0]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hb : 0 < 1 - σ := by linarith [hσ.2]
  have hroot (x : ℝ) (hx : 0 ≤ x) : ((1 - σ) ^ N * x) ^ p = (1 - σ) * x ^ p := by
    rw [Real.mul_rpow (pow_nonneg hb.le _) hx, hp, one_div, Real.pow_rpow_inv_natCast hb.le hN]
  set lo := 1 - (1 - σ) * (1 + y) ^ p
  set hi := 1 - (1 - σ) * (1 - y) ^ p
  have hsub : {z | (1 - σ) ^ N * (1 - y) ≤ density N 1 z ∧
      density N 1 z ≤ (1 - σ) ^ N * (1 + y)} ⊆
        {z | chordalDist z 0 ^ 2 ∈ Icc lo hi} := by
    intro z hz
    have hd : 0 ≤ 1 - chordalDist z 0 ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (chordalDist_nonneg _ _) (chordalDist_le_one _ _))
    have hr : (density N 1 z) ^ p = 1 - chordalDist z 0 ^ 2 := by
      rw [density_one_eq, hp, one_div, Real.pow_rpow_inv_natCast hd hN]
    have h1 := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hb.le _) (by linarith)) hz.1 hp0
    have h2 := Real.rpow_le_rpow (density_nonneg _ _ _) hz.2 hp0
    rw [hroot _ (by linarith), hr] at h1
    rw [hroot _ (by linarith), hr] at h2
    exact ⟨by simp only [lo]; linarith, by simp only [hi]; linarith⟩
  have h := one_sub_mul_rpow_sub_le hσ hy0 hy hp0 hp1
  have h8 : (1 - σ) * ((1 + y) ^ p - (1 - y) ^ p) = hi - lo := by simp only [hi, lo]; ring
  rw [h8] at h
  refine (measureReal_mono hsub).trans (le_trans
    (ENNReal.toReal_le_of_le_ofReal h.1 (chordalMeasure_sq_chordalDist_mem_Icc_le _ _))
    (h.2.trans_eq ?_))
  rw [hp]
  ring

/-- The distribution function of `u` takes every value `σ ∈ (0, 1)`. -/
private theorem exists_measureReal_eq (hR : IsNormalizedFamily N R)
    (hT : 1 / (N + 1 : ℝ) < famSup N R) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ∃ t, chordalMeasure.real {z | t < famDensity N R z} = σ := by
  have hc := continuous_famDensity N R
  have hm (t : ℝ) : MeasurableSet {z | t < famDensity N R z} :=
    measurableSet_lt measurable_const hc.measurable
  set μ : ℝ → ℝ := fun t ↦ chordalMeasure.real {z | t < famDensity N R z}
  have hμ : μ = fun t ↦ ∫ z, {z | t < famDensity N R z}.indicator 1 z ∂chordalMeasure :=
    funext fun t ↦ (integral_indicator_one (hm t)).symm
  have hcont : Continuous μ := by
    rw [hμ]
    refine continuous_iff_continuousAt.2 fun t ↦ continuousAt_of_dominated (bound := fun _ ↦ 1)
      (Eventually.of_forall fun s ↦ (measurable_one.indicator (hm s)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ae_of_all _ fun z ↦
        (norm_indicator_le_norm_self _ _).trans (by simp)) (integrable_const _) ?_
    have hne : ∀ᵐ z ∂chordalMeasure, famDensity N R z ≠ t :=
      ae_iff.2 (by simpa using hR.measure_level_eq_zero hT t)
    refine hne.mono fun z hz ↦ ?_
    rcases hz.lt_or_gt with h | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [eventually_gt_nhds h] with s hs
      rw [indicator_of_notMem (show ¬ s < famDensity N R z from hs.not_gt)]
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [eventually_lt_nhds h] with s hs
      rw [indicator_of_mem (show s < famDensity N R z from hs), Pi.one_apply]
  have h0 : μ 0 = 1 := by
    have h1 : ∀ᵐ z ∂chordalMeasure, 0 < famDensity N R z := by
      refine (ae_iff.2 (by simpa using hR.measure_level_eq_zero hT 0)).mono
        fun z (hz : famDensity N R z ≠ 0) ↦ (famDensity_nonneg N R z).lt_of_ne' hz
    have h2 : {z | 0 < famDensity N R z} =ᵐ[chordalMeasure] (univ : Set ℂ) :=
      Filter.eventuallyEqSet_iff.2 (h1.mono fun z hz ↦ iff_of_true hz (mem_univ z))
    exact (measureReal_congr h2).trans probReal_univ
  have hT' : μ (famSup N R) = 0 := by
    have : {z | famSup N R < famDensity N R z} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ (hz.trans_le (hR.density_le_famSup z)).false
    simp only [μ, this, measureReal_empty]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hR.famSup_mem.1.le hcont.continuousOn
    (show σ ∈ Icc (μ (famSup N R)) (μ 0) by rw [h0, hT']; exact ⟨hσ.1.le, hσ.2.le⟩)
  exact ⟨t, ht⟩

/-- If `f₊(s) > t ≥ f₋(√b)`, then `s² ≥ b (1 - 13 η)`. Here `f_±(s) = T s² ± (2 ε s + ε²)`. -/
private theorem le_sq_of_superlevel {s sb ε η T t : ℝ} (hsb : 0 < sb) (hs0 : 0 ≤ s)
    (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hT2 : 1 / 2 ≤ T) (hεsb : 1000 * ε ≤ sb) (hε : ε ≤ η * sb)
    (hlow : T * sb ^ 2 - 2 * ε * sb - ε ^ 2 ≤ t) (ht : t < T * s ^ 2 + 2 * ε * s + ε ^ 2) :
    sb ^ 2 * (1 - 13 * η) ≤ s ^ 2 := by
  rcases le_or_gt sb s with h | h
  · refine le_trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith)) ?_
    exact pow_le_pow_left₀ hsb.le h 2
  have h1 : T * (sb ^ 2 - s ^ 2) ≤ 6 * ε * sb := by
    have := (hlow.trans_lt ht).le
    nlinarith [mul_le_mul_of_nonneg_left h.le hε0,
      mul_le_mul_of_nonneg_left (show ε ≤ sb by linarith) hε0]
  have h2 : sb ^ 2 - s ^ 2 ≤ 12 * ε * sb := by
    have h3 : 0 ≤ sb ^ 2 - s ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hs0 h.le 2)
    nlinarith [mul_le_mul_of_nonneg_right hT2 h3]
  nlinarith [mul_le_mul_of_nonneg_right hε hsb.le, mul_nonneg hη0 (sq_nonneg sb)]

/-- If `f₋(s) ≤ t ≤ f₊(√b)`, then `s² ≤ b (1 + 13 η)`. -/
private theorem sq_le_of_sublevel {s sb ε η T t : ℝ} (hsb : 0 < sb) (hs0 : 0 ≤ s)
    (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000) (hT2 : 1 / 2 ≤ T) (hεsb : 1000 * ε ≤ sb)
    (hε : ε ≤ η * sb) (hup : t ≤ T * sb ^ 2 + 2 * ε * sb + ε ^ 2)
    (ht : T * s ^ 2 - 2 * ε * s - ε ^ 2 ≤ t) : s ^ 2 ≤ sb ^ 2 * (1 + 13 * η) := by
  rcases le_or_gt s sb with h | h
  · refine le_trans (pow_le_pow_left₀ hs0 h 2) ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have h1 : T * (s - sb) * (s + sb) ≤ 3 * ε * (s + sb) := by
    have := ht.trans hup
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * ε ≤ s + sb by linarith) hε0]
  have h2 : T * (s - sb) ≤ 3 * ε := le_of_mul_le_mul_right h1 (by linarith)
  have h3 : s ≤ sb * (1 + 6 * η) := by
    nlinarith [mul_le_mul_of_nonneg_right hT2 (sub_nonneg.2 h.le)]
  refine (pow_le_pow_left₀ hs0 h3 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hη hη0]

/-- The level `t` of the superlevel set of measure `σ` is at least `f₋(√b)`. -/
private theorem sub_le_level (hN : N ≠ 0) {σ ε T t : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hT2 : 1 / 2 ≤ T) (hεsb : 1000 * ε ≤ √((1 - σ) ^ N))
    (hu : ∀ z, T * √(density N 1 z) ^ 2 - 2 * ε * √(density N 1 z) - ε ^ 2 ≤ famDensity N R z)
    (ht : chordalMeasure.real {z | t < famDensity N R z} = σ) :
    T * √((1 - σ) ^ N) ^ 2 - 2 * ε * √((1 - σ) ^ N) - ε ^ 2 ≤ t := by
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  set sb := √((1 - σ) ^ N)
  have hsb : 0 < sb := Real.sqrt_pos.2 (pow_pos h1σ N)
  have hsb2 : sb ^ 2 = (1 - σ) ^ N := Real.sq_sqrt (pow_pos h1σ N).le
  have hsb1 : sb ^ 2 < 1 := hsb2.trans_lt (pow_lt_one₀ h1σ.le (by linarith [hσ.1]) hN)
  by_contra hlt
  have hev : ∀ᶠ s in 𝓝[<] sb, t < T * s ^ 2 - 2 * ε * s - ε ^ 2 :=
    ((by fun_prop : Continuous fun s : ℝ ↦ T * s ^ 2 - 2 * ε * s - ε ^ 2).continuousAt
      |>.eventually_const_lt (not_le.1 hlt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsLT (half_lt_self hsb))).exists
  have hs0 : 0 ≤ s := by linarith
  have hsub : {z | s ^ 2 < density N 1 z} ⊆ {z | t < famDensity N R z} := by
    intro z (hz : s ^ 2 < density N 1 z)
    have h1 : s < √(density N 1 z) := Real.lt_sqrt_of_sq_lt hz
    have h2 : 0 ≤ T * (√(density N 1 z) + s) - 2 * ε := by
      nlinarith [mul_le_mul hT2 (show sb / 2 ≤ √(density N 1 z) + s by linarith)
        (by positivity) (by linarith : (0 : ℝ) ≤ T)]
    exact hs.trans_le (le_trans (by nlinarith [mul_nonneg (sub_nonneg.2 h1.le) h2]) (hu z))
  have hm := (measureReal_mono (μ := chordalMeasure) hsub).trans_eq ht
  have hs3 : s ^ 2 < sb ^ 2 := pow_lt_pow_left₀ hs2 hs0 two_ne_zero
  rw [measureReal_lt_density_one hN ⟨sq_nonneg s, (hs3.trans hsb1).le⟩] at hm
  have hroot : (sb ^ 2) ^ (1 / (N : ℝ)) = 1 - σ := by
    rw [hsb2, one_div, Real.pow_rpow_inv_natCast h1σ.le hN]
  have := Real.rpow_lt_rpow (sq_nonneg s) hs3
    (show (0 : ℝ) < 1 / N from one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)))
  linarith

/-- The level `t` of the superlevel set of measure `σ` is at most `f₊(√b)`. -/
private theorem level_le_add (hN : N ≠ 0) {σ ε T t : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hε0 : 0 ≤ ε) (hT0 : 0 ≤ T)
    (hu : ∀ z, famDensity N R z ≤ T * √(density N 1 z) ^ 2 + 2 * ε * √(density N 1 z) + ε ^ 2)
    (ht : chordalMeasure.real {z | t < famDensity N R z} = σ) :
    t ≤ T * √((1 - σ) ^ N) ^ 2 + 2 * ε * √((1 - σ) ^ N) + ε ^ 2 := by
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  set sb := √((1 - σ) ^ N)
  have hsb : 0 < sb := Real.sqrt_pos.2 (pow_pos h1σ N)
  have hsb2 : sb ^ 2 = (1 - σ) ^ N := Real.sq_sqrt (pow_pos h1σ N).le
  have hsb1 : sb < 1 := by
    nlinarith [pow_lt_one₀ (n := N) h1σ.le (by linarith [hσ.1]) hN]
  by_contra hlt
  have hev : ∀ᶠ s in 𝓝[>] sb, T * s ^ 2 + 2 * ε * s + ε ^ 2 < t :=
    ((by fun_prop : Continuous fun s : ℝ ↦ T * s ^ 2 + 2 * ε * s + ε ^ 2).continuousAt
      |>.eventually_lt_const (not_le.1 hlt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT hsb1)).exists
  have hs0 : 0 ≤ s := by linarith
  have hsub : {z | t < famDensity N R z} ⊆ {z | s ^ 2 < density N 1 z} := by
    intro z (hz : t < famDensity N R z)
    have h1 : s < √(density N 1 z) := by
      by_contra h2
      have h3 := not_lt.1 h2
      have h4 : famDensity N R z ≤ T * s ^ 2 + 2 * ε * s + ε ^ 2 := by
        refine (hu z).trans ?_
        gcongr
      exact (hz.trans_le (h4.trans hs.le)).false
    exact (Real.lt_sqrt hs0).1 h1
  have hm := ht.symm.trans_le (measureReal_mono (μ := chordalMeasure) hsub)
  have hs3 : sb ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs1 hsb.le two_ne_zero
  rw [measureReal_lt_density_one hN ⟨sq_nonneg s, pow_le_one₀ hs0 hs2.le⟩] at hm
  have hroot : (sb ^ 2) ^ (1 / (N : ℝ)) = 1 - σ := by
    rw [hsb2, one_div, Real.pow_rpow_inv_natCast h1σ.le hN]
  have := Real.rpow_lt_rpow (sq_nonneg sb) hs3
    (show (0 : ℝ) < 1 / N from one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)))
  linarith

/-- Step 1, (34): the superlevel set of measure `σ` is close to the disc `{u₀ ≥ (1 - σ)^N}`. -/
private theorem exists_superlevel_near_disc (hN : N ≠ 0) (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (hT : 1 / (N + 1 : ℝ) < famSup N R)
    {σ η : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hη : η ≤ 1 / 1000)
    (hε : √(1 - famSup N R) ≤ η * √((1 - σ) ^ N)) :
    ∃ t, chordalMeasure.real {z | t < famDensity N R z} = σ ∧
      (∀ z, t < famDensity N R z → (1 - σ) ^ N * (1 - 13 * η) ≤ density N 1 z) ∧
      (∀ z, famDensity N R z ≤ t → density N 1 z ≤ (1 - σ) ^ N * (1 + 13 * η)) := by
  obtain ⟨t, ht⟩ := exists_measureReal_eq hR hT hσ
  have hTm := hR.famSup_mem
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  set b := (1 - σ) ^ N
  set sb := √b
  set T := famSup N R
  set ε := √(1 - T)
  have hb0 : 0 < b := pow_pos h1σ N
  have hb1 : b < 1 := pow_lt_one₀ h1σ.le (by linarith [hσ.1]) hN
  have hsb : 0 < sb := Real.sqrt_pos.2 hb0
  have hsb2 : sb ^ 2 = b := Real.sq_sqrt hb0.le
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left (hε0.trans hε) hsb
  have hεsb : 1000 * ε ≤ sb := by nlinarith [mul_le_mul_of_nonneg_right hη hsb.le]
  have hε2 : ε ^ 2 = 1 - T := Real.sq_sqrt (sub_nonneg.2 hTm.2)
  have hT2 : 1 / 2 ≤ T := by nlinarith
  have hu (z : ℂ) : T * √(density N 1 z) ^ 2 - 2 * ε * √(density N 1 z) - ε ^ 2 ≤
      famDensity N R z ∧ famDensity N R z ≤
        T * √(density N 1 z) ^ 2 + 2 * ε * √(density N 1 z) + ε ^ 2 := by
    have h := abs_le.1 (hR.abs_density_sub_le h0 z)
    rw [← Real.sq_sqrt (density_nonneg N 1 z), Real.sqrt_sq (Real.sqrt_nonneg _),
      show famSup N R = T from rfl, ← hε2, Real.sqrt_sq hε0] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hlow : T * sb ^ 2 - 2 * ε * sb - ε ^ 2 ≤ t :=
    sub_le_level hN hσ hT2 hεsb (fun z ↦ (hu z).1) ht
  have hup : t ≤ T * sb ^ 2 + 2 * ε * sb + ε ^ 2 :=
    level_le_add hN hσ hε0 hTm.1.le (fun z ↦ (hu z).2) ht
  refine ⟨t, ht, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  all_goals
    have hs2 : √(density N 1 z) ^ 2 = density N 1 z := Real.sq_sqrt (density_nonneg N 1 z)
    have hs0 : 0 ≤ √(density N 1 z) := Real.sqrt_nonneg _
    rw [← hs2, ← hsb2]
  · exact le_sq_of_superlevel hsb hs0 hε0 hη0 hT2 hεsb hε hlow (hz.trans_le (hu z).2)
  · exact sq_le_of_sublevel hsb hs0 hε0 hη0 hη hT2 hεsb hε hup ((hu z).1.trans hz)

/-- The estimate of `u z - u w` on the set `{u₀ w < (1 - λ) u₀ z}`, with `u₀ z ≈ (1 - σ)^N`. -/
private theorem le_density_sub (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) {b η lam : ℝ} {z w : ℂ} (hb0 : 0 < b)
    (hε : √(1 - famSup N R) ≤ η * √b) (hlam : 64 * η ≤ lam) (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 4) (hz : b * (1 - 13 * η) ≤ density N 1 z)
    (hw : density N 1 w < (1 - lam) * density N 1 z) :
    lam * b / 8 ≤ famDensity N R z - famDensity N R w := by
  have hTm := hR.famSup_mem
  set T := famSup N R with hT
  set ε := √(1 - T) with hεdef
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε2 : ε ^ 2 = 1 - T := Real.sq_sqrt (sub_nonneg.2 hTm.2)
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left (hε0.trans hε) (Real.sqrt_pos.2 hb0)
  have hη : η ≤ 1 / 256 := by linarith
  set s := √(density N 1 z) with hs
  set r := √(density N 1 w) with hr
  have hs2 : s ^ 2 = density N 1 z := Real.sq_sqrt (density_nonneg _ _ _)
  have hr2 : r ^ 2 = density N 1 w := Real.sq_sqrt (density_nonneg _ _ _)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hbs : b ≤ 2 * s ^ 2 := by
    rw [hs2]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - 13 * η by linarith) hb0.le]
  have hsb : √b ≤ 2 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hεs : ε ≤ 2 * η * s :=
    hε.trans ((mul_le_mul_of_nonneg_left hsb hη0).trans_eq (by ring))
  have hT2 : 1 / 2 ≤ T := by
    have : ε ≤ 1 / 2 := by
      have h1 : s ≤ 1 := by
        rw [hs, Real.sqrt_le_one, density_one_eq]
        exact pow_le_one₀ (sub_nonneg.2 (pow_le_one₀ (chordalDist_nonneg _ _)
          (chordalDist_le_one _ _))) (sub_le_self _ (sq_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_left h1 hη0]
    nlinarith
  have hrs : r ≤ s := Real.sqrt_le_sqrt
    (hw.le.trans (mul_le_of_le_one_left (density_nonneg _ _ _) (by linarith)))
  have h1 := (abs_le.1 (hR.abs_density_sub_le h0 z)).1
  have h2 := (abs_le.1 (hR.abs_density_sub_le h0 w)).2
  rw [← hT, ← hεdef, ← hs, ← hs2] at h1
  rw [← hT, ← hεdef, ← hr, ← hr2] at h2
  rw [← hr2, ← hs2] at hw
  have h3 : T * (lam * s ^ 2) ≤ T * (s ^ 2 - r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : 1 / 2 * (lam * s ^ 2) ≤ T * (lam * s ^ 2) :=
    mul_le_mul_of_nonneg_right hT2 (by positivity)
  have h5 : ε * r ≤ 2 * η * s ^ 2 :=
    (mul_le_mul hεs hrs hr0 (by positivity)).trans_eq (by ring)
  have h6 : ε * s ≤ 2 * η * s ^ 2 :=
    (mul_le_mul_of_nonneg_right hεs hs0).trans_eq (by ring)
  have h7 : ε ^ 2 ≤ η * s ^ 2 / 2 := by
    refine (pow_le_pow_left₀ hε0 hεs 2).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hη (mul_nonneg hη0 (sq_nonneg s))]
  have h8 : 64 * η * s ^ 2 ≤ lam * s ^ 2 := mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
  have h9 : lam * b ≤ lam * (2 * s ^ 2) := mul_le_mul_of_nonneg_left hbs hlam0.le
  have h10 : 0 ≤ η * s ^ 2 := mul_nonneg hη0 (sq_nonneg _)
  linarith

/-- Two sets of the same measure have differences of the same measure. -/
private theorem measureReal_sdiff_comm {A Ω : Set ℂ} (hA : MeasurableSet A) (hΩ : MeasurableSet Ω)
    (h : chordalMeasure.real A = chordalMeasure.real Ω) :
    chordalMeasure.real (Ω \ A) = chordalMeasure.real (A \ Ω) := by
  have h1 := measureReal_inter_add_sdiff (μ := chordalMeasure) (s := A) hΩ
  have h2 := measureReal_inter_add_sdiff (μ := chordalMeasure) (s := Ω) hA
  rw [inter_comm] at h2
  linarith

/-- The mean of `u z - u w` over `(A \ Ω) × (Ω \ A)`, for sets of the same measure. -/
private theorem integral_prod_sdiff_sub {A Ω : Set ℂ} (hA : MeasurableSet A)
    (hΩ : MeasurableSet Ω) (h : chordalMeasure.real A = chordalMeasure.real Ω) {u : ℂ → ℝ}
    (hu : Integrable u chordalMeasure) :
    ∫ p, u p.1 - u p.2 ∂(chordalMeasure.restrict (A \ Ω)).prod (chordalMeasure.restrict (Ω \ A)) =
      chordalMeasure.real (A \ Ω) *
        ((∫ z in A, u z ∂chordalMeasure) - ∫ z in Ω, u z ∂chordalMeasure) := by
  have h1 := integral_inter_add_sdiff (μ := chordalMeasure) (s := A) hΩ hu.integrableOn
  have h2 := integral_inter_add_sdiff (μ := chordalMeasure) (s := Ω) hA hu.integrableOn
  rw [inter_comm] at h2
  rw [integral_sub (hu.restrict.comp_fst _) (hu.restrict.comp_snd _), integral_fun_fst,
    integral_fun_snd, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
    measureReal_sdiff_comm hA hΩ h, smul_eq_mul, smul_eq_mul, ← mul_sub]
  congr 1
  linarith

/-- Pairs `(z, w)` with `u₀ z ≥ b (1 - 13 η)`, `u₀ w ≤ b (1 + 13 η)` and `u₀ w ≥ (1 - λ) u₀ z`
have `w` in a ring around the circle `u₀ = b = (1 - σ)^N`. -/
private theorem measureReal_prod_compl_le (hN : N ≠ 0) {σ η lam : ℝ} {X Y : Set ℂ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hX : MeasurableSet X) (hY : MeasurableSet Y) (hη0 : 0 ≤ η)
    (hlam : 64 * η ≤ lam) (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4)
    (hXu : ∀ z ∈ X, (1 - σ) ^ N * (1 - 13 * η) ≤ density N 1 z)
    (hYu : ∀ z ∈ Y, density N 1 z ≤ (1 - σ) ^ N * (1 + 13 * η)) :
    ((chordalMeasure.restrict X).prod (chordalMeasure.restrict Y)).real
        {p | density N 1 p.2 < (1 - lam) * density N 1 p.1}ᶜ ≤
      chordalMeasure.real X * (5 * (lam + 13 * η) / N) := by
  set b := (1 - σ) ^ N
  have hb0 : 0 < b := pow_pos (by linarith [hσ.2]) N
  set ν := (chordalMeasure.restrict X).prod (chordalMeasure.restrict Y)
  set y := lam + 13 * η
  set ring := {z | b * (1 - y) ≤ density N 1 z ∧ density N 1 z ≤ b * (1 + y)}
  have hmem : ∀ᵐ p ∂ν, p.1 ∈ X ∧ p.2 ∈ Y := by
    rw [show ν = (chordalMeasure.prod chordalMeasure).restrict (X ×ˢ Y) from
      Measure.prod_restrict _ _]
    exact ae_restrict_mem (hX.prod hY)
  have h1 : ν.real {p | density N 1 p.2 < (1 - lam) * density N 1 p.1}ᶜ ≤
      ν.real (univ ×ˢ ring) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    refine hmem.mono fun p hp
      (hpB : p ∈ {p : ℂ × ℂ | density N 1 p.2 < (1 - lam) * density N 1 p.1}ᶜ) ↦ ?_
    refine ⟨mem_univ _, ?_, (hYu _ hp.2).trans
      (mul_le_mul_of_nonneg_left (by linarith) hb0.le)⟩
    have h2 : (1 - lam) * density N 1 p.1 ≤ density N 1 p.2 := not_lt.1 hpB
    refine le_trans ?_ h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hXu _ hp.1) (by linarith))
    nlinarith [mul_nonneg hb0.le (mul_nonneg hη0 hlam0.le)]
  refine h1.trans ?_
  rw [measureReal_prod_prod, measureReal_restrict_apply_univ]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)) ?_
  exact measureReal_ring_le hN hσ (by positivity) (by linarith)

/-- Markov's inequality: the pairs `(z, w)` with `u₀ w < (1 - λ) u₀ z` are few if the mean of
`u z - u w` is small. -/
private theorem measureReal_prod_far_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) {b η lam : ℝ} {X Y : Set ℂ} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (hb0 : 0 < b) (hε : √(1 - famSup N R) ≤ η * √b) (hlam : 64 * η ≤ lam)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) (hXu : ∀ z ∈ X, b * (1 - 13 * η) ≤ density N 1 z)
    (hle : ∀ z ∈ X, ∀ w ∈ Y, famDensity N R w ≤ famDensity N R z)
    (hint : Integrable (famDensity N R) chordalMeasure) :
    ((chordalMeasure.restrict X).prod (chordalMeasure.restrict Y)).real
        {p | density N 1 p.2 < (1 - lam) * density N 1 p.1} ≤
      (∫ p, famDensity N R p.1 - famDensity N R p.2
          ∂(chordalMeasure.restrict X).prod (chordalMeasure.restrict Y)) / (lam * b / 8) := by
  set ν := (chordalMeasure.restrict X).prod (chordalMeasure.restrict Y)
  have hmem : ∀ᵐ p ∂ν, p.1 ∈ X ∧ p.2 ∈ Y := by
    rw [show ν = (chordalMeasure.prod chordalMeasure).restrict (X ×ˢ Y) from
      Measure.prod_restrict _ _]
    exact ae_restrict_mem (hX.prod hY)
  have hF0 : 0 ≤ᵐ[ν] fun p ↦ famDensity N R p.1 - famDensity N R p.2 :=
    hmem.mono fun p hp ↦ sub_nonneg.2 (hle _ hp.1 _ hp.2)
  have hFint : Integrable (fun p : ℂ × ℂ ↦ famDensity N R p.1 - famDensity N R p.2) ν :=
    (hint.restrict.comp_fst _).sub (hint.restrict.comp_snd _)
  have h1 := mul_meas_ge_le_integral_of_nonneg hF0 hFint (lam * b / 8)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  refine hmem.mono fun p hp (hpB : density N 1 p.2 < (1 - lam) * density N 1 p.1) ↦ ?_
  exact le_density_sub hR h0 hb0 hε hlam hlam0 hlam1 (hXu _ hp.1) hpB

/-- Steps 2 and 3: the measure of `A \ Ω`, by the product coupling of `A \ Ω` and `Ω \ A`. -/
private theorem measureReal_sdiff_le (hN : N ≠ 0) (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) {σ η lam d t : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hΩσ : chordalMeasure.real Ω = σ)
    (hε : √(1 - famSup N R) ≤ η * √((1 - σ) ^ N)) (hlam : 64 * η ≤ lam) (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 4) (hd0 : 0 ≤ d)
    (ht : chordalMeasure.real {z | t < famDensity N R z} = σ)
    (hA : ∀ z, t < famDensity N R z → (1 - σ) ^ N * (1 - 13 * η) ≤ density N 1 z)
    (hAc : ∀ z, famDensity N R z ≤ t → density N 1 z ≤ (1 - σ) ^ N * (1 + 13 * η))
    (hd : (∫ z in {z | t < famDensity N R z}, famDensity N R z ∂chordalMeasure) -
      ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤ d) :
    chordalMeasure.real ({z | t < famDensity N R z} \ Ω) ≤
      8 * d / (lam * (1 - σ) ^ N) + 10 * lam / N := by
  set A := {z | t < famDensity N R z}
  set u := famDensity N R
  set b := (1 - σ) ^ N
  set T := famSup N R
  set ε := √(1 - T)
  have hb0 : 0 < b := pow_pos (by linarith [hσ.2]) N
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left (hε0.trans hε) (Real.sqrt_pos.2 hb0)
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_famDensity N R).measurable
  have hint : Integrable u chordalMeasure := integrable_famDensity hR.natDegree_le
  set M := chordalMeasure.real (A \ Ω)
  have hAΩ : chordalMeasure.real A = chordalMeasure.real Ω := ht.trans hΩσ.symm
  have hMY : chordalMeasure.real (Ω \ A) = M := measureReal_sdiff_comm hAm hΩ hAΩ
  have hM0 : 0 ≤ M := measureReal_nonneg
  set ν := (chordalMeasure.restrict (A \ Ω)).prod (chordalMeasure.restrict (Ω \ A))
  have hνX : (chordalMeasure.restrict (A \ Ω)).real univ = M := by
    rw [measureReal_restrict_apply_univ]
  have hνY : (chordalMeasure.restrict (Ω \ A)).real univ = M := by
    rw [measureReal_restrict_apply_univ, hMY]
  have hF : ∫ p, u p.1 - u p.2 ∂ν ≤ M * d :=
    (integral_prod_sdiff_sub hAm hΩ hAΩ hint).trans_le (mul_le_mul_of_nonneg_left hd hM0)
  set B := {p : ℂ × ℂ | density N 1 p.2 < (1 - lam) * density N 1 p.1}
  have hB : ν.real B ≤ M * d / (lam * b / 8) :=
    (measureReal_prod_far_le hR h0 (hAm.diff hΩ) (hΩ.diff hAm) hb0 hε hlam hlam0 hlam1
      (fun z hz ↦ hA z hz.1) (fun z hz w hw ↦ (not_lt.1 hw.2).trans (le_of_lt hz.1)) hint).trans
      (div_le_div_of_nonneg_right hF (by positivity))
  set y := lam + 13 * η
  have hBc : ν.real Bᶜ ≤ M * (5 * y / N) :=
    measureReal_prod_compl_le hN hσ (hAm.diff hΩ) (hΩ.diff hAm) hη0 hlam hlam0 hlam1
      (fun z hz ↦ hA z hz.1) fun z hz ↦ hAc z (not_lt.1 hz.2)
  have hMM : M * M ≤ M * (8 * d / (lam * b) + 10 * lam / N) := by
    have h1 : ν.real univ = M * M := by
      rw [← univ_prod_univ, measureReal_prod_prod, hνX, hνY]
    have h2 : ν.real univ ≤ ν.real B + ν.real Bᶜ := by
      rw [← union_compl_self B]
      exact measureReal_union_le _ _
    have h3 : M * d / (lam * b / 8) = M * (8 * d / (lam * b)) := by
      field_simp
    have h4 : 5 * y / N ≤ 10 * lam / N :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    rw [mul_add, ← h1, ← h3]
    exact h2.trans (add_le_add hB (hBc.trans (mul_le_mul_of_nonneg_left h4 hM0)))
  rcases hM0.eq_or_lt with h | h
  · rw [← h]
    positivity
  exact le_of_mul_le_mul_left hMM h

/-- Step 4: the measure of the symmetric difference of `Ω` and the disc. -/
private theorem measureReal_symmDiff_disc_le (hN : N ≠ 0) (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (hT : 1 / (N + 1 : ℝ) < famSup N R)
    {σ η lam d : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hΩσ : chordalMeasure.real Ω = σ) (hη : η ≤ 1 / 1000)
    (hε : √(1 - famSup N R) ≤ η * √((1 - σ) ^ N)) (hlam : 64 * η ≤ lam) (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 4) (hd0 : 0 ≤ d)
    (hd : ∀ A : Set ℂ, MeasurableSet A → chordalMeasure.real A = σ →
      (∫ z in A, famDensity N R z ∂chordalMeasure) -
        ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤ d) :
    chordalMeasure.real (Ω \ centredDisc σ) + chordalMeasure.real (centredDisc σ \ Ω) ≤
      16 * d / (lam * (1 - σ) ^ N) + 20 * lam / N + 65 * η / N := by
  obtain ⟨t, ht, hA, hAc⟩ := exists_superlevel_near_disc hN hR h0 hT hσ hη hε
  set A := {z | t < famDensity N R z}
  set D := centredDisc σ
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_famDensity N R).measurable
  have hDm : MeasurableSet D := by
    simp only [D, centredDisc_eq_discAt hσ.1.le]
    exact measurableSet_setOf_chordalDist_le _ _
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans hε)
    (Real.sqrt_pos.2 (pow_pos h1σ N))
  have hM := measureReal_sdiff_le hN hR h0 hΩ hσ hΩσ hε hlam hlam0 hlam1 hd0 ht hA hAc
    (hd A hAm ht)
  have hD (z : ℂ) : z ∈ D ↔ (1 - σ) ^ N ≤ density N 1 z := by
    have h1 : 0 ≤ 1 - chordalDist z 0 ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (chordalDist_nonneg _ _) (chordalDist_le_one _ _))
    rw [density_one_eq, pow_le_pow_iff_left₀ h1σ.le h1 hN]
    simp only [D, centredDisc, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hring : chordalMeasure.real (A \ D) + chordalMeasure.real (D \ A) ≤
      5 * (13 * η) / N := by
    rw [← measureReal_union (disjoint_sdiff_sdiff) (hDm.diff hAm)]
    refine le_trans (measureReal_mono ?_)
      (measureReal_ring_le hN hσ (y := 13 * η) (by positivity) (by linarith))
    rintro z (⟨hz, hzD⟩ | ⟨hzD, hz⟩)
    · have h1 := not_le.1 (mt (hD z).2 hzD)
      refine ⟨hA z hz, h1.le.trans (le_mul_of_one_le_right (pow_nonneg h1σ.le _) ?_)⟩
      linarith
    · refine ⟨le_trans (mul_le_of_le_one_right (pow_nonneg h1σ.le _) (by linarith))
        ((hD z).1 hzD), hAc z (not_lt.1 hz)⟩
  have hAΩ : chordalMeasure.real (Ω \ A) = chordalMeasure.real (A \ Ω) :=
    measureReal_sdiff_comm hAm hΩ (ht.trans hΩσ.symm)
  have htri (X Y Z : Set ℂ) :
      chordalMeasure.real (X \ Z) ≤ chordalMeasure.real (X \ Y) + chordalMeasure.real (Y \ Z) :=
    (measureReal_mono (sdiff_triangle X Y Z)).trans (measureReal_union_le _ _)
  have h1 := htri Ω A D
  have h2 := htri D A Ω
  have e1 : 16 * d / (lam * (1 - σ) ^ N) = 2 * (8 * d / (lam * (1 - σ) ^ N)) := by ring
  have e2 : 20 * lam / N = 2 * (10 * lam / N) := by ring
  have e3 : 65 * η / N = 5 * (13 * η) / N := by ring
  linarith

/-- The distance of `Ω` to the disc `Ω*` is at most `2`. -/
private theorem setDist_centredDisc_le_two {σ : ℝ} {Ω : Set ℂ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hΩσ : chordalMeasure.real Ω = σ) : setDist chordalMeasure Ω (centredDisc σ) ≤ 2 := by
  have h1 : chordalMeasure.real (Ω \ centredDisc σ) ≤ σ :=
    (measureReal_mono sdiff_subset).trans_eq hΩσ
  have h2 : chordalMeasure.real (centredDisc σ \ Ω) ≤ σ :=
    (measureReal_mono sdiff_subset).trans_eq (chordalMeasure_centredDisc ⟨hσ.1.le, hσ.2.le⟩)
  rw [setDist, hΩσ, div_le_iff₀ hσ.1]
  linarith

/-- If `√(1 - T)` is small, then `T > 1 / (N + 1)`. -/
private theorem one_div_lt_of_sqrt_le {T : ℝ} (hN : N ≠ 0) (h : √(1 - T) ≤ 1 / 1000) :
    1 / (N + 1 : ℝ) < T := by
  rw [Real.sqrt_le_left (by norm_num)] at h
  have h2 : 1 / (N + 1 : ℝ) ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    linarith
  linarith

/-- A number that is at most `c λ / M` for all small `λ > 0` is not positive. -/
private theorem le_zero_of_forall_le_div {X c M : ℝ}
    (h : ∀ lam ∈ Ioo (0 : ℝ) (1 / 4), X ≤ c * lam / M) : X ≤ 0 := by
  have hlim : Tendsto (fun lam : ℝ ↦ c * lam / M) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun lam : ℝ ↦ c * lam / M).tendsto' _ _ (by simp))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with lam hl
  exact h lam hl

/-- Step 4 with `ε² = 1 - T = η² (1 - σ)^N` and a deficit `δ`. -/
private theorem measureReal_symmDiff_disc_le_of_deficit (hN : N ≠ 0) (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (hT : 1 / (N + 1 : ℝ) < famSup N R)
    {σ η lam δ : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hΩσ : chordalMeasure.real Ω = σ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (hε : √(1 - famSup N R) ≤ η * √((1 - σ) ^ N)) (hlam : 64 * η ≤ lam) (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 4) (hδ : 0 ≤ δ)
    (hd : ∀ A : Set ℂ, MeasurableSet A → chordalMeasure.real A = σ →
      (∫ z in A, famDensity N R z ∂chordalMeasure) -
        ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤ δ / (N + 1)) :
    chordalMeasure.real (Ω \ centredDisc σ) + chordalMeasure.real (centredDisc σ \ Ω) ≤
      (16 * δ / (lam * (1 - σ) ^ N) + 40 * lam + 130 * η) / (N + 1) := by
  have h := measureReal_symmDiff_disc_le hN hR h0 hT hΩ hσ hΩσ hη hε hlam hlam0 hlam1
    (by positivity) hd
  have hNN : (N : ℝ) + 1 ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    linarith
  have hinv (x : ℝ) (hx : 0 ≤ x) : x / N ≤ 2 * x / (N + 1) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hNN hx]
  refine h.trans ?_
  have h1 := hinv (20 * lam) (by positivity)
  have h2 := hinv (65 * η) (by positivity)
  have h3 : 16 * (δ / (N + 1)) / (lam * (1 - σ) ^ N) =
      16 * δ / (lam * (1 - σ) ^ N) / (N + 1) := by ring
  rw [h3, add_div, add_div]
  exact add_le_add (add_le_add le_rfl (h1.trans_eq (by ring))) (h2.trans_eq (by ring))

/-- `η = √(1 - T) / √b ≤ √C₁ √K √δ / √b`, if `1 - T ≤ C₁ K δ`. -/
private theorem sqrt_div_le {x C₁ K δ q : ℝ} (hq : 0 < q) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K)
    (h : x ≤ C₁ * K * δ) : √x / q ≤ √C₁ * (√K / q * √δ) := by
  have h1 : √x ≤ √C₁ * √K * √δ := (Real.sqrt_le_sqrt h).trans_eq (by
    rw [Real.sqrt_mul (mul_nonneg hC₁ hK), Real.sqrt_mul hC₁])
  rw [div_le_iff₀ hq]
  refine h1.trans_eq ?_
  field_simp

/-- The choice `λ = C r √δ` in the bound of Step 4, `C = 64 c + 1`. -/
private theorem le_of_forall_lam {X M b δ K e η c C r : ℝ} (hM : 0 < M) (hb : 0 < b)
    (he0 : 0 ≤ e) (he : e ^ 2 = δ) (hK1 : 1 ≤ K) (hr : 0 < r) (hrK : r ≤ K) (hrb : 1 ≤ r * b)
    (hc : 0 ≤ c) (hC : C = 64 * c + 1) (hη0 : 0 ≤ η) (hη : η ≤ c * (r * e))
    (hsm : C * (K * e) ≤ 1 / 4000)
    (key : ∀ lam, 64 * η ≤ lam → 0 < lam → lam < 1 / 4 →
      X ≤ (16 * δ / (lam * b) + 40 * lam + 130 * η) / M) :
    X ≤ (16 + 170 * C) * (K * e) / M := by
  have hC1 : 1 ≤ C := by linarith
  have hKe : r * e ≤ K * e := mul_le_mul_of_nonneg_right hrK he0
  rcases he0.eq_or_lt with he' | he'
  · have hη' : η = 0 := le_antisymm (by simpa [← he'] using hη) hη0
    have hδ : δ = 0 := by rw [← he, ← he', zero_pow two_ne_zero]
    rw [← he', mul_zero, mul_zero, zero_div]
    refine le_zero_of_forall_le_div (c := 40) (M := M) fun lam hl ↦ ?_
    have h := key lam (by rw [hη']; linarith [hl.1]) hl.1 hl.2
    simpa only [hδ, hη', mul_zero, zero_div, zero_add, add_zero] using h
  set lam := C * (r * e) with hlam
  have hl0 : 0 < lam := by positivity
  have hlK : lam ≤ C * (K * e) := mul_le_mul_of_nonneg_left hKe (by positivity)
  have h64 : 64 * η ≤ lam := by
    have : 64 * η ≤ 64 * c * (r * e) := by rw [mul_assoc]; gcongr
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine (key lam h64 hl0 (by linarith)).trans (div_le_div_of_nonneg_right ?_ hM.le)
  have h1 : 16 * δ / (lam * b) ≤ 16 * (K * e) := by
    have h2 : 16 * δ / (lam * b) = 16 * e / (C * (r * b)) := by
      rw [hlam, ← he]
      field_simp
    rw [h2]
    refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hC1 hrb)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he0 hK1) (by norm_num)
  have : η ≤ C * (K * e) := hη.trans (mul_le_mul (by linarith) hKe (by positivity) (by positivity))
  linarith

/-- Proposition 1.1 when `K √δ` is small, `K = (1 - σ)^(-(N+1))`. -/
private theorem setDist_le_of_small (hN : N ≠ 0) (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) {σ δ C₁ C₃ : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hΩσ : chordalMeasure.real Ω = σ) (hδ : 0 ≤ δ) (hC₁ : 0 < C₁)
    (hC₃ : C₃ = 64 * √C₁ + 1) (hT : 1 - famSup N R ≤ C₁ * ((1 - σ) ^ (N + 1))⁻¹ * δ)
    (hsmall : ((1 - σ) ^ (N + 1))⁻¹ * √δ < 1 / (4000 * C₃))
    (hd : ∀ A : Set ℂ, MeasurableSet A → chordalMeasure.real A = σ →
      (∫ z in A, famDensity N R z ∂chordalMeasure) -
        ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤ δ / (N + 1)) :
    chordalMeasure.real (Ω \ centredDisc σ) + chordalMeasure.real (centredDisc σ \ Ω) ≤
      (16 + 170 * C₃) * (((1 - σ) ^ (N + 1))⁻¹ * √δ) / (N + 1) := by
  set K := ((1 - σ) ^ (N + 1))⁻¹ with hK
  set b := (1 - σ) ^ N with hb
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  have h1σ' : 1 - σ ≤ 1 := by linarith [hσ.1]
  have hb0 : 0 < b := pow_pos h1σ N
  have hK1 : 1 ≤ K := (one_le_inv₀ (pow_pos h1σ _)).2 (pow_le_one₀ h1σ.le h1σ')
  have hKb : 1 ≤ K * b := by
    have : K * b = (1 - σ)⁻¹ := by
      rw [hK, hb, pow_succ, mul_inv, mul_right_comm, inv_mul_cancel₀ hb0.ne', one_mul]
    rw [this]
    exact (one_le_inv₀ h1σ).2 h1σ'
  set k := √K
  set q := √b
  set e := √δ
  have hk0 : 0 < k := Real.sqrt_pos.2 (zero_lt_one.trans_le hK1)
  have hq0 : 0 < q := Real.sqrt_pos.2 hb0
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hkq : 1 ≤ k * q := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.one_le_sqrt.2 hKb
  have hk2 : k ^ 2 = K := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = b := Real.sq_sqrt hb0.le
  have he2 : e ^ 2 = δ := Real.sq_sqrt hδ
  have hsC : 0 < √C₁ := Real.sqrt_pos.2 hC₁
  have hC30 : 1 ≤ C₃ := by linarith
  have hqk : k / q ≤ K := by
    rw [div_le_iff₀ hq0, ← hk2]
    nlinarith [mul_le_mul_of_nonneg_left hkq hk0.le]
  set η := √(1 - famSup N R) / q with hη
  have hη0 : 0 ≤ η := by positivity
  have hηe : η ≤ √C₁ * (k / q * e) := sqrt_div_le hq0 hC₁.le (by positivity) hT
  have hKe : k / q * e ≤ K * e := mul_le_mul_of_nonneg_right hqk he0
  have hsm : C₃ * (K * e) ≤ 1 / 4000 := by
    rw [lt_div_iff₀ (by positivity)] at hsmall
    linarith
  have hsCC : √C₁ ≤ C₃ := by linarith
  have hη1 : η ≤ 1 / 1000 :=
    (hηe.trans (mul_le_mul hsCC hKe (by positivity) (by positivity))).trans
      (hsm.trans (by norm_num))
  have hεη : √(1 - famSup N R) ≤ η * q := by rw [hη, div_mul_cancel₀ _ hq0.ne']
  have hT' : 1 / (N + 1 : ℝ) < famSup N R := one_div_lt_of_sqrt_le hN
    (hεη.trans ((mul_le_mul hη1 (Real.sqrt_le_one.2 (pow_le_one₀ h1σ.le h1σ')) hq0.le
      (by norm_num)).trans_eq (mul_one _)))
  have hrb : 1 ≤ k / q * b := by
    rw [← hq2, div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ hq0.ne']
    exact hkq
  exact le_of_forall_lam (M := N + 1) (b := b) (δ := δ) (c := √C₁) (r := k / q) (by positivity)
    hb0 he0 he2 hK1 (div_pos hk0 hq0) hqk hrb hsC.le hC₃ hη0 hηe hsm fun lam h64 hl0 hl1 ↦
      measureReal_symmDiff_disc_le_of_deficit hN hR h0 hT' hΩ hσ hΩσ hη0 hη1 hεη h64 hl0 hl1
        hδ hd

/-- Among the sets of measure `σ`, the integral of `u` exceeds the one over `Ω` by at most
`δ / (N + 1)`, where `δ` is the deficit of `Ω`. -/
private theorem setIntegral_sub_le_famDeficit (hR : IsNormalizedFamily N R) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) {Ω : Set ℂ} (hΩσ : chordalMeasure.real Ω = σ)
    (hpos : 0 < chordalMeasure Ω) {A : Set ℂ} (hA : chordalMeasure.real A = σ) :
    (∫ z in A, famDensity N R z ∂chordalMeasure) -
      ∫ z in Ω, famDensity N R z ∂chordalMeasure ≤ famDeficit N R Ω / (N + 1) := by
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  have hδ := hR.famDeficit_nonneg hpos
  have hden : 0 < 1 - (1 - σ) ^ (N + 1) :=
    sub_pos.2 (pow_lt_one₀ h1σ.le (by linarith [hσ.1]) (Nat.succ_ne_zero _))
  have hΩint : ∫ z in Ω, famDensity N R z ∂chordalMeasure =
      (1 - (1 - σ) ^ (N + 1)) * (1 - famDeficit N R Ω) / (N + 1) := by
    rw [famDeficit, hΩσ]
    field_simp
    ring
  have hApos : 0 < chordalMeasure A := by
    refine pos_iff_ne_zero.2 fun h ↦ hσ.1.ne ?_
    rw [← hA, measureReal_def, h, ENNReal.toReal_zero]
  have h := hR.famDeficit_nonneg hApos
  rw [famDeficit, hA, sub_nonneg, div_le_one hden, mul_comm] at h
  rw [← le_div_iff₀ (by positivity)] at h
  rw [hΩint]
  refine (sub_le_sub_right h _).trans ?_
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_nonneg (pow_nonneg h1σ.le (N + 1)) hδ]

/-- Proposition 1.1 if the supremum of `u` is attained at `0`. -/
private theorem exists_setDist_le : ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ),
    N ≠ 0 → IsNormalizedFamily N R → famDensity N R 0 = famSup N R → MeasurableSet Ω →
      0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
        setDist chordalMeasure Ω (centredDisc (chordalMeasure.real Ω)) ≤
          C * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ *
            (1 + 1 / ((N + 1) * chordalMeasure.real Ω)) * √(famDeficit N R Ω) := by
  obtain ⟨C₁, hC₁, hstab⟩ := exists_one_sub_famSup_le
  set C₃ := 64 * √C₁ + 1 with hC₃
  refine ⟨8000 * C₃ + 16 + 170 * C₃, by positivity, fun N k R Ω hN hR h0 hΩ hpos hlt1 ↦ ?_⟩
  set σ := chordalMeasure.real Ω with hσdef
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _), ?_⟩
    have := (ENNReal.toReal_lt_toReal (measure_ne_top chordalMeasure Ω) ENNReal.one_ne_top).2 hlt1
    simpa [hσdef, measureReal_def] using this
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  set δ := famDeficit N R Ω
  have hδ : 0 ≤ δ := hR.famDeficit_nonneg hpos
  set K := ((1 - σ) ^ (N + 1))⁻¹
  have hK0 : 0 < K := inv_pos.2 (pow_pos h1σ _)
  set F := 1 + 1 / ((N + 1) * σ)
  have hF1 : 1 ≤ F := le_add_of_nonneg_right
    (div_nonneg zero_le_one (mul_nonneg (by positivity) hσ.1.le))
  have hKe : 0 ≤ K * √δ := by positivity
  have hfinal (c : ℝ) (hcC : c ≤ 8000 * C₃ + 16 + 170 * C₃) :
      c * (K * √δ) * F ≤ (8000 * C₃ + 16 + 170 * C₃) * K * F * √δ := by
    have h := mul_le_mul_of_nonneg_right hcC (mul_nonneg hKe (zero_le_one.trans hF1))
    linear_combination h
  have hC30 : 0 < C₃ := by positivity
  rcases lt_or_ge (K * √δ) (1 / (4000 * C₃)) with hsmall | hbig
  swap
  · refine (setDist_centredDisc_le_two hσ rfl).trans
      (le_trans ?_ (hfinal (8000 * C₃) (by linarith)))
    have h1 : 2 ≤ 8000 * C₃ * (K * √δ) := by
      rw [div_le_iff₀ (by positivity)] at hbig
      linarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) hF1)
  have h := setDist_le_of_small hN hR h0 hΩ hσ rfl hδ hC₁ hC₃
    (hstab N k R Ω hN hR hpos hlt1) hsmall
    fun A _ hA ↦ setIntegral_sub_le_famDeficit hR hσ rfl hpos hA
  refine le_trans ?_ (hfinal (16 + 170 * C₃) (by linarith))
  rw [setDist, ← hσdef, div_le_iff₀ hσ.1]
  refine h.trans ?_
  have h2 : (16 + 170 * C₃) * (K * √δ) / (N + 1) =
      (16 + 170 * C₃) * (K * √δ) * (1 / ((N + 1) * σ)) * σ := by
    have := hσ.1.ne'
    field_simp
  rw [h2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hσ.1.le
  exact le_add_of_nonneg_left zero_le_one

/-- **Proposition 1.1** for normalized families, in a stronger form: the factor `1 / m(Ω)` of the
paper is replaced by `1 + 1 / ((N + 1) m(Ω))`. The limit `N → ∞` (Corollary 4.1) needs it. -/
theorem exists_asymmetry_le : ∃ C > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]) (Ω : Set ℂ), N ≠ 0 →
    IsNormalizedFamily N R → MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      asymmetry Ω ≤ C * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ *
        (1 + 1 / ((N + 1) * chordalMeasure.real Ω)) * √(famDeficit N R Ω) := by
  obtain ⟨C, hC, h⟩ := exists_setDist_le
  refine ⟨C, hC, fun N k R Ω hN hR hΩ hpos hlt1 ↦ ?_⟩
  obtain ⟨a, b, hab, h0⟩ := hR.exists_normalForm
  have hmp := measurePreserving_chordalRotation hab
  set Ω' := chordalRotation a b ⁻¹' Ω
  have hΩ'm : MeasurableSet Ω' := hmp.measurable hΩ
  have hm : chordalMeasure Ω' = chordalMeasure Ω := hmp.measure_preimage hΩ.nullMeasurableSet
  have hmr : chordalMeasure.real Ω' = chordalMeasure.real Ω := congrArg ENNReal.toReal hm
  have hae := famDensity_rotate (N := N) (R := R) hab hR.natDegree_le
  have hint : ∫ z in Ω', famDensity N (fun j ↦ rotatePolynomial a b N (R j)) z ∂chordalMeasure =
      ∫ z in Ω, famDensity N R z ∂chordalMeasure := by
    rw [integral_congr_ae (ae_restrict_of_ae hae), ← integral_indicator hΩ'm,
      ← integral_indicator hΩ]
    have hf : AEStronglyMeasurable (Ω.indicator (famDensity N R))
        (chordalMeasure.map (chordalRotation a b)) :=
      ((continuous_famDensity N R).measurable.indicator hΩ).aestronglyMeasurable
    conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf]
    rfl
  have hdef : famDeficit N (fun j ↦ rotatePolynomial a b N (R j)) Ω' = famDeficit N R Ω := by
    rw [famDeficit, famDeficit, hint, hmr]
  have h1 := h N k _ Ω' hN (hR.rotate hab)
    (h0.trans (famSup_rotate hab hR.natDegree_le).symm) hΩ'm (hm ▸ hpos) (hm ▸ hlt1)
  rw [hmr, hdef] at h1
  exact (asymmetry_le_of_rotation hΩ hab).trans h1

end ConcStab
