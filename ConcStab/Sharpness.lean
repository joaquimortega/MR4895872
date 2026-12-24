/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Main
import ConcStab.Basic
import ConcStab.AsymmetryDiscs

/-!
# Sharpness (Section 5)

Proposition 5.1 and the optimality of the exponents. The paper deduces the optimality in Theorem 1.1
and Proposition 1.1 from the results in the Fock space of [GGRT24]; here there are direct examples.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- The function `x log x` of the Wehrl entropy `S_N`. -/
noncomputable def xlogx (x : ℝ) : ℝ := x * Real.log x

/-- `x log x` is an entropy function. -/
theorem isEntropyFunction_xlogx : IsEntropyFunction xlogx := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.convexOn_mul_log.subset Icc_subset_Ici_self (convex_Icc _ _)
  · exact Real.continuous_mul_log.continuousOn
  · simp [xlogx]
  · rintro ⟨c, hc⟩
    have h1 := hc 1 (by norm_num)
    have h2 := hc (1 / 2) (by norm_num)
    simp only [xlogx, Real.log_one, mul_zero, mul_one] at h1
    rw [← h1, zero_mul, xlogx, mul_eq_zero, Real.log_eq_zero] at h2
    norm_num at h2

/-! ### Integrals of radial functions and rotations -/

private lemma chordalDist_zero_sq (z : ℂ) : chordalDist z 0 ^ 2 = 1 - (1 + ‖z‖ ^ 2)⁻¹ := by
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [chordalDist, div_pow, mul_pow, Real.sq_sqrt hz.le, Real.sq_sqrt (by positivity),
    sub_zero, norm_zero]
  field_simp
  ring

/-- `∫ φ(|z|² / (1 + |z|²)) dm = ∫_0^1 φ`. -/
private lemma integral_radial {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t)
    {F : ℂ → ℝ} (hF : ∀ z, F z = φ (1 - (1 + ‖z‖ ^ 2)⁻¹)) :
    ∫ z, F z ∂chordalMeasure = ∫ t in (0 : ℝ)..1, φ t := by
  rw [← integral_comp_chordalDist_sq hφ h0 0]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [hF, chordalDist_zero_sq])

private lemma integral_chordalMeasure (F : ℂ → ℝ) :
    ∫ z, F z ∂chordalMeasure = ∫ z, 1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2) * F z := by
  rw [chordalMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

private lemma integral_comp_I_mul (F : ℂ → ℝ) :
    ∫ z, F (Complex.I * z) ∂chordalMeasure = ∫ z, F z ∂chordalMeasure := by
  set a : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have h := (rotation a).measurePreserving.integral_comp
    (rotation a).toHomeomorph.measurableEmbedding
    (fun z ↦ 1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2) * F z)
  rw [integral_chordalMeasure, integral_chordalMeasure, ← h]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have e : rotation a z = Complex.I * z := rfl
  dsimp only
  rw [e, norm_mul, Complex.norm_I, one_mul]

/-- The mean of `F` over the four rotations by the powers of `i`. -/
private lemma integrable_of_norm_le {F : ℂ → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ z, ‖F z‖ ≤ B) : Integrable F chordalMeasure :=
  (integrable_const B).mono' hF.aestronglyMeasurable (ae_of_all _ hB)

private noncomputable def mean4 (F : ℂ → ℝ) (z : ℂ) : ℝ :=
  (F z + F (Complex.I * z) + F (Complex.I * (Complex.I * z)) +
    F (Complex.I * (Complex.I * (Complex.I * z)))) / 4

private lemma integral_mean4 {F : ℂ → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B) :
    ∫ z, mean4 F z ∂chordalMeasure = ∫ z, F z ∂chordalMeasure := by
  have h1 : Integrable F chordalMeasure := integrable_of_norm_le hF hB
  have h2 : Integrable (fun z ↦ F (Complex.I * z)) chordalMeasure :=
    integrable_of_norm_le (by fun_prop) fun z ↦ hB _
  have h3 : Integrable (fun z ↦ F (Complex.I * (Complex.I * z))) chordalMeasure :=
    integrable_of_norm_le (by fun_prop) fun z ↦ hB _
  have h4 : Integrable (fun z ↦ F (Complex.I * (Complex.I * (Complex.I * z)))) chordalMeasure :=
    integrable_of_norm_le (by fun_prop) fun z ↦ hB _
  unfold mean4
  rw [integral_div, integral_add ((h1.fun_add h2).fun_add h3) h4, integral_add (h1.fun_add h2) h3,
    integral_add h1 h2, integral_comp_I_mul (fun z ↦ F (Complex.I * (Complex.I * z))),
    integral_comp_I_mul (fun z ↦ F (Complex.I * z)), integral_comp_I_mul F]
  ring

/-! ### One variable -/

private lemma integral_pow_mul_log {n : ℕ} (hn : n ≠ 0) :
    ∫ y in (0 : ℝ)..1, y ^ n * Real.log y = -(1 / (n + 1) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hc (m : ℕ) : Continuous fun y : ℝ ↦ y ^ (m + 1) * Real.log y := by
    simp only [pow_succ, mul_assoc]
    exact (continuous_pow m).mul Real.continuous_mul_log
  set F : ℝ → ℝ := fun y ↦ y ^ (k + 1 + 1) * Real.log y / (k + 2) -
    y ^ (k + 2) / (k + 2) ^ 2
  have hF : Continuous F := ((hc (k + 1)).div_const _).sub ((continuous_pow _).div_const _)
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (y ^ (k + 1) * Real.log y) y := by
    intro y hy
    have h := (((hasDerivAt_pow (k + 1 + 1) y).mul (Real.hasDerivAt_log hy.1.ne')).div_const
      ((k : ℝ) + 2)).sub ((hasDerivAt_pow (k + 2) y).div_const (((k : ℝ) + 2) ^ 2))
    refine h.congr_deriv ?_
    have : y ≠ 0 := hy.1.ne'
    have : (k : ℝ) + 2 ≠ 0 := by positivity
    simp only [show k + 2 - 1 = k + 1 by omega]
    push_cast
    field_simp
    ring
  rw [Nat.succ_eq_add_one, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hF.continuousOn hd ((hc k).intervalIntegrable _ _)]
  have : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [F, one_pow, Real.log_one, mul_zero, zero_div, zero_sub, zero_pow (Nat.succ_ne_zero _),
    zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
  ring

private lemma continuous_pow_mul_log {n : ℕ} (hn : n ≠ 0) :
    Continuous fun y : ℝ ↦ y ^ n * Real.log y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Nat.succ_eq_add_one, pow_succ, mul_assoc]
  exact (continuous_pow k).mul Real.continuous_mul_log

private lemma taylor_le_mul_log {a : ℝ} (ha : -1 ≤ a) :
    a + a ^ 2 / 2 - a ^ 3 / 6 ≤ (1 + a) * Real.log (1 + a) := by
  set f : ℝ → ℝ := fun a ↦ (1 + a) * Real.log (1 + a) - a - a ^ 2 / 2 + a ^ 3 / 6
  set g : ℝ → ℝ := fun a ↦ Real.log (1 + a) - a + a ^ 2 / 2
  have hfc : Continuous f :=
    (((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      continuous_id).sub (by fun_prop)).add (by fun_prop)
  have hg (x : ℝ) (hx : -1 < x) : HasDerivAt g (x ^ 2 / (1 + x)) x := by
    have h1 : 1 + x ≠ 0 := by linarith
    have h := ((((hasDerivAt_id x).const_add 1).log h1).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hf (x : ℝ) (hx : -1 < x) : HasDerivAt f (g x) x := by
    have h1 : 1 + x ≠ 0 := by linarith
    have h0 := (hasDerivAt_id x).const_add 1
    have h := (((h0.mul (h0.log h1)).sub (hasDerivAt_id x)).sub
      ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6)
    refine h.congr_deriv ?_
    simp only [id, g]
    field_simp
    ring
  have hgm : MonotoneOn g (Ioi (-1)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ x ^ 2 / (1 + x)) (convex_Ioi _)
      (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have : -1 < x := interior_subset hx
    exact div_nonneg (sq_nonneg _) (by linarith)
  have g0 : g 0 = 0 := by simp [g]
  have f0 : f 0 = 0 := by simp [f]
  have key : 0 ≤ f a := by
    rcases le_total 0 a with h | h
    · have hm : MonotoneOn f (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _) hfc.continuousOn
          (fun x hx ↦ ?_) fun x hx ↦ ?_
        all_goals
          rw [interior_Ici, mem_Ioi] at hx
          have hx1 : -1 < x := by linarith
        · exact (hf x hx1).hasDerivWithinAt
        · exact g0.symm.trans_le (hgm (show (-1 : ℝ) < 0 by norm_num) hx1 hx.le)
      exact f0.symm.trans_le (hm self_mem_Ici h h)
    · have hm : AntitoneOn f (Icc (-1) 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _) hfc.continuousOn
          (fun x hx ↦ ?_) fun x hx ↦ ?_
        all_goals rw [interior_Icc] at hx
        · exact (hf x hx.1).hasDerivWithinAt
        · exact (hgm hx.1 (show (-1 : ℝ) < 0 by norm_num) hx.2.le).trans_eq g0
      exact f0.symm.trans_le (hm ⟨ha, h⟩ (right_mem_Icc.2 (by norm_num)) h)
  simp only [f] at key
  linarith

private lemma mul_log_ge_tangent {t t₀ : ℝ} (ht : 0 ≤ t) (h0 : 0 < t₀) :
    t₀ * Real.log t₀ + (Real.log t₀ + 1) * (t - t₀) ≤ t * Real.log t := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [zero_mul]
    nlinarith
  have h := Real.log_le_sub_one_of_pos (div_pos h0 ht')
  rw [Real.log_div h0.ne' ht'.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ht
  have e : t * (t₀ / t - 1) = t₀ - t := by field_simp
  nlinarith

/-- The mean of `|1 + w|² log |1 + w|²` over `w, iw, -w, -iw` is at least `2|w|² - |w|⁴`. -/
private lemma le_mean4_mul_log (w : ℂ) :
    2 * ‖w‖ ^ 2 - (‖w‖ ^ 2) ^ 2 ≤ mean4 (fun v ↦ xlogx (‖1 + v‖ ^ 2)) w := by
  have hn (v : ℂ) : ‖1 + v‖ ^ 2 = 1 + 2 * v.re + ‖v‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im]
    ring
  set x := w.re
  set y := w.im
  set r := ‖w‖ ^ 2 with hr
  have hxy : x ^ 2 + y ^ 2 = r := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have h1 : ‖1 + w‖ ^ 2 = 1 + (r + 2 * x) := by rw [hn]; ring
  have h2 : ‖1 + Complex.I * w‖ ^ 2 = 1 + (r - 2 * y) := by
    rw [hn, norm_mul, Complex.norm_I, one_mul, Complex.I_mul_re]
    ring
  have h3 : ‖1 + Complex.I * (Complex.I * w)‖ ^ 2 = 1 + (r - 2 * x) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, hn, norm_neg, Complex.neg_re]
    ring
  have h4 : ‖1 + Complex.I * (Complex.I * (Complex.I * w))‖ ^ 2 = 1 + (r + 2 * y) := by
    rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_one_mul, hn, norm_neg,
      norm_mul, Complex.norm_I, one_mul, Complex.neg_re, Complex.I_mul_re]
    ring
  have hr0 : 0 ≤ r := by positivity
  have p1 : 0 ≤ 1 + (r + 2 * x) := h1 ▸ sq_nonneg _
  have p2 : 0 ≤ 1 + (r - 2 * y) := h2 ▸ sq_nonneg _
  have p3 : 0 ≤ 1 + (r - 2 * x) := h3 ▸ sq_nonneg _
  have p4 : 0 ≤ 1 + (r + 2 * y) := h4 ▸ sq_nonneg _
  simp only [mean4, xlogx, h1, h2, h3, h4]
  rcases le_total r 1 with hr1 | hr1
  · have t1 := taylor_le_mul_log (a := r + 2 * x) (by linarith)
    have t2 := taylor_le_mul_log (a := r - 2 * y) (by linarith)
    have t3 := taylor_le_mul_log (a := r - 2 * x) (by linarith)
    have t4 := taylor_le_mul_log (a := r + 2 * y) (by linarith)
    have hsum : (r + 2 * x + (r + 2 * x) ^ 2 / 2 - (r + 2 * x) ^ 3 / 6) +
        (r - 2 * y + (r - 2 * y) ^ 2 / 2 - (r - 2 * y) ^ 3 / 6) +
        (r - 2 * x + (r - 2 * x) ^ 2 / 2 - (r - 2 * x) ^ 3 / 6) +
        (r + 2 * y + (r + 2 * y) ^ 2 / 2 - (r + 2 * y) ^ 3 / 6) =
        4 * (2 * r - r ^ 2 / 2 - r ^ 3 / 6) := by
      rw [show r = x ^ 2 + y ^ 2 from hxy.symm]
      ring
    have : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
    have := sq_nonneg r
    linarith
  · have h0 : 0 < 1 + r := by linarith
    have t1 := mul_log_ge_tangent p1 h0
    have t2 := mul_log_ge_tangent p2 h0
    have t3 := mul_log_ge_tangent p3 h0
    have t4 := mul_log_ge_tangent p4 h0
    have hmain : 2 * r - r ^ 2 ≤ (1 + r) * Real.log (1 + r) := by
      rcases le_total r 2 with h | h
      · refine le_trans ?_ (taylor_le_mul_log (by linarith))
        have : 0 ≤ r * (-1 + 3 / 2 * r - r ^ 2 / 6) := mul_nonneg hr0 (by nlinarith)
        nlinarith
      · have := Real.log_nonneg (show 1 ≤ 1 + r by linarith)
        have : 0 ≤ (1 + r) * Real.log (1 + r) := mul_nonneg h0.le this
        nlinarith
    linarith

private lemma mean4_norm_sq (w : ℂ) :
    mean4 (fun v ↦ ‖1 + v‖ ^ 2) w = 1 + ‖w‖ ^ 2 := by
  simp only [mean4, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-! ### The example of Proposition 5.1 -/

private lemma polyNorm_one (N : ℕ) : polyNorm N 1 = 1 := by
  have h : normKernel N 0 = 1 := by simp [normKernel, reprKernel]
  rw [← h, polyNorm_normKernel]

private lemma one_add_le_pow {N : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    1 + N * y + (N.choose 2 : ℝ) * y ^ 2 ≤ (1 + y) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + y by linarith)
    rw [← pow_succ] at h
    refine le_trans ?_ h
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    have : 0 ≤ (n.choose 2 : ℝ) * y ^ 3 := by positivity
    nlinarith

private lemma sq_one_add_le {e s q : ℝ} (hq : 0 ≤ q) (he : q ^ 2 = e) (h1 : e ≤ 1) :
    (1 + q * s) ^ 2 ≤ (1 + e) * (1 - e ^ 2 / 256) * (1 + s ^ 2 + (s ^ 2) ^ 2 / 4) := by
  have he0 : 0 ≤ e := he ▸ sq_nonneg _
  set X := s ^ 2 with hX
  have hX0 : 0 ≤ X := sq_nonneg _
  have hid : (1 + e) * (1 + X) - (1 + q * s) ^ 2 = (s - q) ^ 2 := by
    rw [hX, ← he]; ring
  have key : e ^ 2 / 256 * (1 + e) * (1 + X + X ^ 2 / 4) ≤ (s - q) ^ 2 + (1 + e) * X ^ 2 / 4 := by
    rcases le_or_gt (e / 4) X with h | h
    · have a1 : e ^ 2 ≤ 16 * X ^ 2 := by nlinarith
      have a2 : e ^ 2 * X ≤ 4 * X ^ 2 := by
        have : e * (e * X) ≤ e * X := mul_le_of_le_one_left (mul_nonneg he0 hX0) h1
        nlinarith [mul_le_mul_of_nonneg_right (show e ≤ 4 * X by linarith) hX0]
      have a3 : e ^ 2 * X ^ 2 ≤ X ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ he0 h1)
      have a4 : e ^ 2 / 256 * (1 + X + X ^ 2 / 4) ≤ X ^ 2 / 4 := by nlinarith
      have := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 1 + e by linarith)
      nlinarith [sq_nonneg (s - q)]
    · have hsq : s < q / 2 := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [← hX, div_pow, he]
        linarith
      have b1 : e / 4 ≤ (s - q) ^ 2 := by
        have := pow_le_pow_left₀ (show 0 ≤ q / 2 by positivity) (show q / 2 ≤ q - s by linarith) 2
        rw [div_pow, he] at this
        nlinarith
      have : X ≤ 1 / 4 := by linarith
      have b2 : 1 + X + X ^ 2 / 4 ≤ 2 := by nlinarith
      have b3 : e ^ 2 ≤ e := pow_le_of_le_one he0 h1 two_ne_zero
      have b4 : e ^ 2 / 256 * (1 + e) ≤ e / 128 := by nlinarith
      have b5 := mul_le_mul b4 b2 (by positivity) (by positivity)
      have : 0 ≤ (1 + e) * X ^ 2 / 4 := by positivity
      linarith
  nlinarith

private noncomputable def linP (N : ℕ) (ε : ℝ) : ℂ[X] :=
  C ((√(1 + ε ^ 2 / N) : ℝ) : ℂ)⁻¹ * (1 + C (ε : ℂ) * X)

private lemma density_linP (N : ℕ) (ε : ℝ) (z : ℂ) :
    density N (linP N ε) z =
      ‖1 + (ε : ℂ) * z‖ ^ 2 / ((1 + ε ^ 2 / N) * (1 + ‖z‖ ^ 2) ^ N) := by
  rw [density, linP, eval_mul, eval_C, eval_add, eval_one, eval_mul, eval_C, eval_X, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

private lemma natDegree_linP_le {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) : (linP N ε).natDegree ≤ N := by
  refine (natDegree_C_mul_le _ _).trans (le_trans ?_ hN)
  rw [add_comm, ← C_1]
  exact natDegree_linear_le

private lemma polyNorm_linP {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) : polyNorm N (linP N ε) = 1 := by
  have hc : 0 < 1 + ε ^ 2 / N := by positivity
  have h : polyNorm N (linP N ε) ^ 2 = 1 := by
    rw [polyNorm_sq_eq_sum (natDegree_linP_le hN ε),
      ← Finset.sum_subset (Finset.range_mono (show 2 ≤ N + 1 by omega))]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [linP, coeff_C_mul, coeff_add, coeff_one, coeff_X, ite_true, mul_zero, add_zero,
        one_ne_zero, ite_false, zero_add, mul_one, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one, div_one, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hc.le]
      field_simp
    · intro n _ hn
      rw [Finset.mem_range, not_lt] at hn
      have : (linP N ε).coeff n = 0 := by
        have h0 : n ≠ 0 := by omega
        have h1' : 1 ≠ n := by omega
        simp [linP, coeff_one, coeff_X, h0, h1']
      simp [this]
  rw [← Real.sqrt_sq (show 0 ≤ polyNorm N (linP N ε) from Real.sqrt_nonneg _), h, Real.sqrt_one]

private lemma le_kernelDist_linP {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    1 / 16 / N * ε ^ 2 ≤ kernelDist N (linP N ε) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set e := ε ^ 2 / N with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hN0]
    nlinarith
  have hsup : supDensity N (linP N ε) ≤ 1 - e ^ 2 / 256 := by
    refine ciSup_le fun z ↦ ?_
    rw [density_linP, ← he, div_le_iff₀ (by positivity)]
    set r := ‖z‖
    have : 0 ≤ r := norm_nonneg _
    have htri : ‖1 + (ε : ℂ) * z‖ ≤ 1 + √e * (√N * r) := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, he,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h0.le, ← mul_assoc,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 hN0).ne']
    have hcl := sq_one_add_le (e := e) (s := √N * r) (q := √e)
      (Real.sqrt_nonneg _) (Real.sq_sqrt he0) he1
    rw [mul_pow, Real.sq_sqrt hN0.le] at hcl
    have hbin : 1 + N * r ^ 2 + (N * r ^ 2) ^ 2 / 4 ≤ (1 + r ^ 2) ^ N := by
      refine le_trans ?_ (one_add_le_pow (sq_nonneg r))
      rw [Nat.cast_choose_two]
      have : 0 ≤ (N : ℝ) * (N - 2) * (r ^ 2) ^ 2 :=
        mul_nonneg (mul_nonneg hN0.le (by linarith)) (sq_nonneg _)
      nlinarith
    have hpos : 0 ≤ (1 + e) * (1 - e ^ 2 / 256) := by
      have : e ^ 2 ≤ 1 := pow_le_one₀ he0 he1
      exact mul_nonneg (by linarith) (by linarith)
    refine ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcl.trans
      (mul_le_mul_of_nonneg_left hbin hpos))).trans_eq ?_
    ring
  have hsup0 : 0 ≤ supDensity N (linP N ε) := Real.iSup_nonneg fun z ↦ density_nonneg _ _ _
  have hD : 0 ≤ kernelDist N (linP N ε) := Real.iInf_nonneg fun p ↦ Real.sqrt_nonneg _
  have h := kernelDist_sq (natDegree_linP_le (N := N) (by omega) ε)
    (polyNorm_linP (N := N) (by omega) ε)
  have hs : 2 * √(supDensity N (linP N ε)) ≤ 1 + supDensity N (linP N ε) := by
    nlinarith [sq_nonneg (√(supDensity N (linP N ε)) - 1), Real.sq_sqrt hsup0]
  have hfin : (e / 16) ^ 2 ≤ kernelDist N (linP N ε) ^ 2 := by
    rw [h, div_pow]
    linarith
  have := le_of_pow_le_pow_left₀ two_ne_zero hD hfin
  refine le_of_eq_of_le ?_ this
  rw [he]
  ring

/-! ### The entropy of the example -/

private lemma integral_log_div {N : ℕ} (hN : N ≠ 0) :
    ∫ z : ℂ, Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N ∂chordalMeasure =
      (1 : ℝ) / (N + 1) ^ 2 := by
  set φ : ℝ → ℝ := fun t ↦ -((1 - t) ^ N * Real.log (1 - t))
  have hφ : Continuous φ :=
    ((continuous_pow_mul_log hN).comp (continuous_const.sub continuous_id)).neg
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t := fun t ht ↦
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.2 ht.2) _)
      (Real.log_nonpos (sub_nonneg.2 ht.2) (sub_le_self _ ht.1)))
  rw [integral_radial hφ h0 (F := fun z ↦ Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N)
    (fun z ↦ by
      simp only [φ, sub_sub_cancel, Real.log_inv, inv_pow]
      ring)]
  rw [intervalIntegral.integral_comp_sub_left (fun y ↦ -(y ^ N * Real.log y)) 1, sub_self,
    sub_zero, intervalIntegral.integral_neg, integral_pow_mul_log hN, neg_neg]

private lemma integral_sq_mul_log_div (m : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2) ∂chordalMeasure =
      (1 : ℝ) / (m + 2) ^ 2 - 1 / (m + 3) ^ 2 := by
  set φ : ℝ → ℝ := fun t ↦ -(t * ((1 - t) ^ (m + 1) * Real.log (1 - t)))
  have hm : m + 1 ≠ 0 := Nat.succ_ne_zero _
  have hφ : Continuous φ := (continuous_id.mul
    ((continuous_pow_mul_log hm).comp (continuous_const.sub continuous_id))).neg
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t := fun t ht ↦
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos ht.1
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.2 ht.2) _)
        (Real.log_nonpos (sub_nonneg.2 ht.2) (sub_le_self _ ht.1))))
  rw [integral_radial hφ h0
    (F := fun z ↦ ‖z‖ ^ 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2))
    (fun z ↦ by
      have : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
      simp only [φ, sub_sub_cancel, Real.log_inv, inv_pow]
      rw [pow_succ _ (m + 1)]
      field_simp
      ring)]
  have h := intervalIntegral.integral_comp_sub_left
    (fun y ↦ y ^ (m + 2) * Real.log y - y ^ (m + 1) * Real.log y) (a := 0) (b := 1) 1
  rw [sub_self, sub_zero] at h
  rw [intervalIntegral.integral_congr (g := fun t ↦ (fun y ↦ y ^ (m + 2) * Real.log y -
      y ^ (m + 1) * Real.log y) (1 - t)) fun t _ ↦ by
        simp only [φ, pow_succ _ (m + 1)]; ring,
    h, intervalIntegral.integral_sub
      ((continuous_pow_mul_log (Nat.succ_ne_zero _)).intervalIntegrable _ _)
      ((continuous_pow_mul_log hm).intervalIntegrable _ _),
    integral_pow_mul_log (Nat.succ_ne_zero _), integral_pow_mul_log hm]
  push_cast
  ring

private lemma integral_one_sub_pow (n : ℕ) : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun y ↦ y ^ n) 1]
  simp

private lemma integral_sq_div (m : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2) ∂chordalMeasure =
      (1 : ℝ) / ((m + 2) * (m + 3)) := by
  rw [integral_radial (φ := fun t ↦ (1 - t) ^ (m + 1) - (1 - t) ^ (m + 2)) (by fun_prop)
    (fun t ht ↦ sub_nonneg.2 (pow_le_pow_of_le_one (sub_nonneg.2 ht.2) (sub_le_self _ ht.1)
      (Nat.le_succ _)))
    (fun z ↦ by
      have : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
      simp only [sub_sub_cancel, inv_pow]
      rw [pow_succ _ (m + 1)]
      field_simp
      ring),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_one_sub_pow,
    integral_one_sub_pow]
  push_cast
  field_simp
  ring

private lemma integral_pow_four_div (m : ℕ) :
    ∫ z : ℂ, (‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2) ∂chordalMeasure =
      (2 : ℝ) / ((m + 1) * (m + 2) * (m + 3)) := by
  rw [integral_radial (φ := fun t ↦ (1 - t) ^ m - 2 * (1 - t) ^ (m + 1) + (1 - t) ^ (m + 2))
    (by fun_prop)
    (fun t ht ↦ by
      have e : (1 - t) ^ m - 2 * (1 - t) ^ (m + 1) + (1 - t) ^ (m + 2) =
          (1 - t) ^ m * t ^ 2 := by ring
      rw [e]
      exact mul_nonneg (pow_nonneg (sub_nonneg.2 ht.2) _) (sq_nonneg _))
    (fun z ↦ by
      have : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
      simp only [sub_sub_cancel, inv_pow]
      rw [pow_succ _ (m + 1), pow_succ _ m]
      field_simp
      ring),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_one_sub_pow, integral_one_sub_pow, integral_one_sub_pow]
  push_cast
  field_simp
  ring

private lemma wehrlEntropy_one {N : ℕ} (hN : N ≠ 0) :
    wehrlEntropy N xlogx 1 = N / (N + 1) := by
  have h (z : ℂ) : xlogx (density N 1 z / polyNorm N 1 ^ 2) =
      -N * (Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N) := by
    rw [polyNorm_one, one_pow, div_one, density, eval_one, norm_one, one_pow, xlogx, one_div,
      Real.log_inv, Real.log_pow]
    ring
  rw [wehrlEntropy]
  simp only [h]
  rw [integral_const_mul, integral_log_div hN]
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma norm_one_add_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (z : ℂ) :
    ‖1 + (ε : ℂ) * z‖ ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by
  have h : ‖1 + (ε : ℂ) * z‖ ≤ 1 + ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) h1) 1
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (1 - ‖z‖)]

private lemma abs_mul_log_le {a : ℝ} (ha : 0 ≤ a) : |a * Real.log a| ≤ 1 + a ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rw [abs_le]
  have h1 := Real.one_sub_inv_le_log_of_pos ha'
  have h2 := Real.log_le_sub_one_of_pos ha'
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  rw [mul_sub, mul_one, mul_inv_cancel₀ ha'.ne'] at h3
  constructor <;> nlinarith

private lemma continuous_entropy_term (ε : ℝ) (N : ℕ) :
    Continuous fun z : ℂ ↦ xlogx (‖1 + (ε : ℂ) * z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N :=
  Continuous.div (Real.continuous_mul_log.comp (by fun_prop)) (by fun_prop)
    fun z ↦ by positivity

private lemma norm_entropy_term_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (m : ℕ) (z : ℂ) :
    ‖xlogx (‖1 + (ε : ℂ) * z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2)‖ ≤ 5 := by
  have ha := norm_one_add_le h0 h1 z
  have hD : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ (m + 2) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) (by omega)
  have hD1 : (1 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ (m + 2) :=
    one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (show 0 < (1 + ‖z‖ ^ 2) ^ (m + 2) by positivity), div_le_iff₀ (by positivity)]
  refine (abs_mul_log_le (sq_nonneg _)).trans ?_
  have := pow_le_pow_left₀ (sq_nonneg _) ha 2
  nlinarith

/-- The term with `log (1 + |z|²)` in the entropy of the example. -/
private lemma integral_entropy_log (m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∫ z : ℂ, ‖1 + (ε : ℂ) * z‖ ^ 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2)
        ∂chordalMeasure) =
      (1 : ℝ) / (m + 3) ^ 2 + ε ^ 2 * (1 / (m + 2) ^ 2 - 1 / (m + 3) ^ 2) := by
  set G2 : ℂ → ℝ := fun z ↦
    ‖1 + (ε : ℂ) * z‖ ^ 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2)
  have c2 : Continuous G2 := by
    refine Continuous.div (Continuous.mul (by fun_prop) (Continuous.log (by fun_prop)
      fun z ↦ by positivity)) (by fun_prop) fun z ↦ by positivity
  have b2 (z : ℂ) : ‖G2 z‖ ≤ 2 := by
    have ha := norm_one_add_le h0 h1 z
    have hD : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ (m + 2) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) (by omega)
    have hl0 : 0 ≤ Real.log (1 + ‖z‖ ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    have hl : Real.log (1 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    refine (mul_le_mul ha hl hl0 (by positivity)).trans ?_
    nlinarith [sq_nonneg ‖z‖]
  have h (z : ℂ) : mean4 G2 z = Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2) +
      ε ^ 2 * (‖z‖ ^ 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2)) := by
    have hn (w : ℂ) : ‖Complex.I * w‖ = ‖w‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have hc (w : ℂ) : (ε : ℂ) * (Complex.I * w) = Complex.I * ((ε : ℂ) * w) := by ring
    have e := mean4_norm_sq ((ε : ℂ) * z)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_pow] at e
    simp only [mean4, G2, hn, hc] at e ⊢
    linear_combination (Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2)) * e
  have i1 : Integrable (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2))
      chordalMeasure := Integrable.of_integral_ne_zero <| by
    rw [integral_log_div (by omega)]; positivity
  have i2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * Real.log (1 + ‖z‖ ^ 2) /
      (1 + ‖z‖ ^ 2) ^ (m + 2)) chordalMeasure := Integrable.of_integral_ne_zero <| by
    rw [integral_sq_mul_log_div]
    refine (sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) ?_)).ne'
    exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  rw [← integral_mean4 c2 b2]
  simp only [h]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, integral_log_div (by omega),
    integral_sq_mul_log_div]
  push_cast
  ring

/-- The lower bound of the term `|1 + εz|² log |1 + εz|²`. -/
private lemma le_integral_entropy_term (m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    2 * ε ^ 2 * (1 / ((m + 2) * (m + 3))) - ε ^ 4 * (2 / ((m + 1) * (m + 2) * (m + 3))) ≤
      ∫ z : ℂ, xlogx (‖1 + (ε : ℂ) * z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2) ∂chordalMeasure := by
  set G1 : ℂ → ℝ := fun z ↦ xlogx (‖1 + (ε : ℂ) * z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2)
  have c1 : Continuous G1 := continuous_entropy_term ε _
  have b1 (z : ℂ) : ‖G1 z‖ ≤ 5 := norm_entropy_term_le h0 h1 m z
  have h (z : ℂ) : 2 * ε ^ 2 * (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)) -
      ε ^ 4 * ((‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)) ≤ mean4 G1 z := by
    have hn (w : ℂ) : ‖Complex.I * w‖ = ‖w‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have hc (w : ℂ) : (ε : ℂ) * (Complex.I * w) = Complex.I * ((ε : ℂ) * w) := by ring
    have e := le_mean4_mul_log ((ε : ℂ) * z)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_pow] at e
    have e' : mean4 G1 z = mean4 (fun v ↦ xlogx (‖1 + v‖ ^ 2)) ((ε : ℂ) * z) /
        (1 + ‖z‖ ^ 2) ^ (m + 2) := by
      simp only [mean4, G1, hn, hc]
      ring
    rw [e']
    refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right e (by positivity))
    ring
  have i1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2)) chordalMeasure :=
    Integrable.of_integral_ne_zero <| by rw [integral_sq_div]; positivity
  have i2 : Integrable (fun z : ℂ ↦ (‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 2) ^ (m + 2))
      chordalMeasure := Integrable.of_integral_ne_zero <| by
    rw [integral_pow_four_div]; positivity
  have i3 : Integrable (mean4 G1) chordalMeasure := by
    have hi (g : ℂ → ℂ) (hg : Continuous g) : Integrable (fun z ↦ G1 (g z)) chordalMeasure :=
      integrable_of_norm_le (c1.comp hg) fun z ↦ b1 _
    exact ((((hi _ continuous_id).add (hi _ (continuous_const_mul _))).add
      (hi (fun z ↦ Complex.I * (Complex.I * z)) (by fun_prop))).add
      (hi (fun z ↦ Complex.I * (Complex.I * (Complex.I * z))) (by fun_prop))).div_const 4
  have := integral_mono ((i1.const_mul _).sub (i2.const_mul _)) i3 h
  simp only [Pi.sub_apply] at this
  rwa [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_div, integral_pow_four_div, integral_mean4 c1 b1] at this

/-- The entropy of the example, in terms of the two integrals. -/
private lemma wehrlEntropy_linP (m : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    wehrlEntropy (m + 2) xlogx (linP (m + 2) ε) =
      -(((m + 2 : ℕ) + 1) * ((1 + ε ^ 2 / (m + 2 : ℕ))⁻¹ *
          (∫ z : ℂ, xlogx (‖1 + (ε : ℂ) * z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ (m + 2) ∂chordalMeasure) -
        Real.log (1 + ε ^ 2 / (m + 2 : ℕ)) * (1 / ((m + 2 : ℕ) + 1)) -
        (m + 2 : ℕ) / (1 + ε ^ 2 / (m + 2 : ℕ)) *
          (1 / (m + 3) ^ 2 + ε ^ 2 * (1 / (m + 2) ^ 2 - 1 / (m + 3) ^ 2)))) := by
  rw [← integral_entropy_log m h0 h1]
  set N := m + 2
  set c := 1 + ε ^ 2 / (N : ℝ) with hc
  have hc0 : 0 < c := by positivity
  set G1 : ℂ → ℝ := fun z ↦ xlogx (‖1 + (ε : ℂ) * z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N
  set G2 : ℂ → ℝ := fun z ↦
    ‖1 + (ε : ℂ) * z‖ ^ 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N
  have hdeg := natDegree_linP_le (N := N) (by omega) ε
  have hnorm := polyNorm_linP (N := N) (by omega) ε
  have hu : ∫ z, density N (linP N ε) z ∂chordalMeasure = 1 / (N + 1) := by
    rw [polyNorm, Real.sqrt_eq_one] at hnorm
    rw [eq_div_iff (by positivity), mul_comm]
    exact hnorm
  have hpt (z : ℂ) : xlogx (density N (linP N ε) z / polyNorm N (linP N ε) ^ 2) =
      c⁻¹ * G1 z - Real.log c * density N (linP N ε) z - N / c * G2 z := by
    rw [hnorm, one_pow, div_one, density_linP, ← hc]
    simp only [G1, G2, xlogx]
    have hD : (0 : ℝ) < (1 + ‖z‖ ^ 2) ^ N := by positivity
    by_cases ha : ‖1 + (ε : ℂ) * z‖ ^ 2 = 0
    · simp [ha]
    rw [Real.log_div ha (by positivity), Real.log_mul hc0.ne' hD.ne', Real.log_pow, Real.log_pow]
    field_simp
    ring
  have i1 : Integrable G1 chordalMeasure :=
    integrable_of_norm_le (continuous_entropy_term ε _) (norm_entropy_term_le h0 h1 m)
  have i2 : Integrable G2 chordalMeasure := Integrable.of_integral_ne_zero <| by
    rw [integral_entropy_log m h0 h1]
    have h3 : (1 : ℝ) / (m + 3) ^ 2 ≤ 1 / (m + 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have : (0 : ℝ) < 1 / (m + 3) ^ 2 := by positivity
    have := mul_nonneg (sq_nonneg ε) (sub_nonneg.2 h3)
    linarith
  have iu := integrable_density hdeg
  rw [wehrlEntropy]
  simp only [hpt]
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul, hu]
  · exact i1.const_mul _
  · exact iu.const_mul _
  · exact (i1.const_mul _).sub (iu.const_mul _)
  · exact i2.const_mul _

private lemma entropy_algebra {N ε J L : ℝ} (hN : 2 ≤ N)
    (hL : L ≤ ε ^ 2 / N)
    (hJ : 2 * ε ^ 2 * (1 / (N * (N + 1))) - ε ^ 4 * (2 / ((N - 1) * N * (N + 1))) ≤ J) :
    -((N + 1) * ((1 + ε ^ 2 / N)⁻¹ * J - L * (1 / (N + 1)) - N / (1 + ε ^ 2 / N) *
        (1 / (N + 1) ^ 2 + ε ^ 2 * (1 / N ^ 2 - 1 / (N + 1) ^ 2)))) - N / (N + 1) ≤
      5 / N ^ 2 * ε ^ 4 := by
  have hN0 : 0 < N := by linarith
  have hm1 : 0 < N - 1 := by linarith
  have hN1 : N + 1 ≠ 0 := by positivity
  set e := ε ^ 2 / N with he
  have he0 : 0 ≤ e := by positivity
  set c := 1 + e with hc
  have hc0 : 0 < c := by positivity
  have hJ' : 2 * e - 2 * ε ^ 4 / ((N - 1) * N) ≤ (N + 1) * J := by
    have h := mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ N + 1 by positivity)
    refine le_of_eq_of_le ?_ h
    rw [he]
    field_simp
  have hid : -((N + 1) * (c⁻¹ * J - L * (1 / (N + 1)) - N / c *
        (1 / (N + 1) ^ 2 + ε ^ 2 * (1 / N ^ 2 - 1 / (N + 1) ^ 2)))) - N / (N + 1) =
      e / c + L - c⁻¹ * ((N + 1) * J) := by
    have hεe : ε ^ 2 = e * N := by rw [he]; field_simp
    rw [hεe]
    field_simp
    rw [hc]
    ring
  rw [hid]
  have h4 : 2 * ε ^ 4 / ((N - 1) * N) ≤ 4 * ε ^ 4 / N ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hm1 hN0) (by positivity)]
    have : 0 ≤ ε ^ 4 * N * (N - 2) :=
      mul_nonneg (mul_nonneg (by positivity) hN0.le) (by linarith)
    nlinarith
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [hc]; linarith)
  have h5 := mul_le_mul_of_nonneg_left hJ' (inv_nonneg.2 hc0.le)
  have h6 : c⁻¹ * (2 * ε ^ 4 / ((N - 1) * N)) ≤ 4 * ε ^ 4 / N ^ 2 :=
    (mul_le_of_le_one_left (div_nonneg (by positivity) (mul_nonneg hm1.le hN0.le)) hcinv).trans h4
  have h7 : e / c + e - c⁻¹ * (2 * e) ≤ e ^ 2 := by
    have : e / c + e - c⁻¹ * (2 * e) = e ^ 2 / c := by
      field_simp
      rw [hc]; ring
    rw [this]
    exact div_le_self (sq_nonneg _) (by rw [hc]; linarith)
  have h8 : 5 / N ^ 2 * ε ^ 4 = e ^ 2 + 4 * ε ^ 4 / N ^ 2 := by
    rw [he]; field_simp; ring
  rw [mul_sub] at h5
  linarith

private lemma wehrlEntropy_linP_le {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    wehrlEntropy N xlogx (linP N ε) - wehrlEntropy N xlogx 1 ≤ 5 / N ^ 2 * ε ^ 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [wehrlEntropy_linP m h0 h1, wehrlEntropy_one (by omega)]
  have e2 : ((m + 2 : ℕ) : ℝ) = m + 2 := by push_cast; rfl
  have e3 : (m : ℝ) + 3 = (m + 2) + 1 := by ring
  have e1 : (m : ℝ) + 1 = (m + 2) - 1 := by ring
  have hJ := le_integral_entropy_term m h0 h1
  rw [e3, e1] at hJ
  rw [e2, e3]
  refine entropy_algebra (le_add_of_nonneg_left (Nat.cast_nonneg m)) ?_ hJ
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

/-- **Proposition 5.1.** -/
theorem proposition5_1 : ∃ c > 0, ∃ c' > 0, ∀ N : ℕ, 2 ≤ N → ∃ p : ℝ → ℂ[X],
    (∀ ε, (p ε).natDegree ≤ N ∧ polyNorm N (p ε) = 1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      c / N * ε ^ 2 ≤ kernelDist N (p ε) ∧
      wehrlEntropy N xlogx (p ε) - wehrlEntropy N xlogx 1 ≤ c' / N ^ 2 * ε ^ 4 := by
  refine ⟨1 / 16, by norm_num, 5, by norm_num, fun N hN ↦ ⟨linP N, fun ε ↦
    ⟨natDegree_linP_le (by omega) ε, polyNorm_linP (by omega) ε⟩, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact ⟨le_kernelDist_linP hN hε.1 hε.2.le, wehrlEntropy_linP_le hN hε.1.le hε.2.le⟩

/-- In Theorem 1.2, `D_N(P)²` cannot be replaced by `D_N(P)^α` with `α < 2`. -/
theorem entropy_exponent_sharp {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (h0 : 0 < α) (hα : α < 2) :
    ¬ ∃ c : ℝ, ∀ P : ℂ[X], P.natDegree ≤ N → polyNorm N P = 1 →
      kernelDist N P ^ α ≤ c * (wehrlEntropy N xlogx P - wehrlEntropy N xlogx 1) := by
  rintro ⟨c, hc⟩
  obtain ⟨c₁, hc₁, c₂, -, h⟩ := proposition5_1
  obtain ⟨p, hp, hev⟩ := h N hN
  obtain ⟨k, hk, hent⟩ := theorem1_2 isEntropyFunction_xlogx
  have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set K := max c 0 * (c₂ / N ^ 2)
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (c₁ / N) ^ α ≤ K * ε ^ (4 - 2 * α) := by
    filter_upwards [hev, self_mem_nhdsWithin] with ε ⟨h1, h2⟩ (hε : 0 < ε)
    obtain ⟨hdeg, hnorm⟩ := hp ε
    set D := kernelDist N (p ε)
    set Δ := wehrlEntropy N xlogx (p ε) - wehrlEntropy N xlogx 1
    have hΔ0 : 0 ≤ Δ := by
      have := hent N (p ε) (by omega) hdeg hnorm
      exact nonneg_of_mul_nonneg_right ((sq_nonneg D).trans this) hk
    have h3 : (c₁ / N * ε ^ 2) ^ α ≤ max c 0 * (c₂ / N ^ 2 * ε ^ 4) := by
      refine (Real.rpow_le_rpow (by positivity) h1 h0.le).trans ((hc _ hdeg hnorm).trans ?_)
      exact (mul_le_mul_of_nonneg_right (le_max_left c 0) hΔ0).trans
        (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast_mul hε.le] at h3
    have h4 : ε ^ 4 = ε ^ (4 - 2 * α) * ε ^ (((2 : ℕ) : ℝ) * α) := by
      rw [← Real.rpow_add hε, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [h4] at h3
    refine le_of_mul_le_mul_right (h3.trans_eq ?_) (Real.rpow_pos_of_pos hε (((2 : ℕ) : ℝ) * α))
    ring
  have hlim : Tendsto (fun ε : ℝ ↦ K * ε ^ (4 - 2 * α)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (4 - 2 * α) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith : (4 - 2 * α) ≠ 0)] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul K
  exact (ge_of_tendsto hlim key).not_gt (Real.rpow_pos_of_pos (by positivity) _)

/-! ### The example `√(1 - ε²) + ε e₂` -/

private noncomputable def quadP (N : ℕ) (ε : ℝ) : ℂ[X] :=
  C ((√(1 - ε ^ 2) : ℝ) : ℂ) + C ((ε * √(N.choose 2) : ℝ) : ℂ) * X ^ 2

private lemma natDegree_quadP_le {N : ℕ} (hN : 2 ≤ N) (ε : ℝ) : (quadP N ε).natDegree ≤ N := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_C]; exact Nat.zero_le _
  · exact (natDegree_C_mul_X_pow_le _ _).trans hN

private lemma polyNorm_quadP {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : ε ^ 2 ≤ 1) :
    polyNorm N (quadP N ε) = 1 := by
  have hC : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos hN
  have h : polyNorm N (quadP N ε) ^ 2 = 1 := by
    rw [polyNorm_sq_eq_sum (natDegree_quadP_le hN ε),
      ← Finset.sum_subset (Finset.range_mono (show 3 ≤ N + 1 by omega))]
    · have hco (n : ℕ) : (quadP N ε).coeff n =
          (if n = 0 then ((√(1 - ε ^ 2) : ℝ) : ℂ) else 0) +
            if n = 2 then ((ε * √(N.choose 2) : ℝ) : ℂ) else 0 := by
        rw [quadP, coeff_add, coeff_C, coeff_C_mul_X_pow]
      have c0 : (quadP N ε).coeff 0 = (√(1 - ε ^ 2) : ℝ) := by
        rw [hco, ite_eq_left rfl, ite_eq_right (by norm_num), add_zero]
      have c1 : (quadP N ε).coeff 1 = 0 := by
        rw [hco, ite_eq_right one_ne_zero, ite_eq_right (by norm_num), add_zero]
      have c2 : (quadP N ε).coeff 2 = (ε * √(N.choose 2) : ℝ) := by
        rw [hco, ite_eq_right two_ne_zero, ite_eq_left rfl, zero_add]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, Nat.choose_zero_right,
        Nat.cast_one, div_one, mul_pow, Real.sq_sqrt (sub_nonneg.2 hε), Real.sq_sqrt hC.le]
      rw [mul_div_cancel_right₀ _ hC.ne']
      ring
    · intro n _ hn
      rw [Finset.mem_range, not_lt] at hn
      have : (quadP N ε).coeff n = 0 := by
        rw [quadP, coeff_add, coeff_C, coeff_C_mul_X_pow, ite_eq_right (by omega),
          ite_eq_right (by omega), add_zero]
      simp [this]
  rw [← Real.sqrt_sq (show 0 ≤ polyNorm N (quadP N ε) from Real.sqrt_nonneg _), h,
    Real.sqrt_one]

private lemma eval_quadP (N : ℕ) (ε : ℝ) (z : ℂ) : (quadP N ε).eval z =
    (√(1 - ε ^ 2) : ℝ) + (ε * √(N.choose 2) : ℝ) * z ^ 2 := by
  rw [quadP, eval_add, eval_mul, eval_C, eval_C, eval_pow, eval_X]

private lemma le_kernelDist_quadP {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ^ 2 ≤ 1 / 3) : ε ≤ kernelDist N (quadP N ε) := by
  have hC : (0 : ℝ) ≤ N.choose 2 := Nat.cast_nonneg _
  have hε1 : ε ^ 2 ≤ 1 := by linarith
  set a := √(1 - ε ^ 2) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by linarith)
  have hkey : 2 * ε * √(N.choose 2) ≤ a * N := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC, ha2, Nat.cast_choose_two]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : 2 * ε ^ 2 ≤ 1 - ε ^ 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (N : ℝ))
    have : 0 ≤ ε ^ 2 * N := by positivity
    nlinarith
  have hsup : supDensity N (quadP N ε) ≤ 1 - ε ^ 2 := by
    refine ciSup_le fun z ↦ ?_
    set y := ‖z‖ ^ 2 with hy
    have hy0 : 0 ≤ y := by positivity
    rw [density, ← hy, div_le_iff₀ (by positivity), eval_quadP, ← ha, ← ha2]
    have htri : ‖(a : ℂ) + (ε * √(N.choose 2) : ℝ) * z ^ 2‖ ≤ a + ε * √(N.choose 2) * y := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0,
        Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_le_pow hy0) (sq_nonneg a))
    have h2 := mul_le_mul_of_nonneg_left hkey (mul_nonneg ha0 hy0)
    have h3 := mul_le_mul_of_nonneg_right (show ε ^ 2 ≤ a ^ 2 by rw [ha2]; linarith)
      (mul_nonneg hC (sq_nonneg y))
    have e : (a + ε * √(N.choose 2) * y) ^ 2 =
        a ^ 2 + a * y * (2 * ε * √(N.choose 2)) + ε ^ 2 * (N.choose 2 * y ^ 2) := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hC]; ring
    rw [e]
    nlinarith
  have hD : 0 ≤ kernelDist N (quadP N ε) := Real.iInf_nonneg fun p ↦ Real.sqrt_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero hD ?_
  rw [kernelDist_sq (natDegree_quadP_le hN ε) (polyNorm_quadP hN hε1)]
  have : √(supDensity N (quadP N ε)) ≤ 1 - ε ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (ε ^ 2)]
  linarith

/-- The part of the constant `e₀ = 1` in the concentration. -/
private lemma concentration_one_eq (N : ℕ) (Ω : Set ℂ) :
    concentration N Ω 1 = (N + 1) * ∫ z in Ω, density N 1 z ∂chordalMeasure := by
  rw [concentration, polyNorm_one, one_pow, div_one]

/-- On a centred disc `e₀` and `e₂` are orthogonal. -/
private lemma concentration_quadP {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : ε ^ 2 ≤ 1) (ℓ : ℝ) :
    concentration N (centredDisc ℓ) (quadP N ε) =
      (1 - ε ^ 2) * concentration N (centredDisc ℓ) 1 +
        ε ^ 2 * concentration N (centredDisc ℓ) (quadP N 1) := by
  have h1 : (1 : ℝ) ^ 2 ≤ 1 := by norm_num
  set Ω := centredDisc ℓ with hΩ
  have hm : MeasurableSet Ω := by
    have : Continuous fun z : ℂ ↦ chordalDist z 0 :=
      continuous_chordalDist.comp (continuous_id.prodMk continuous_const)
    exact measurableSet_le (this.measurable.pow_const 2) measurable_const
  have hrot (F : ℂ → ℝ) : ∫ z in Ω, F (Complex.I * z) ∂chordalMeasure =
      ∫ z in Ω, F z ∂chordalMeasure := by
    rw [← integral_indicator hm, ← integral_indicator hm, ← integral_comp_I_mul (Ω.indicator F)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have : Complex.I * z ∈ Ω ↔ z ∈ Ω := by
      simp only [hΩ, centredDisc, mem_ofPred_eq, chordalDist_zero_sq, norm_mul, Complex.norm_I,
        one_mul]
    by_cases h : z ∈ Ω
    · simp only [indicator_of_mem h, indicator_of_mem (this.2 h)]
    · simp only [indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
  have hi {P : ℂ[X]} (hP : P.natDegree ≤ N) : IntegrableOn (density N P) Ω chordalMeasure :=
    (integrable_density hP).integrableOn
  have hi1 : IntegrableOn (density N 1) Ω chordalMeasure := hi (by simp)
  have hi2 := hi (natDegree_quadP_le hN 1)
  have hiε := hi (natDegree_quadP_le hN ε)
  have hrotε : IntegrableOn (fun z ↦ density N (quadP N ε) (Complex.I * z)) Ω chordalMeasure := by
    refine (integrable_of_norm_le ((continuous_density _ _).comp (continuous_const_mul _))
      (B := polyNorm N (quadP N ε) ^ 2) fun z ↦ ?_).integrableOn
    rw [Function.comp_apply, Real.norm_of_nonneg (density_nonneg _ _ _)]
    exact density_le (natDegree_quadP_le hN ε) _
  have hpt (z : ℂ) : density N (quadP N ε) z + density N (quadP N ε) (Complex.I * z) =
      2 * ((1 - ε ^ 2) * density N 1 z + ε ^ 2 * density N (quadP N 1) z) := by
    have hpar := parallelogram_law_with_norm ℝ ((√(1 - ε ^ 2) : ℝ) : ℂ)
      ((ε * √(N.choose 2) : ℝ) * z ^ 2)
    have e1 : (quadP N ε).eval (Complex.I * z) =
        ((√(1 - ε ^ 2) : ℝ) : ℂ) - (ε * √(N.choose 2) : ℝ) * z ^ 2 := by
      rw [eval_quadP, mul_pow, Complex.I_sq]; ring
    have e2 : (quadP N 1).eval z = ((√(N.choose 2) : ℝ) : ℂ) * z ^ 2 := by
      rw [eval_quadP]; simp
    have e3 : ‖Complex.I * z‖ = ‖z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have n1 : ‖((√(1 - ε ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1 - ε ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 hε)]
    have n2 : ‖((ε * √(N.choose 2) : ℝ) : ℂ) * z ^ 2‖ ^ 2 =
        ε ^ 2 * ‖((√(N.choose 2) : ℝ) : ℂ) * z ^ 2‖ ^ 2 := by
      rw [Complex.ofReal_mul, mul_assoc, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    simp only [density, e1, e2, e3, eval_quadP N ε, eval_one, norm_one, one_pow]
    rw [n1, n2] at hpar
    rw [← add_div, hpar]
    ring
  have hint : ∫ z in Ω, density N (quadP N ε) z ∂chordalMeasure =
      (1 - ε ^ 2) * (∫ z in Ω, density N 1 z ∂chordalMeasure) +
        ε ^ 2 * ∫ z in Ω, density N (quadP N 1) z ∂chordalMeasure := by
    have h := integral_congr_ae (μ := chordalMeasure.restrict Ω) (ae_of_all _ hpt)
    rw [integral_add hiε hrotε, hrot (density N (quadP N ε)), integral_const_mul,
      integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul] at h
    linarith
  rw [concentration_one_eq, concentration, concentration, polyNorm_quadP hN hε,
    polyNorm_quadP hN h1, hint]
  ring

private lemma deficit_quadP {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : ε ^ 2 ≤ 1) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) :
    deficit N (quadP N ε) (centredDisc ℓ) =
      ε ^ 2 * (1 - concentration N (centredDisc ℓ) (quadP N 1) /
        concentration N (centredDisc ℓ) 1) ∧ 0 < concentration N (centredDisc ℓ) 1 := by
  have hℓ' : ℓ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hℓ
  have h0 : 0 < concentration N (centredDisc ℓ) 1 := by
    rw [concentration_centredDisc_one N hℓ', sub_pos]
    exact pow_lt_one₀ (by linarith [hℓ.2]) (by linarith [hℓ.1]) (Nat.succ_ne_zero _)
  refine ⟨?_, h0⟩
  rw [deficit, chordalMeasure_centredDisc hℓ', concentration_quadP hN hε]
  field_simp
  ring

private lemma concentration_nonneg (N : ℕ) (Ω : Set ℂ) (P : ℂ[X]) :
    0 ≤ concentration N Ω P :=
  div_nonneg (mul_nonneg (by positivity) (integral_nonneg (density_nonneg N P))) (sq_nonneg _)

/-- In Theorem 1.1, `δ^(1/2)` cannot be replaced by `δ^α` with `α > 1/2`. -/
theorem deficit_exponent_sharp {N : ℕ} (hN : 2 ≤ N) {ℓ α : ℝ} (hℓ : ℓ ∈ Ioo (0 : ℝ) 1)
    (hα : 1 / 2 < α) :
    ¬ ∃ c : ℝ, ∀ P : ℂ[X], P.natDegree ≤ N → polyNorm N P = 1 →
      kernelDist N P ≤ c * deficit N P (centredDisc ℓ) ^ α := by
  rintro ⟨c, hc⟩
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ |c| * ε ^ (2 * α - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε3 : ε ^ 2 ≤ 1 / 3 := by nlinarith [hε.2]
    have hε1 : ε ^ 2 ≤ 1 := by linarith
    have hdeg := natDegree_quadP_le hN ε
    have hnorm := polyNorm_quadP hN hε1
    obtain ⟨hdef, hc0⟩ := deficit_quadP hN hε1 hℓ
    set δ := deficit N (quadP N ε) (centredDisc ℓ) with hδ
    have hδ0 : 0 ≤ δ := by
      have h := concentration_le (by omega : N ≠ 0) hdeg (centredDisc ℓ)
      rw [chordalMeasure_centredDisc (Ioo_subset_Icc_self hℓ)] at h
      rw [hδ, deficit, chordalMeasure_centredDisc (Ioo_subset_Icc_self hℓ), sub_nonneg]
      exact (div_le_one hc0).2 h
    have hδ1 : δ ≤ ε ^ 2 := by
      rw [hdef]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (sub_le_self _ (div_nonneg (concentration_nonneg _ _ _) hc0.le))
    have h : ε ≤ |c| * ε ^ (2 * α) := by
      refine (le_kernelDist_quadP hN hε0.le hε3).trans ((hc _ hdeg hnorm).trans ?_)
      refine (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg hδ0 _)).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
      refine (Real.rpow_le_rpow hδ0 hδ1 (by linarith)).trans_eq ?_
      rw [← Real.rpow_natCast_mul hε0.le, Nat.cast_ofNat]
    have e : ε ^ (2 * α) = ε ^ (2 * α - 1) * ε := by
      rw [← Real.rpow_add_one hε0.ne', sub_add_cancel]
    rw [e, ← mul_assoc] at h
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hε0
  have hlim : Tendsto (fun ε : ℝ ↦ |c| * ε ^ (2 * α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (2 * α - 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith : (2 * α - 1) ≠ 0)] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul |c|
  exact absurd (ge_of_tendsto hlim key) (by norm_num)

/-- The part of `e₂` outside the disc of measure `1/2` is exponentially small. -/
private lemma one_sub_concentration_le {N : ℕ} (hN : 2 ≤ N) :
    1 - concentration N (centredDisc (1 / 2)) (quadP N 1) ≤ 4 * (N + 1) ^ 3 * (1 / 2) ^ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  set N := m + 2 with hNm
  set Ω := centredDisc (1 / 2) with hΩ
  have h1 : (1 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hm : MeasurableSet Ω := by
    have : Continuous fun z : ℂ ↦ chordalDist z 0 :=
      continuous_chordalDist.comp (continuous_id.prodMk continuous_const)
    exact measurableSet_le (this.measurable.pow_const 2) measurable_const
  have hdeg := natDegree_quadP_le hN 1
  have hi := integrable_density hdeg
  have htot : (N + 1) * ∫ z, density N (quadP N 1) z ∂chordalMeasure = 1 := by
    have h := polyNorm_quadP hN h1
    rwa [polyNorm, Real.sqrt_eq_one] at h
  have hsplit := integral_add_compl hm hi
  have hbound : ∫ z in Ωᶜ, density N (quadP N 1) z ∂chordalMeasure ≤
      N.choose 2 * (1 / 2) ^ m := by
    have h : ∀ z ∈ Ωᶜ, density N (quadP N 1) z ≤ N.choose 2 * (1 / 2) ^ m := by
      intro z hz
      rw [hΩ, mem_compl_iff, centredDisc, mem_ofPred_eq, chordalDist_zero_sq, not_le] at hz
      set y := ‖z‖ ^ 2 with hy
      have hy0 : 0 ≤ y := by positivity
      have hy1 : 1 ≤ y := by
        have h2 : (1 + y)⁻¹ < 2⁻¹ := by linarith
        rw [inv_lt_inv₀ (by positivity) two_pos] at h2
        linarith
      have hev : ‖(quadP N 1).eval z‖ ^ 2 = N.choose 2 * y ^ 2 := by
        rw [eval_quadP, one_pow, sub_self, Real.sqrt_zero, Complex.ofReal_zero, zero_add,
          one_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
          (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [density, hev, ← hy, div_le_iff₀ (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h2 : (1 : ℝ) ≤ (1 / 2) ^ m * (1 + y) ^ m := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      have h3 : y ^ 2 ≤ (1 + y) ^ 2 := pow_le_pow_left₀ hy0 (by linarith) 2
      refine h3.trans ?_
      rw [hNm, pow_add, ← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) h2
    refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top _ _))
      hm.compl h).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  have hc : concentration N Ω (quadP N 1) =
      (N + 1) * ∫ z in Ω, density N (quadP N 1) z ∂chordalMeasure := by
    rw [concentration, polyNorm_quadP hN h1, one_pow, div_one]
  have h2 : 1 - concentration N Ω (quadP N 1) =
      (N + 1) * ∫ z in Ωᶜ, density N (quadP N 1) z ∂chordalMeasure := by
    rw [hc]
    linear_combination -htot - ((N : ℝ) + 1) * hsplit
  rw [h2]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
  have h3 : (N.choose 2 : ℝ) ≤ (N + 1) ^ 2 := by
    exact_mod_cast (Nat.choose_le_pow N 2).trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)
  have e : (1 / 2 : ℝ) ^ m = 4 * (1 / 2) ^ N := by rw [hNm, pow_add]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3
    (show (0 : ℝ) ≤ 4 * (1 / 2) ^ N by positivity)) (show (0 : ℝ) ≤ N + 1 by positivity)
  refine this.trans_eq ?_
  ring

/-- In Theorem 1.1, `1 - m(Ω)` cannot be replaced by `1 - c m(Ω)` with `c < 1`. -/
theorem measure_factor_sharp {c : ℝ} (hc : c < 1) :
    ¬ ∃ K : ℝ, ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), 2 ≤ N → P.natDegree ≤ N → polyNorm N P = 1 →
      MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
        kernelDist N P ^ 2 ≤ K * ((1 - c * chordalMeasure.real Ω) ^ (N + 1))⁻¹ * deficit N P Ω := by
  rintro ⟨K, hK⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set Ω := centredDisc (1 / 2)
  have hm : MeasurableSet Ω := by
    have : Continuous fun z : ℂ ↦ chordalDist z 0 :=
      continuous_chordalDist.comp (continuous_id.prodMk continuous_const)
    exact measurableSet_le (this.measurable.pow_const 2) measurable_const
  have hreal : chordalMeasure.real Ω = 1 / 2 :=
    chordalMeasure_centredDisc (Ioo_subset_Icc_self hhalf)
  have hpos : 0 < chordalMeasure Ω := by
    refine pos_iff_ne_zero.2 fun h ↦ ?_
    rw [measureReal_def, h] at hreal
    norm_num at hreal
  have hlt : chordalMeasure Ω < 1 := by
    rw [← ofReal_measureReal (μ := chordalMeasure) (s := Ω), hreal, ENNReal.ofReal_lt_one]
    norm_num
  have hb : 0 < 1 - c / 2 := by linarith
  set q := (1 / 2) / (1 - c / 2) with hq
  have hq0 : 0 ≤ q := div_nonneg (by norm_num) hb.le
  have hq1 : q < 1 := (div_lt_one hb).2 (by linarith)
  set K' := max K 0
  have key : ∀ᶠ N : ℕ in atTop,
      1 ≤ 16 * K' * (((N + 1 : ℕ) : ℝ) ^ 3 * q ^ (N + 1)) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hε : (1 / 2 : ℝ) ^ 2 ≤ 1 := by norm_num
    have hdeg := natDegree_quadP_le hN (1 / 2)
    have hnorm := polyNorm_quadP hN hε
    obtain ⟨hdef, hc0⟩ := deficit_quadP hN hε hhalf
    set c0 := concentration N Ω 1 with hc0def
    set c2 := concentration N Ω (quadP N 1)
    set δ := deficit N (quadP N (1 / 2)) Ω
    have hc0half : 1 / 2 ≤ c0 := by
      rw [hc0def, concentration_centredDisc_one N (Ioo_subset_Icc_self hhalf)]
      have : (1 - 1 / 2 : ℝ) ^ (N + 1) ≤ (1 - 1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hc01 : c0 ≤ 1 := by
      rw [hc0def, concentration_centredDisc_one N (Ioo_subset_Icc_self hhalf)]
      exact sub_le_self _ (by positivity)
    have hδ : δ ≤ (1 / 2) ^ 2 * (8 * (N + 1) ^ 3 * (1 / 2) ^ N) := by
      rw [hdef]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [one_sub_div hc0.ne', div_le_iff₀ hc0]
      have h := one_sub_concentration_le hN
      have := mul_le_mul_of_nonneg_left hc0half
        (show (0 : ℝ) ≤ 8 * (N + 1) ^ 3 * (1 / 2) ^ N by positivity)
      change c0 - c2 ≤ _
      change 1 - c2 ≤ _ at h
      linarith
    have hD := le_kernelDist_quadP hN (ε := 1 / 2) (by norm_num) (by norm_num)
    have h := (pow_le_pow_left₀ (by norm_num) hD 2).trans
      (hK N _ Ω hN hdeg hnorm hm hpos hlt)
    rw [hreal, show c * (1 / 2) = c / 2 by ring] at h
    have hP : 0 < (1 - c / 2) ^ (N + 1) := pow_pos hb _
    have hδ0 : 0 ≤ δ := by
      have h := concentration_le (by omega : N ≠ 0) hdeg Ω
      rw [hreal] at h
      change 0 ≤ deficit N (quadP N (1 / 2)) Ω
      rw [deficit, hreal, sub_nonneg]
      exact (div_le_one hc0).2 h
    have h2 := h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left K 0)
      (inv_nonneg.2 hP.le)) hδ hδ0 (mul_nonneg (le_max_right _ _) (inv_nonneg.2 hP.le)))
    have e : 16 * K' * (((N + 1 : ℕ) : ℝ) ^ 3 * q ^ (N + 1)) =
        K' * ((1 - c / 2) ^ (N + 1))⁻¹ * ((1 / 2) ^ 2 * (8 * (N + 1) ^ 3 * (1 / 2) ^ N)) /
          (1 / 2) ^ 2 := by
      rw [hq, div_pow, pow_succ (1 / 2 : ℝ) N, Nat.cast_add_one]
      field_simp
      ring
    rw [e, le_div_iff₀ (by norm_num), one_mul]
    exact h2
  have hlim : Tendsto (fun N : ℕ ↦ 16 * K' * (((N + 1 : ℕ) : ℝ) ^ 3 * q ^ (N + 1))) atTop
      (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hq0 hq1).comp (tendsto_add_atTop_nat 1)
    simpa using h.const_mul (16 * K')
  exact absurd (ge_of_tendsto hlim key) (by norm_num)

/-! ### The sets of the last example -/

private lemma measurableSet_centredDisc (s : ℝ) : MeasurableSet (centredDisc s) := by
  have : Continuous fun z : ℂ ↦ chordalDist z 0 :=
    continuous_chordalDist.comp (continuous_id.prodMk continuous_const)
  exact measurableSet_le (this.measurable.pow_const 2) measurable_const

private lemma centredDisc_mono {s t : ℝ} (h : s ≤ t) : centredDisc s ⊆ centredDisc t :=
  fun _ hz ↦ le_trans (α := ℝ) hz h

/-- The disc of measure `ℓ - η` together with a ring of measure `η` outside the disc of measure
`ℓ`. -/
private def ringSet (ℓ η : ℝ) : Set ℂ :=
  centredDisc (ℓ - η) ∪ (centredDisc (ℓ + η) \ centredDisc ℓ)

private lemma measurableSet_ringSet (ℓ η : ℝ) : MeasurableSet (ringSet ℓ η) :=
  (measurableSet_centredDisc _).union
    ((measurableSet_centredDisc _).diff (measurableSet_centredDisc _))

private lemma setIntegral_ringSet {ℓ η : ℝ} (hη : 0 ≤ η) {F : ℂ → ℝ}
    (hF : Integrable F chordalMeasure) :
    ∫ z in ringSet ℓ η, F z ∂chordalMeasure =
      (∫ z in centredDisc (ℓ - η), F z ∂chordalMeasure) +
        ((∫ z in centredDisc (ℓ + η), F z ∂chordalMeasure) -
          ∫ z in centredDisc ℓ, F z ∂chordalMeasure) := by
  have hd : Disjoint (centredDisc (ℓ - η)) (centredDisc (ℓ + η) \ centredDisc ℓ) :=
    disjoint_sdiff_right.mono_left (centredDisc_mono (by linarith))
  rw [ringSet, setIntegral_union hd
    ((measurableSet_centredDisc _).diff (measurableSet_centredDisc _)) hF.integrableOn
    hF.integrableOn, setIntegral_sdiff (measurableSet_centredDisc _) hF.integrableOn
    (centredDisc_mono (by linarith))]

private lemma chordalMeasure_ringSet {ℓ η : ℝ} (hη : 0 ≤ η) (h1 : η ≤ ℓ) (h2 : ℓ + η ≤ 1) :
    chordalMeasure.real (ringSet ℓ η) = ℓ := by
  have h := setIntegral_ringSet (ℓ := ℓ) hη (integrable_const (μ := chordalMeasure) (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h, chordalMeasure_centredDisc ⟨by linarith, by linarith⟩,
    chordalMeasure_centredDisc ⟨by linarith, h2⟩,
    chordalMeasure_centredDisc ⟨by linarith, by linarith⟩]
  ring

private lemma chordalMeasure_neg {S : Set ℂ} (hS : MeasurableSet S) :
    chordalMeasure.real (Neg.neg ⁻¹' S) = chordalMeasure.real S := by
  have h := (integral_comp_I_mul fun z ↦ S.indicator 1 (Complex.I * z)).trans
    (integral_comp_I_mul (S.indicator 1))
  have e (z : ℂ) : S.indicator (1 : ℂ → ℝ) (Complex.I * (Complex.I * z)) =
      (Neg.neg ⁻¹' S).indicator 1 z := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rfl
  simp only [e] at h
  rwa [integral_indicator_one (hS.preimage measurable_neg), integral_indicator_one hS] at h

private lemma mem_disc_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a w : ℂ) :
    chordalDist a w ≤ √ℓ ↔ ‖a - w‖ ^ 2 ≤ ℓ * ((1 + ‖a‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [Real.le_sqrt (chordalDist_nonneg _ _) hℓ, chordalDist, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]

/-- At most half of the ring lies in a disc of measure `ℓ`. -/
private lemma le_measureReal_ringSet_diff {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 ≤ η)
    (h2 : ℓ + η ≤ 1 / 2) (a : ℂ) :
    η / 2 ≤ chordalMeasure.real (ringSet ℓ η \ {w | chordalDist a w ≤ √ℓ}) := by
  set R := centredDisc (ℓ + η) \ centredDisc ℓ with hR
  set D := {w | chordalDist a w ≤ √ℓ}
  have hRm : MeasurableSet R :=
    (measurableSet_centredDisc _).diff (measurableSet_centredDisc _)
  have hDm : MeasurableSet D := measurableSet_setOf_chordalDist_le a _
  have hRη : chordalMeasure.real R = η := by
    rw [hR, measureReal_sdiff (centredDisc_mono (by linarith)) (measurableSet_centredDisc _),
      chordalMeasure_centredDisc ⟨by linarith, by linarith⟩,
      chordalMeasure_centredDisc ⟨hℓ.le, by linarith⟩]
    ring
  have hsub : Neg.neg ⁻¹' (R ∩ D) ⊆ R \ D := by
    rintro z ⟨hzR, hzD⟩
    have hzR' : z ∈ R := by
      simpa only [hR, centredDisc, Set.mem_sdiff, mem_ofPred_eq, chordalDist_zero_sq, norm_neg]
        using hzR
    refine ⟨hzR', fun hz ↦ ?_⟩
    have h3 := (mem_disc_iff hℓ.le a z).1 hz
    have h4 := (mem_disc_iff hℓ.le a (-z)).1 hzD
    rw [norm_neg, sub_neg_eq_add] at h4
    have hpar := parallelogram_law_with_norm ℝ a z
    obtain ⟨hz1, hz2⟩ := hzR'
    rw [centredDisc, mem_ofPred_eq, chordalDist_zero_sq] at hz1 hz2
    set Z := ‖z‖ ^ 2
    set A := ‖a‖ ^ 2
    have : 0 ≤ Z := by positivity
    have hA0 : 0 ≤ A := by positivity
    have h5 : Z + A ≤ ℓ * ((1 + A) * (1 + Z)) := by linarith
    have h6 : (1 + Z)⁻¹ * (1 + Z) = 1 := inv_mul_cancel₀ (by positivity)
    set t := (1 + Z)⁻¹
    have ht0 : 0 < t := by positivity
    have h7 := mul_le_mul_of_nonneg_right h5 ht0.le
    have h8 : (Z + A) * t = (1 - t) + A * t := by linear_combination h6
    have h9 : ℓ * ((1 + A) * (1 + Z)) * t = ℓ * (1 + A) := by
      linear_combination (ℓ * (1 + A)) * h6
    rw [h8, h9] at h7
    have h10 : A * (ℓ - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA0 (by linarith)
    linarith [not_le.1 hz2]
  have h1 : chordalMeasure.real (R ∩ D) ≤ chordalMeasure.real (R \ D) := by
    rw [← chordalMeasure_neg (hRm.inter hDm)]
    exact measureReal_mono hsub
  have h3 := measureReal_inter_add_sdiff (μ := chordalMeasure) (s := R) hDm
  have h4 : chordalMeasure.real (R \ D) ≤ chordalMeasure.real (ringSet ℓ η \ D) :=
    measureReal_mono (sdiff_subset_sdiff_left subset_union_right)
  linarith

private lemma add_pow_add_sub_pow_le {b η : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (n : ℕ) :
    (η + b) ^ n + (-η + b) ^ n - 2 * b ^ n ∈ Icc 0 (2 ^ (n + 1) * η ^ 2) := by
  have h : (η + b) ^ n + (-η + b) ^ n - 2 * b ^ n = ∑ k ∈ Finset.range n,
      (η ^ (k + 1) + (-η) ^ (k + 1)) * (b ^ (n - (k + 1)) * n.choose (k + 1)) := by
    rw [add_pow, add_pow, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [two_mul, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm (k : ℕ) : η ^ (k + 1) + (-η) ^ (k + 1) ∈ Icc 0 (2 * η ^ 2) := by
    rcases Nat.even_or_odd (k + 1) with he | ho
    · rw [he.neg_pow, ← two_mul]
      have h2 : 2 ≤ k + 1 := by
        obtain ⟨j, hj⟩ := he
        omega
      exact ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη hη1 h2)
        zero_le_two⟩
    · rw [ho.neg_pow, add_neg_cancel]
      exact ⟨le_rfl, by positivity⟩
  rw [h]
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hterm k).1 (by positivity), ?_⟩
  have hsum : ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) ≤ 2 ^ n := by
    have h2 := Nat.sum_range_choose n
    rw [Finset.sum_range_succ'] at h2
    exact_mod_cast le_self_add.trans_eq h2
  refine (Finset.sum_le_sum (g := fun k ↦ 2 * η ^ 2 * (n.choose (k + 1) : ℝ))
    fun k _ ↦ ?_).trans ?_
  · exact mul_le_mul (hterm k).2 (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ hb hb1)) (by positivity) (by positivity)
  rw [← Finset.mul_sum, pow_succ]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  ring

private lemma deficit_ringSet_mem (N : ℕ) {ℓ η : ℝ} (hℓ : ℓ ∈ Ioo (0 : ℝ) (1 / 2))
    (hη : 0 ≤ η) (h1 : η ≤ ℓ) (h2 : ℓ + η ≤ 1 / 2) :
    deficit N 1 (ringSet ℓ η) ∈
      Icc 0 (2 ^ (N + 2) / (1 - (1 - ℓ) ^ (N + 1)) * η ^ 2) := by
  obtain ⟨hℓ0, _⟩ := hℓ
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (N + 1) * ∫ z in centredDisc s, density N 1 z ∂chordalMeasure =
        1 - (1 - s) ^ (N + 1) := by
    rw [← concentration_one_eq, concentration_centredDisc_one N hs]
  have hc0 : 0 < 1 - (1 - ℓ) ^ (N + 1) :=
    sub_pos.2 (pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero _))
  have hi : Integrable (density N 1) chordalMeasure := integrable_density (by simp)
  have hdef : deficit N 1 (ringSet ℓ η) =
      ((η + (1 - ℓ)) ^ (N + 1) + (-η + (1 - ℓ)) ^ (N + 1) - 2 * (1 - ℓ) ^ (N + 1)) /
        (1 - (1 - ℓ) ^ (N + 1)) := by
    rw [deficit, chordalMeasure_ringSet hη h1 (by linarith),
      concentration_centredDisc_one N ⟨hℓ0.le, by linarith⟩, concentration_one_eq,
      setIntegral_ringSet hη hi, mul_add, mul_sub, hG _ ⟨by linarith, by linarith⟩,
      hG _ ⟨by linarith, by linarith⟩, hG _ ⟨hℓ0.le, by linarith⟩, one_sub_div hc0.ne']
    ring_nf
  have h := add_pow_add_sub_pow_le (b := 1 - ℓ) (by linarith) (by linarith) hη
    (by linarith) (N + 1)
  rw [hdef]
  refine ⟨div_nonneg h.1 hc0.le, ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h.2 hc0.le

/-- In Proposition 1.1, `δ^(1/2)` cannot be replaced by `δ^α` with `α > 1/2`. -/
theorem asymmetry_exponent_sharp (N : ℕ) {ℓ α : ℝ} (hℓ : ℓ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα : 1 / 2 < α) :
    ¬ ∃ c : ℝ, ∀ Ω : Set ℂ, MeasurableSet Ω → chordalMeasure.real Ω = ℓ →
      asymmetry Ω ≤ c * deficit N 1 Ω ^ α := by
  rintro ⟨c, hc⟩
  obtain ⟨hℓ0, hℓ2⟩ := hℓ
  set K := 2 ^ (N + 2) / (1 - (1 - ℓ) ^ (N + 1))
  have hK : 0 ≤ K := div_nonneg (by positivity)
    (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith)))
  have key : ∀ᶠ η in 𝓝[>] (0 : ℝ), ℓ⁻¹ ≤ |c| * K ^ α * η ^ (2 * α - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hℓ0 (sub_pos.2 hℓ2))] with η hη
    have hη0 : 0 < η := hη.1
    have h1 : η ≤ ℓ := hη.2.le.trans (min_le_left _ _)
    have h2 : ℓ + η ≤ 1 / 2 := by linarith [hη.2.le.trans (min_le_right ℓ (1 / 2 - ℓ))]
    have hm : chordalMeasure.real (ringSet ℓ η) = ℓ :=
      chordalMeasure_ringSet hη0.le h1 (by linarith)
    have hasym : η / ℓ ≤ asymmetry (ringSet ℓ η) := by
      refine (asymmetry_bounds (measurableSet_ringSet ℓ η) (by rw [hm]; exact hℓ0)
        (by rw [hm]; linarith)).2 _ fun a ↦ ?_
      rw [hm]
      refine div_le_div_of_nonneg_right ?_ hℓ0.le
      linarith [le_measureReal_ringSet_diff hℓ0 hη0.le h2 a]
    have hδ := deficit_ringSet_mem N ⟨hℓ0, hℓ2⟩ hη0.le h1 h2
    have h : η / ℓ ≤ |c| * (K ^ α * η ^ (2 * α)) := by
      refine hasym.trans ((hc _ (measurableSet_ringSet ℓ η) hm).trans ?_)
      refine (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg hδ.1 _)).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
      refine (Real.rpow_le_rpow hδ.1 hδ.2 (by linarith)).trans_eq ?_
      rw [Real.mul_rpow hK (sq_nonneg _), ← Real.rpow_natCast_mul hη0.le, Nat.cast_ofNat]
    have e : η ^ (2 * α) = η ^ (2 * α - 1) * η := by
      rw [← Real.rpow_add_one hη0.ne', sub_add_cancel]
    refine le_of_mul_le_mul_right ?_ hη0
    rw [inv_mul_eq_div]
    refine h.trans_eq ?_
    rw [e]
    ring
  have hlim : Tendsto (fun η : ℝ ↦ |c| * K ^ α * η ^ (2 * α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (2 * α - 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith : (2 * α - 1) ≠ 0)] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul (|c| * K ^ α)
  exact (ge_of_tendsto hlim key).not_gt (inv_pos.2 hℓ0)

end ConcStab
