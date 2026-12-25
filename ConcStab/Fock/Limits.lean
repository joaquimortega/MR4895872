/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Fock.Basic
public import ConcStab.Concentration
import ConcStab.Fock.MZFockHilbert

/-!
# The limit `N → ∞` (Lemmas 4.1, 4.2, 4.3)
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology Pointwise

namespace ConcStab

variable {P : ℂ[X]} {Ω : Set ℂ}

/-! ### The change of variables -/

/-- `√(N/π) √(π/N) = 1`. -/
private lemma sqrt_div_mul_sqrt_div {N : ℕ} (hN : N ≠ 0) :
    √((N : ℝ) / Real.pi) * √(Real.pi / N) = 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ Real.pi_ne_zero, div_self this,
    Real.sqrt_one]

/-- `Ω^N` as a dilate of `Ω`. -/
private lemma rescaleSet_eq_smul (N : ℕ) (Ω : Set ℂ) : rescaleSet N Ω = √(Real.pi / N) • Ω := by
  unfold rescaleSet
  rw [← image_smul]
  simp only [Complex.real_smul]

/-- The change of variables `z = √(π/N) w`. -/
theorem integral_rescale {N : ℕ} (hN : N ≠ 0) (F : ℂ → ℝ) (Ω : Set ℂ) :
    (N : ℝ) * ∫ z in rescaleSet N Ω, F ((√(N / Real.pi) : ℝ) * z) ∂chordalMeasure =
      ∫ w in Ω, F w / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hc : (0 : ℝ) < √(Real.pi / N) := Real.sqrt_pos.2 (by positivity)
  have hc2 : √(Real.pi / N) ^ 2 = Real.pi / N := Real.sq_sqrt (by positivity)
  set G : ℂ → ℝ := fun z ↦
    1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2) * F ((√(N / Real.pi) : ℝ) * z)
  have h := Measure.setIntegral_comp_smul_of_pos volume G Ω hc
  rw [Complex.finrank_real_complex, hc2, smul_eq_mul, inv_div, ← rescaleSet_eq_smul] at h
  have h' : ∫ z in rescaleSet N Ω, G z = Real.pi / N * ∫ w in Ω, G (√(Real.pi / N) • w) := by
    rw [h]; field_simp
  rw [setIntegral_chordalMeasure, h', ← mul_assoc, mul_div_cancel₀ _ hN',
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have h1 : ((√(N / Real.pi) : ℝ) : ℂ) * (√(Real.pi / N) • w) = w := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, sqrt_div_mul_sqrt_div hN,
      Complex.ofReal_one, one_mul]
  have h2 : ‖√(Real.pi / N) • w‖ ^ 2 = Real.pi * ‖w‖ ^ 2 / N := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, hc2]; ring
  simp only [G, h1, h2]
  field_simp

/-! ### Norms and inner products -/

/-- `zʲ z̄ᵏ e^{-π|z|²}` is integrable. -/
private lemma integrable_monomial_mul (j k : ℕ) :
    Integrable fun z : ℂ ↦ z ^ j * conj (z ^ k) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) := by
  have h (n : ℕ) : Integrable fun z : ℂ ↦ fockDensity (fun z ↦ z ^ n) z := by
    simpa using (memFock_polynomial (X ^ n)).integrable
  refine ((h j).add (h k)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Pi.add_apply, fockDensity, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  nlinarith [sq_nonneg (‖z ^ j‖ - ‖z ^ k‖), norm_nonneg (z ^ j), norm_nonneg (z ^ k)]

/-- The monomials are orthogonal in `ℱ²`, with `‖zᵏ‖² = k! / πᵏ`. -/
private lemma integral_monomial_mul (j k : ℕ) :
    ∫ z : ℂ, z ^ j * conj (z ^ k) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) =
      if j = k then ((k.factorial / Real.pi ^ k : ℝ) : ℂ) else 0 := by
  set cj : ℝ := √(Real.pi ^ j / j.factorial)
  set ck : ℝ := √(Real.pi ^ k / k.factorial)
  have hcj : cj ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hck : ck ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h := MZFock.integral_monomialFock_mul_conj j k
  have he : ∫ z, MZFock.monomialFock j z * conj (MZFock.monomialFock k z) *
        Real.exp (-(Real.pi * ‖z‖ ^ 2)) =
      (cj * ck : ℂ) * ∫ z : ℂ, z ^ j * conj (z ^ k) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [MZFock.monomialFock, map_mul, Complex.conj_ofReal, neg_mul, cj, ck]
    ring
  rw [he] at h
  have h0 : (cj * ck : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero hcj hck
  rw [← mul_right_inj' h0, h]
  split_ifs with hjk
  · subst hjk
    have : (cj : ℂ) * cj = ((Real.pi ^ j / j.factorial : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (show 0 ≤ Real.pi ^ j / j.factorial by positivity)
    have hck' : (ck : ℂ) = cj := rfl
    rw [hck', this, ← Complex.ofReal_mul, div_mul_div_comm, mul_comm (Real.pi ^ j),
      div_self (by positivity), Complex.ofReal_one]
  · rw [mul_zero]

/-- The inner product of `ℱ²` of two polynomials, in terms of the coefficients. -/
private lemma integral_polynomial_mul (P Q : ℂ[X]) {M : ℕ} (hP : P.natDegree < M)
    (hQ : Q.natDegree < M) :
    ∫ z, P.eval z * conj (Q.eval z) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) =
      ∑ n ∈ Finset.range M,
        P.coeff n * conj (Q.coeff n) * ((n.factorial / Real.pi ^ n : ℝ) : ℂ) := by
  have he (z : ℂ) : P.eval z * conj (Q.eval z) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, (P.coeff j * conj (Q.coeff k)) *
        (z ^ j * conj (z ^ k) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ)) := by
    rw [eval_eq_sum_range' hP, eval_eq_sum_range' hQ, map_sum, Finset.sum_mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul]
    ring
  simp only [he]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_monomial_mul j k).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (integrable_monomial_mul j k).const_mul _]
  simp only [integral_const_mul, integral_monomial_mul]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [ite_eq_right hk.symm, mul_zero])
    (fun h ↦ absurd hj h), ite_eq_left rfl]

/-- The coefficients of `P^N`. -/
private lemma coeff_rescale (N : ℕ) (P : ℂ[X]) (n : ℕ) :
    (rescale N P).coeff n = P.coeff n * ((√(N / Real.pi) : ℝ) : ℂ) ^ n :=
  comp_C_mul_X_coeff

/-- Rescaling does not raise the degree. -/
private lemma natDegree_rescale_le (N : ℕ) (P : ℂ[X]) :
    (rescale N P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
    rw [coeff_rescale, coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- `(N/π)ⁿ / (N choose n) → n! / πⁿ`. -/
private lemma tendsto_pow_div_choose (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) / Real.pi) ^ n / N.choose n) atTop
      (𝓝 (n.factorial / Real.pi ^ n)) := by
  have h := isEquivalent_choose n
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ n / n.factorial ≠ 0 := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    exact div_ne_zero (pow_ne_zero _ this) (by positivity)
  have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hne).1 h).inv₀ one_ne_zero
  have h2 := h1.const_mul ((n.factorial : ℝ) / Real.pi ^ n)
  rw [inv_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop n] with N hN hn
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hc : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, div_pow]
  field_simp

/-- **Lemma 4.1.** -/
theorem lemma4_1 (P Q : ℂ[X]) :
    Tendsto (fun N : ℕ ↦ polyInner N (rescale N P) (rescale N Q)) atTop
      (𝓝 (∫ z, P.eval z * conj (Q.eval z) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ))) := by
  set M := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < M := by omega
  have hQ : Q.natDegree < M := by omega
  rw [integral_polynomial_mul P Q hP hQ]
  have h : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range M, P.coeff n * conj (Q.coeff n) *
      (((N / Real.pi) ^ n / N.choose n : ℝ) : ℂ)) atTop
      (𝓝 (∑ n ∈ Finset.range M, P.coeff n * conj (Q.coeff n) *
        ((n.factorial / Real.pi ^ n : ℝ) : ℂ))) :=
    tendsto_finsetSum _ fun n _ ↦
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_pow_div_choose n)).const_mul _
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [polyInner_eq_sum ((natDegree_rescale_le N P).trans (by omega))
    ((natDegree_rescale_le N Q).trans (by omega))]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_).trans
    (Finset.sum_congr rfl fun n _ ↦ ?_)
  · rw [Finset.mem_range, not_lt] at hn
    simp [coeff_eq_zero_of_natDegree_lt (hP.trans_le hn)]
  · have hc : ((√(N / Real.pi) : ℝ) : ℂ) ^ n * ((√(N / Real.pi) : ℝ) : ℂ) ^ n =
        (((N : ℝ) / Real.pi) ^ n : ℝ) := by
      rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        ← Complex.ofReal_pow]
    rw [coeff_rescale, coeff_rescale, map_mul, map_pow, Complex.conj_ofReal, mul_mul_mul_comm,
      hc, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_assoc]

/-- **Lemma 4.1**, for the norms. -/
theorem lemma4_1_norm (P : ℂ[X]) :
    Tendsto (fun N : ℕ ↦ polyNorm N (rescale N P)) atTop (𝓝 (fockNorm fun z ↦ P.eval z)) := by
  have h := (Complex.continuous_re.tendsto _).comp (lemma4_1 P P)
  have h1 : (∫ z, P.eval z * conj (P.eval z) * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ)) =
      ((∫ z, fockDensity (fun z ↦ P.eval z) z : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [Complex.mul_conj', fockDensity]
    push_cast
    rfl
  rw [h1, Complex.ofReal_re] at h
  refine h.sqrt.congr fun N ↦ ?_
  rw [Function.comp_apply, polyInner_self, Complex.ofReal_re]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

/-! ### The measures of the rescaled sets -/

/-- `N m(A^N) = ∫_A (1 + π|w|²/N)^(-2) dw`. -/
private lemma natCast_mul_measureReal_rescaleSet {N : ℕ} (hN : N ≠ 0) (A : Set ℂ) :
    N * chordalMeasure.real (rescaleSet N A) =
      ∫ w in A, 1 / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2 := by
  have h := integral_rescale hN (fun _ ↦ 1) A
  rwa [setIntegral_const, smul_eq_mul, mul_one] at h

/-- The weight of the change of variables tends to `1`. -/
private lemma tendsto_weight (w : ℂ) :
    Tendsto (fun N : ℕ ↦ (1 : ℝ) / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2) atTop (𝓝 1) := by
  have := tendsto_const_div_atTop_nhds_zero_nat (Real.pi * ‖w‖ ^ 2)
  simpa using ((this.const_add 1).pow 2).inv₀ (by norm_num)

/-- The weight of the change of variables is at most `1`. -/
private lemma norm_weight_le (N : ℕ) (w : ℂ) :
    ‖(1 : ℝ) / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2‖ ≤ 1 := by
  have : (1 : ℝ) ≤ (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ this (by positivity)

/-- Dominated convergence for the sets: if `A_k ⊆ D` and the sets `A_k` converge to `B` almost
everywhere, then `N_k m(A_k^{N_k}) → |B|`. -/
private lemma tendsto_mul_measureReal_of_ae {Nk : ℕ → ℕ} (hNk : Tendsto Nk atTop atTop)
    {A : ℕ → Set ℂ} {B D : Set ℂ} (hA : ∀ k, MeasurableSet (A k)) (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hDfin : volume D ≠ ⊤) (hsub : ∀ᶠ k in atTop, A k ⊆ D)
    (hlim : ∀ᵐ w, ∀ᶠ k in atTop, (w ∈ A k ↔ w ∈ B)) :
    Tendsto (fun k ↦ (Nk k : ℝ) * chordalMeasure.real (rescaleSet (Nk k) (A k))) atTop
      (𝓝 (volume.real B)) := by
  have h : Tendsto (fun k ↦ ∫ w, (A k).indicator
      (fun w ↦ (1 : ℝ) / (1 + Real.pi * ‖w‖ ^ 2 / Nk k) ^ 2) w) atTop
      (𝓝 (∫ w, B.indicator (fun _ ↦ (1 : ℝ)) w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (D.indicator fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun k ↦ ?_) ?_ ?_ ?_
    · exact (Measurable.indicator (by fun_prop) (hA k)).aestronglyMeasurable
    · filter_upwards [hsub] with k hk
      refine ae_of_all _ fun w ↦ ?_
      rw [norm_indicator_eq_indicator_norm]
      exact (indicator_le_indicator (norm_weight_le _ _)).trans
        (indicator_le_indicator_of_subset hk (fun _ ↦ zero_le_one) w)
    · exact (integrable_indicator_iff hD).2 (integrableOn_const hDfin)
    · filter_upwards [hlim] with w hw
      by_cases h : w ∈ B
      · rw [indicator_of_mem h]
        refine ((tendsto_weight w).comp hNk).congr' ?_
        filter_upwards [hw] with k hk
        rw [indicator_of_mem (hk.2 h)]
        rfl
      · rw [indicator_of_notMem h]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hw] with k hk
        rw [indicator_of_notMem (mt hk.1 h)]
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hNk.eventually_ne_atTop 0] with k hk
  rw [integral_indicator (hA k), natCast_mul_measureReal_rescaleSet hk]

/-- `N m(Ω^N) → |Ω|`. -/
theorem tendsto_mul_chordalMeasure_rescaleSet (hfin : volume Ω ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ N * chordalMeasure.real (rescaleSet N Ω)) atTop (𝓝 (volume.real Ω)) := by
  have hF : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin.lt_top⟩
  have h2 : Tendsto (fun N : ℕ ↦ ∫ w in Ω, (1 : ℝ) / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2) atTop
      (𝓝 (∫ _ in Ω, (1 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun N ↦ (by fun_prop : Measurable _).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ ae_of_all _ (norm_weight_le N)) (ae_of_all _ tendsto_weight)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [natCast_mul_measureReal_rescaleSet hN]

/-- `m(Ω^N) → 0`. -/
theorem tendsto_chordalMeasure_rescaleSet (hfin : volume Ω ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ chordalMeasure.real (rescaleSet N Ω)) atTop (𝓝 0) := by
  refine ((tendsto_mul_chordalMeasure_rescaleSet hfin).div_atTop
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [mul_div_cancel_left₀ _ this]

/-- **Lemma 4.2**, first limit. -/
theorem lemma4_2 (hfin : volume Ω ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ (1 - chordalMeasure.real (rescaleSet N Ω)) ^ (N + 1)) atTop
      (𝓝 (Real.exp (-volume.real Ω))) := by
  have h := tendsto_mul_chordalMeasure_rescaleSet hfin
  have h0 := tendsto_chordalMeasure_rescaleSet hfin
  have h1 := Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun N : ℕ ↦ -chordalMeasure.real (rescaleSet N Ω)) (t := -volume.real Ω)
    (by simpa only [mul_neg] using h.neg)
  have h2 := h1.mul (h0.const_sub 1)
  rw [sub_zero, mul_one] at h2
  refine h2.congr fun N ↦ ?_
  rw [← sub_eq_add_neg, pow_succ]

/-! ### The asymmetry -/

/-- The rescaled sets of a measurable set are measurable. -/
theorem measurableSet_rescaleSet {N : ℕ} (hN : N ≠ 0) {A : Set ℂ} (hA : MeasurableSet A) :
    MeasurableSet (rescaleSet N A) := by
  rw [rescaleSet_eq_smul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  exact hA.const_smul₀ _

/-- The disc of centre `a` in the coordinate `w = √(N/π) z`, for the measure `m`. -/
private def scaledDisc (N : ℕ) (m : ℝ) (a : ℂ) : Set ℂ :=
  {w | Real.pi * ‖a - w‖ ^ 2 ≤
    (N * m) * (1 + Real.pi * ‖a‖ ^ 2 / N) * (1 + Real.pi * ‖w‖ ^ 2 / N)}

/-- `scaledDisc` is measurable. -/
private lemma measurableSet_scaledDisc (N : ℕ) (m : ℝ) (a : ℂ) :
    MeasurableSet (scaledDisc N m a) :=
  measurableSet_le (by fun_prop) (by fun_prop)

/-- The part of `Ω^N` outside a chordal disc, in the coordinate `w`. -/
private lemma rescaleSet_diff_disc {N : ℕ} (hN : N ≠ 0) {m : ℝ} (hm : 0 ≤ m) (Ω : Set ℂ)
    (a : ℂ) :
    rescaleSet N Ω \ {w | chordalDist (((√(Real.pi / N) : ℝ) : ℂ) * a) w ≤ √m} =
      rescaleSet N (Ω \ scaledDisc N m a) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hc2 : √(Real.pi / N) ^ 2 = Real.pi / N := Real.sq_sqrt (by positivity)
  unfold rescaleSet
  rw [image_sdiff_preimage.symm]
  congr 1
  congr 1
  ext w
  have hn (v : ℂ) : ‖((√(Real.pi / N) : ℝ) : ℂ) * v‖ ^ 2 = Real.pi * ‖v‖ ^ 2 / N := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hc2]
    ring
  change chordalDist _ _ ≤ √m ↔ _ ≤ _
  rw [Real.le_sqrt (chordalDist_nonneg _ _) hm, chordalDist, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity),
    ← mul_sub, hn, hn, hn]
  rw [div_le_iff₀ hN']
  have : m * ((1 + Real.pi * ‖a‖ ^ 2 / N) * (1 + Real.pi * ‖w‖ ^ 2 / N)) * N =
      N * m * (1 + Real.pi * ‖a‖ ^ 2 / N) * (1 + Real.pi * ‖w‖ ^ 2 / N) := by ring
  rw [this]

/-- Circles are null sets. -/
private lemma ae_pi_mul_norm_sub_sq_ne {V : ℝ} (a : ℂ) :
    ∀ᵐ w : ℂ, Real.pi * ‖a - w‖ ^ 2 ≠ V := by
  refine measure_mono_null (t := Metric.sphere a √(V / Real.pi)) (fun w hw ↦ ?_)
    (Measure.addHaar_sphere _ _ _)
  rw [mem_compl_iff, mem_ofPred_eq, not_not] at hw
  rw [mem_sphere_iff_norm, norm_sub_rev, ← hw, mul_div_cancel_left₀ _ Real.pi_ne_zero,
    Real.sqrt_sq (norm_nonneg _)]

/-- The Euclidean disc of area `V`. -/
private lemma mem_closedBall_iff_pi_mul {V : ℝ} (hV : 0 < V) (a w : ℂ) :
    w ∈ Metric.closedBall a √(V / Real.pi) ↔ Real.pi * ‖a - w‖ ^ 2 ≤ V := by
  rw [mem_closedBall_iff_norm, norm_sub_rev, Real.le_sqrt (norm_nonneg _) (by positivity),
    le_div_iff₀ Real.pi_pos, mul_comm]

section Limit

variable {Nk : ℕ → ℕ} (hNk : Tendsto Nk atTop atTop) {m : ℕ → ℝ} {V : ℝ}
  (hm : Tendsto (fun k ↦ Nk k * m k) atTop (𝓝 V)) {a : ℕ → ℂ}
include hNk hm

/-- If the centres converge, the discs converge to a Euclidean disc. -/
private lemma tendsto_diff_scaledDisc (hV : 0 < V) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    {b : ℂ} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun k ↦ (Nk k : ℝ) * chordalMeasure.real
        (rescaleSet (Nk k) (Ω \ scaledDisc (Nk k) (m k) (a k)))) atTop
      (𝓝 (volume.real (Ω \ Metric.closedBall b √(V / Real.pi)))) := by
  refine tendsto_mul_measureReal_of_ae hNk
    (fun k ↦ hΩ.diff (measurableSet_scaledDisc _ _ _))
    (hΩ.diff measurableSet_closedBall) hΩ hfin (Eventually.of_forall fun k ↦ sdiff_subset) ?_
  filter_upwards [ae_pi_mul_norm_sub_sq_ne b] with w hw
  have hl : Tendsto (fun k ↦ Real.pi * ‖a k - w‖ ^ 2) atTop (𝓝 (Real.pi * ‖b - w‖ ^ 2)) :=
    (((ha.sub_const w).norm).pow 2).const_mul _
  have hq {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
      Tendsto (fun k ↦ 1 + Real.pi * c k / Nk k) atTop (𝓝 1) := by
    have := (hc.const_mul Real.pi).div_atTop (tendsto_natCast_atTop_atTop.comp hNk)
    simpa using this.const_add 1
  have hr : Tendsto (fun k ↦ (Nk k * m k) * (1 + Real.pi * ‖a k‖ ^ 2 / Nk k) *
      (1 + Real.pi * ‖w‖ ^ 2 / Nk k)) atTop (𝓝 V) := by
    simpa using (hm.mul (hq (ha.norm.pow 2))).mul (hq (tendsto_const_nhds (x := ‖w‖ ^ 2)))
  have key : ∀ᶠ k in atTop, (w ∈ scaledDisc (Nk k) (m k) (a k) ↔
      w ∈ Metric.closedBall b √(V / Real.pi)) := by
    rw [mem_closedBall_iff_pi_mul hV]
    rcases hw.lt_or_gt with h | h
    · filter_upwards [hl.eventually_lt hr h] with k hk
      exact iff_of_true hk.le h.le
    · filter_upwards [hr.eventually_lt hl h] with k hk
      exact iff_of_false hk.not_ge h.not_ge
  filter_upwards [key] with k hk
  rw [Set.mem_sdiff, Set.mem_sdiff, hk]

/-- If the centres go to infinity, the discs leave every point. -/
private lemma tendsto_diff_scaledDisc_of_norm (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (ha : Tendsto (fun k ↦ ‖a k‖) atTop atTop) :
    Tendsto (fun k ↦ (Nk k : ℝ) * chordalMeasure.real
        (rescaleSet (Nk k) (Ω \ scaledDisc (Nk k) (m k) (a k)))) atTop
      (𝓝 (volume.real Ω)) := by
  refine tendsto_mul_measureReal_of_ae hNk
    (fun k ↦ hΩ.diff (measurableSet_scaledDisc _ _ _))
    hΩ hΩ hfin (Eventually.of_forall fun k ↦ sdiff_subset) (ae_of_all _ fun w ↦ ?_)
  have hN : Tendsto (fun k ↦ (Nk k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hNk
  have hinv : Tendsto (fun k ↦ ‖a k‖⁻¹) atTop (𝓝 0) := ha.inv_tendsto_atTop
  have hl : Tendsto (fun k ↦ Real.pi * (‖a k - w‖ * ‖a k‖⁻¹) ^ 2) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun k ↦ ‖a k - w‖ * ‖a k‖⁻¹) atTop (𝓝 1) := by
      have h0 := hinv.const_mul ‖w‖
      rw [mul_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.const_sub 1)
        (by simpa using h0.const_add 1) ?_ ?_
      all_goals
        filter_upwards [ha.eventually_gt_atTop 0] with k hk
        have e1 := norm_sub_norm_le (a k) w
        have e2 := norm_sub_le (a k) w
        rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      · rw [one_sub_div hk.ne']
        exact div_le_div_of_nonneg_right e1 hk.le
      · rw [one_add_div hk.ne']
        exact div_le_div_of_nonneg_right e2 hk.le
    simpa using (h1.pow 2).const_mul Real.pi
  have hr : Tendsto (fun k ↦ (Nk k * m k) * ((‖a k‖⁻¹) ^ 2 + Real.pi / Nk k) *
      (1 + Real.pi * ‖w‖ ^ 2 / Nk k)) atTop (𝓝 0) := by
    have h1 := (hinv.pow 2).add ((tendsto_const_nhds (x := Real.pi)).div_atTop hN)
    have h2 := ((tendsto_const_nhds (x := Real.pi * ‖w‖ ^ 2)).div_atTop hN).const_add 1
    simpa using (hm.mul h1).mul h2
  have key : ∀ᶠ k in atTop, w ∉ scaledDisc (Nk k) (m k) (a k) := by
    filter_upwards [hr.eventually_lt hl Real.pi_pos, ha.eventually_gt_atTop 0] with k hk hk0 hmem
    refine hk.not_ge ?_
    have h := mul_le_mul_of_nonneg_right
      (show Real.pi * ‖a k - w‖ ^ 2 ≤ _ from hmem) (sq_nonneg ‖a k‖⁻¹)
    refine le_of_eq_of_le (by ring) (h.trans_eq ?_)
    field_simp
  filter_upwards [key] with k hk
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hk⟩⟩

end Limit

/-- The asymmetry `𝒜(Ω)` is the infimum over the discs of the same area. -/
private lemma lebAsymmetry_bounds (h0 : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    (∀ a, lebAsymmetry Ω ≤ 2 * volume.real
      (Ω \ Metric.closedBall a √(volume.real Ω / Real.pi)) / volume.real Ω) ∧
    ∀ b, (∀ a, b ≤ 2 * volume.real
      (Ω \ Metric.closedBall a √(volume.real Ω / Real.pi)) / volume.real Ω) →
      b ≤ lebAsymmetry Ω := by
  set V := volume.real Ω with hVdef
  have hV0 : 0 < V := ENNReal.toReal_pos h0.ne' hfin
  have hball (a : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
      volume (Metric.closedBall a ρ) = ENNReal.ofReal (ρ ^ 2 * Real.pi) := by
    rw [Complex.volume_closedBall, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hρ,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hρ0 : √(V / Real.pi) ^ 2 * Real.pi = V := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ Real.pi_ne_zero]
  have hvol (a : ℂ) : volume (Metric.closedBall a √(V / Real.pi)) = volume Ω := by
    rw [hball a (Real.sqrt_nonneg _), hρ0, hVdef, ofReal_measureReal hfin]
  have hmem (a : ℂ) : 2 * volume.real (Ω \ Metric.closedBall a √(V / Real.pi)) / V ∈
      {x | ∃ z ρ, volume (Metric.closedBall z ρ) = volume Ω ∧
        x = 2 * volume.real (Ω \ Metric.closedBall z ρ) / volume.real Ω} :=
    ⟨a, _, hvol a, rfl⟩
  refine ⟨fun a ↦ csInf_le ⟨0, ?_⟩ (hmem a), fun b hb ↦ le_csInf ⟨_, hmem 0⟩ ?_⟩
  · rintro x ⟨z, ρ, -, rfl⟩
    positivity
  · rintro x ⟨z, ρ, h, rfl⟩
    have hρ : 0 ≤ ρ := by
      by_contra hneg
      rw [Metric.closedBall_eq_empty.2 (not_le.1 hneg), measure_empty] at h
      exact h0.ne h
    rw [hball z hρ, ← ofReal_measureReal hfin, ← hVdef,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) hV0.le] at h
    have : ρ = √(V / Real.pi) := by
      rw [← h, mul_div_cancel_right₀ _ Real.pi_ne_zero, Real.sqrt_sq hρ]
    rw [this]
    exact hb z

/-- `asymmetry` of `Ω^N` in terms of the discs in the coordinate `w`. -/
private lemma two_mul_measureReal_diff_disc {N : ℕ} (hN : N ≠ 0) (Ω : Set ℂ) (a : ℂ) :
    2 * chordalMeasure.real (rescaleSet N Ω \
        {w | chordalDist (((√(Real.pi / N) : ℝ) : ℂ) * a) w ≤
          √(chordalMeasure.real (rescaleSet N Ω))}) /
        chordalMeasure.real (rescaleSet N Ω) =
      2 * (N * chordalMeasure.real (rescaleSet N
          (Ω \ scaledDisc N (chordalMeasure.real (rescaleSet N Ω)) a))) /
        (N * chordalMeasure.real (rescaleSet N Ω)) := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [rescaleSet_diff_disc hN measureReal_nonneg, mul_left_comm, mul_div_mul_left _ _ this]

/-- Eventually `0 < m(Ω^N) < 1`. -/
theorem eventually_chordalMeasure_rescaleSet_mem (h0 : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    ∀ᶠ N : ℕ in atTop, N ≠ 0 ∧ 0 < chordalMeasure.real (rescaleSet N Ω) ∧
      chordalMeasure.real (rescaleSet N Ω) < 1 := by
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_mul_chordalMeasure_rescaleSet hfin).eventually_const_lt
      (ENNReal.toReal_pos h0.ne' hfin),
    (tendsto_chordalMeasure_rescaleSet hfin).eventually_lt_const one_pos] with N hN h1 h2
  exact ⟨hN, pos_of_mul_pos_right h1 (Nat.cast_nonneg N), h2⟩

/-- The lower bound of the limit in Lemma 4.2, by compactness in the centres of the discs. -/
private lemma eventually_lt_asymmetry_rescaleSet (hΩ : MeasurableSet Ω) (h0 : 0 < volume Ω)
    (hfin : volume Ω ≠ ⊤) {b : ℝ} (hb : b < lebAsymmetry Ω) :
    ∀ᶠ N : ℕ in atTop, b < asymmetry (rescaleSet N Ω) := by
  set V := volume.real Ω
  have hV : 0 < V := ENNReal.toReal_pos h0.ne' hfin
  set m : ℕ → ℝ := fun N ↦ chordalMeasure.real (rescaleSet N Ω)
  have hm : Tendsto (fun N : ℕ ↦ N * m N) atTop (𝓝 V) :=
    tendsto_mul_chordalMeasure_rescaleSet hfin
  have hL := lebAsymmetry_bounds h0 hfin
  by_contra hcon
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hcon).and_eventually
    (eventually_chordalMeasure_rescaleSet_mem h0 hfin))
  have hex (k : ℕ) : ∃ a : ℂ, 2 * (φ k * chordalMeasure.real
      (rescaleSet (φ k) (Ω \ scaledDisc (φ k) (m (φ k)) a))) / (φ k * m (φ k)) ≤ b' := by
    obtain ⟨hle, hN, hm1, hm2⟩ := hP k
    by_contra h
    push Not at h
    refine hle (hbb'.trans_le ((asymmetry_bounds
      (measurableSet_rescaleSet hN hΩ) hm1 hm2).2 b' fun z ↦ ?_))
    have hc : (((√(Real.pi / φ k) : ℝ)) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < φ k := by exact_mod_cast Nat.pos_of_ne_zero hN
      exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have := (h (z / ((√(Real.pi / φ k) : ℝ) : ℂ))).le
    rwa [← two_mul_measureReal_diff_disc hN, mul_div_cancel₀ _ hc] at this
  choose a ha using hex
  have hsub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (T : ℝ)
      (h : Tendsto (fun k ↦ (φ (ψ k) : ℝ) * chordalMeasure.real (rescaleSet (φ (ψ k))
        (Ω \ scaledDisc (φ (ψ k)) (m (φ (ψ k))) (a (ψ k))))) atTop (𝓝 T)) :
      2 * T / V ≤ b' :=
    le_of_tendsto' ((h.const_mul 2).div (hm.comp (hφ.comp hψ).tendsto_atTop) hV.ne')
      fun k ↦ ha (ψ k)
  by_cases hinf : Tendsto (fun k ↦ ‖a k‖) atTop atTop
  · have h := hsub id strictMono_id V (tendsto_diff_scaledDisc_of_norm hφ.tendsto_atTop
      (hm.comp hφ.tendsto_atTop) hΩ hfin hinf)
    have h2 : lebAsymmetry Ω ≤ 2 := by
      refine (hL.1 0).trans ?_
      rw [div_le_iff₀ hV]
      exact mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset hfin) zero_le_two
    rw [mul_div_cancel_right₀ _ hV.ne'] at h
    linarith
  · obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ k in atTop, a k ∈ Metric.closedBall (0 : ℂ) R := by
      rw [tendsto_atTop] at hinf
      push Not at hinf
      obtain ⟨R, hR⟩ := hinf
      exact ⟨R, hR.mono fun k hk ↦ by simpa using hk.le⟩
    obtain ⟨c, -, ψ, hψ, hc⟩ := tendsto_subseq_of_frequently_bounded
      Metric.isBounded_closedBall hR
    have h := hsub ψ hψ _ (tendsto_diff_scaledDisc (hφ.comp hψ).tendsto_atTop
      (hm.comp (hφ.comp hψ).tendsto_atTop) hV hΩ hfin hc)
    exact absurd ((hL.1 c).trans h) hb'.not_ge

/-- **Lemma 4.2**, second limit. -/
theorem lemma4_2_asymmetry (hΩ : MeasurableSet Ω) (h0 : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ asymmetry (rescaleSet N Ω)) atTop (𝓝 (lebAsymmetry Ω)) := by
  set V := volume.real Ω
  have hV : 0 < V := ENNReal.toReal_pos h0.ne' hfin
  set m : ℕ → ℝ := fun N ↦ chordalMeasure.real (rescaleSet N Ω)
  have hm : Tendsto (fun N : ℕ ↦ N * m N) atTop (𝓝 V) :=
    tendsto_mul_chordalMeasure_rescaleSet hfin
  have hgood : ∀ᶠ N : ℕ in atTop, N ≠ 0 ∧ 0 < m N ∧ m N < 1 :=
    eventually_chordalMeasure_rescaleSet_mem h0 hfin
  have hL := lebAsymmetry_bounds h0 hfin
  rw [tendsto_order]
  constructor
  swap
  · intro b hb
    obtain ⟨a, ha⟩ : ∃ a, 2 * volume.real (Ω \ Metric.closedBall a √(V / Real.pi)) / V < b := by
      by_contra h
      push Not at h
      exact hb.not_ge (hL.2 b h)
    have hlim := ((tendsto_diff_scaledDisc tendsto_id hm hV hΩ hfin
      (tendsto_const_nhds (x := a))).const_mul 2).div hm hV.ne'
    filter_upwards [hlim.eventually_lt_const ha, hgood] with N h1 ⟨hN, hm1, hm2⟩
    refine lt_of_le_of_lt ?_ h1
    exact ((asymmetry_bounds (measurableSet_rescaleSet hN hΩ) hm1 hm2).1 _).trans_eq
      (two_mul_measureReal_diff_disc hN Ω a)
  exact fun b hb ↦ eventually_lt_asymmetry_rescaleSet hΩ h0 hfin hb

/-! ### The densities in the coordinate `w` -/

/-- The density of `rescale N P` in the coordinate `w = √(N/π) z`. -/
private noncomputable def scaledDensity (P : ℂ[X]) (N : ℕ) (w : ℂ) : ℝ :=
  ‖P.eval w‖ ^ 2 / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ N

/-- The density is nonnegative. -/
private lemma scaledDensity_nonneg (P : ℂ[X]) (N : ℕ) (w : ℂ) : 0 ≤ scaledDensity P N w := by
  unfold scaledDensity; positivity

/-- The density is continuous. -/
private lemma continuous_scaledDensity (P : ℂ[X]) (N : ℕ) : Continuous (scaledDensity P N) := by
  unfold scaledDensity
  exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by positivity

/-- The density of `P^N` in the coordinate `w`. -/
private lemma density_rescale {N : ℕ} (hN : N ≠ 0) (P : ℂ[X]) (z : ℂ) :
    density N (rescale N P) z = scaledDensity P N ((√(N / Real.pi) : ℝ) * z) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h : Real.pi * ‖((√(N / Real.pi) : ℝ) : ℂ) * z‖ ^ 2 / N = ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  rw [density, scaledDensity, h, rescale, eval_comp, eval_mul, eval_C, eval_X]

/-- The densities tend to the density of `ℱ²`. -/
private lemma tendsto_scaledDensity (P : ℂ[X]) (w : ℂ) :
    Tendsto (fun N ↦ scaledDensity P N w) atTop (𝓝 (fockDensity (fun z ↦ P.eval z) w)) := by
  have h := (tendsto_const_nhds (x := ‖P.eval w‖ ^ 2)).div
    (Real.tendsto_one_add_div_pow_exp (Real.pi * ‖w‖ ^ 2)) (Real.exp_pos _).ne'
  rw [fockDensity, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact h

/-- A bound of the densities that does not depend on `N`. -/
private lemma exists_scaledDensity_le (P : ℂ[X]) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ w, scaledDensity P N w ≤ C / (1 + ‖w‖ ^ 2) ^ 2 := by
  set M := P.natDegree
  set n := M + 2 with hn
  set K := polyNorm M P ^ 2
  have : 0 ≤ K := sq_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨K * (n : ℝ) ^ n, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n] with N hN w
  have hN0 : (0 : ℝ) < N := hn0.trans_le (by exact_mod_cast hN)
  set x := Real.pi * ‖w‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hP : ‖P.eval w‖ ^ 2 ≤ K * (1 + ‖w‖ ^ 2) ^ M := by
    have h := density_le (N := M) (P := P) le_rfl w
    rwa [density, div_le_iff₀ (by positivity)] at h
  have hb : 1 + x / n ≤ (1 + x / N) ^ ((N : ℝ) / n) := by
    have h := one_add_mul_self_le_rpow_one_add (s := x / N) (p := (N : ℝ) / n)
      (by have : 0 ≤ x / N := by positivity
          linarith)
      ((one_le_div hn0).2 (by exact_mod_cast hN))
    exact (le_of_eq (by field_simp)).trans h
  have hpow : (1 + x / n) ^ n ≤ (1 + x / N) ^ N := by
    refine (pow_le_pow_left₀ (by positivity) hb n).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hn0.ne',
      Real.rpow_natCast]
  have hlow : (1 + ‖w‖ ^ 2) / n ≤ 1 + x / n := by
    rw [one_add_div hn0.ne']
    refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hn0.le
    · exact_mod_cast (show 1 ≤ n by omega)
    · exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.two_le_pi])
  have h := (pow_le_pow_left₀ (by positivity) hlow n).trans hpow
  rw [scaledDensity, ← hx]
  refine (div_le_div₀ (by positivity) hP (by positivity) h).trans_eq ?_
  rw [div_pow, hn, pow_add (1 + ‖w‖ ^ 2) M 2]
  field_simp

/-- `(1 + |w|²)^(-2)` is integrable. -/
private lemma integrable_inv_one_add_sq :
    Integrable fun w : ℂ ↦ (1 : ℝ) / (1 + ‖w‖ ^ 2) ^ 2 := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine h.congr (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, one_div]

/-- **Lemma 4.3**, first limit. -/
theorem lemma4_3 (h1 : fockNorm (fun z ↦ P.eval z) = 1) (Ω : Set ℂ) :
    Tendsto (fun N : ℕ ↦ concentration N (rescaleSet N Ω) (rescale N P)) atTop
      (𝓝 (fockConcentration Ω fun z ↦ P.eval z)) := by
  obtain ⟨C, -, hbound⟩ := exists_scaledDensity_le P
  have h2 : Tendsto (fun N : ℕ ↦ ∫ w in Ω,
        scaledDensity P N w / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2) atTop
      (𝓝 (∫ w in Ω, fockDensity (fun z ↦ P.eval z) w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ C * (1 / (1 + ‖w‖ ^ 2) ^ 2)) (Eventually.of_forall fun N ↦ ?_) ?_
      (integrable_inv_one_add_sq.const_mul C).restrict (ae_of_all _ fun w ↦ ?_)
    · have := (continuous_scaledDensity P N).measurable
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [hbound] with N hN
      refine ae_of_all _ fun w ↦ ?_
      have h1 : (1 : ℝ) ≤ (1 + Real.pi * ‖w‖ ^ 2 / N) ^ 2 :=
        one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      rw [Real.norm_of_nonneg (div_nonneg (scaledDensity_nonneg _ _ _) (by positivity)),
        mul_one_div]
      exact (div_le_self (scaledDensity_nonneg _ _ _) h1).trans (hN w)
    · have h := (tendsto_scaledDensity P w).mul (tendsto_weight w)
      simpa only [mul_one, mul_one_div] using h
  have h3 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    rw [add_div, div_self this]
  have h4 := (h3.mul h2).div ((lemma4_1_norm P).pow 2) (by rw [h1]; norm_num)
  rw [one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [concentration, Pi.div_apply, ← integral_rescale hN (scaledDensity P N) Ω]
  simp only [← density_rescale hN]
  field_simp

/-! ### The distribution functions -/

/-- The density of `P^N / c` in the coordinate `w`. -/
private lemma density_normalized {N : ℕ} (hN : N ≠ 0) (P : ℂ[X]) (c : ℝ) (z : ℂ) :
    density N (C ((c : ℝ) : ℂ)⁻¹ * rescale N P) z =
      scaledDensity P N ((√(N / Real.pi) : ℝ) * z) / c ^ 2 := by
  rw [density_C_mul, density_rescale hN, norm_inv, Complex.norm_real, inv_pow,
    Real.norm_eq_abs, sq_abs, inv_mul_eq_div]

/-- The distribution function of `P^N / c` in the coordinate `w`. -/
private lemma superlevel_normalized {N : ℕ} (hN : N ≠ 0) (P : ℂ[X]) (c t : ℝ) :
    superlevel N (C ((c : ℝ) : ℂ)⁻¹ * rescale N P) t =
      chordalMeasure.real (rescaleSet N {w | t < scaledDensity P N w / c ^ 2}) := by
  rw [superlevel]
  congr 1
  have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 : ((√(Real.pi / N) : ℝ) : ℂ) * ((√(N / Real.pi) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_comm, sqrt_div_mul_sqrt_div hN, Complex.ofReal_one]
  ext z
  simp only [mem_ofPred_eq, density_normalized hN, rescaleSet, mem_image]
  constructor
  · intro h
    exact ⟨_, h, by rw [← mul_assoc, h1, one_mul]⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [← mul_assoc, mul_comm ((√(N / Real.pi) : ℝ) : ℂ), h1, one_mul]

/-- `‖P^N‖_N² → 1`. -/
private lemma tendsto_normConst (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    Tendsto (fun N : ℕ ↦ polyNorm N (rescale N P) ^ 2) atTop (𝓝 1) := by
  simpa [h1] using (lemma4_1_norm P).pow 2

/-- The limit of the distribution functions. It is used in Lemma 4.4 and in Corollary 4.2. -/
theorem tendsto_mul_superlevel (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    ∀ᵐ t : ℝ, 0 < t → Tendsto (fun N : ℕ ↦ (N + 1) *
      superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t) atTop
      (𝓝 (volume.real {z | t < fockDensity (fun z ↦ P.eval z) z})) := by
  set d := fockDensity fun z ↦ P.eval z with hd
  have hdm : Measurable d := by
    have := P.continuous
    exact (by rw [hd]; unfold fockDensity; fun_prop : Continuous d).measurable
  obtain ⟨C, hC, hbound⟩ := exists_scaledDensity_le P
  have hc := tendsto_normConst h1
  filter_upwards [(Measure.countable_meas_level_set_pos (μ := volume) hdm).ae_notMem
    volume] with t ht ht0
  have hne : ∀ᵐ w, d w ≠ t := by
    rw [ae_iff]
    simpa using le_antisymm (not_lt.1 ht) zero_le
  set A : ℕ → Set ℂ := fun N ↦
    {w | t < scaledDensity P N w / polyNorm N (rescale N P) ^ 2}
  have hA (N : ℕ) : MeasurableSet (A N) :=
    measurableSet_lt measurable_const ((continuous_scaledDensity P N).measurable.div_const _)
  have hsub : ∀ᶠ N : ℕ in atTop, A N ⊆ Metric.closedBall 0 √(2 * C / t) := by
    filter_upwards [hbound, hc.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
      with N hN hcN w hw
    have hc0 : 0 < polyNorm N (rescale N P) ^ 2 := lt_trans (by norm_num) hcN
    have h2 : t * (1 / 2) < C / (1 + ‖w‖ ^ 2) ^ 2 :=
      ((mul_lt_mul_of_pos_left hcN ht0).trans ((lt_div_iff₀ hc0).1 hw)).trans_le (hN w)
    have h3 : C / (1 + ‖w‖ ^ 2) ^ 2 ≤ C / (1 + ‖w‖ ^ 2) :=
      div_le_div_of_nonneg_left hC (by positivity)
        (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) two_ne_zero)
    have h4 := h2.trans_le h3
    rw [lt_div_iff₀ (by positivity)] at h4
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ ht0]
    nlinarith
  have hlim : ∀ᵐ w, ∀ᶠ N : ℕ in atTop, (w ∈ A N ↔ w ∈ {z | t < d z}) := by
    filter_upwards [hne] with w hw
    have h := (tendsto_scaledDensity P w).div hc one_ne_zero
    rw [div_one] at h
    rcases hw.lt_or_gt with h' | h'
    · filter_upwards [h.eventually_lt_const h'] with N hN
      exact iff_of_false hN.not_gt h'.not_gt
    · filter_upwards [h.eventually_const_lt h'] with N hN
      exact iff_of_true hN h'
  have h := tendsto_mul_measureReal_of_ae tendsto_id hA
    (measurableSet_lt measurable_const hdm) measurableSet_closedBall
    measure_closedBall_lt_top.ne hsub hlim
  have h3 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
  have h4 := h.mul h3
  rw [add_zero, mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [superlevel_normalized hN]
  simp only [id, A]
  field_simp

/-- A bound of the densities with the decay `(1 + π|w|²/N)^(-N/2)`, uniform in `N`. -/
private lemma exists_scaledDensity_le_div (P : ℂ[X]) :
    ∃ K ≥ 1, ∀ᶠ N : ℕ in atTop, ∀ w,
      scaledDensity P N w ≤ K / (1 + Real.pi * ‖w‖ ^ 2 / N) ^ ((N : ℝ) / 2) := by
  set M := max P.natDegree 1
  set K := polyNorm M P ^ 2
  have hM : 1 ≤ M := le_max_right _ _
  have hK : 0 ≤ K := sq_nonneg _
  refine ⟨max (K * (2 * M : ℝ) ^ M) 1, le_max_right _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * M)] with N hN w
  have : (0 : ℝ) < M := by exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set x := Real.pi * ‖w‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  set y := 1 + x / N with hy
  have hy0 : 0 < y := by positivity
  set s := y ^ ((N : ℝ) / 2) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hy0 _
  have hs2 : y ^ N = s ^ 2 := by
    rw [hs, ← Real.rpow_mul_natCast hy0.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have hP : ‖P.eval w‖ ^ 2 ≤ K * (1 + ‖w‖ ^ 2) ^ M := by
    have h := density_le (N := M) (P := P) (le_max_left _ _) w
    rwa [density, div_le_iff₀ (by positivity)] at h
  have hb : 1 + x / (2 * M) ≤ y ^ ((N : ℝ) / (2 * M)) := by
    have h := one_add_mul_self_le_rpow_one_add (s := x / N) (p := (N : ℝ) / (2 * M))
      (by have : 0 ≤ x / N := by positivity
          linarith)
      ((one_le_div (by positivity)).2 (by exact_mod_cast hN))
    exact (le_of_eq (by field_simp)).trans h
  have hpow : (1 + x / (2 * M)) ^ M ≤ s := by
    refine (pow_le_pow_left₀ (by positivity) hb M).trans_eq ?_
    rw [hs, ← Real.rpow_mul_natCast hy0.le]
    congr 1
    field_simp
  have hlow : (1 + ‖w‖ ^ 2) / (2 * M) ≤ 1 + x / (2 * M) := by
    rw [one_add_div (by positivity)]
    refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
    · exact_mod_cast (show 1 ≤ 2 * M by omega)
    · exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.two_le_pi])
  have h := (pow_le_pow_left₀ (by positivity) hlow M).trans hpow
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  have h2 : ‖P.eval w‖ ^ 2 ≤ max (K * (2 * M : ℝ) ^ M) 1 * s := by
    refine hP.trans ((mul_le_mul_of_nonneg_left h hK).trans ?_)
    rw [mul_comm s, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le
  rw [scaledDensity, ← hx, ← hy, hs2, div_le_div_iff₀ (by positivity) hs0, sq s, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 hs0.le

/-- A set where `1 + |z|² ≤ R` has measure at most `log R`. -/
private lemma chordalMeasure_real_norm_le {R : ℝ} (hR : 1 ≤ R) {A : Set ℂ}
    (hA : ∀ z ∈ A, 1 + ‖z‖ ^ 2 ≤ R) : chordalMeasure.real A ≤ Real.log R := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hl : 1 - R⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ hR), sub_le_self _ (inv_nonneg.2 hR0.le)⟩
  have hsub : A ⊆ centredDisc (1 - R⁻¹) := fun z hz ↦ by
    have hz1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    change _ ≤ _
    rw [chordalDist_zero_sq]
    exact sub_le_sub_left ((inv_le_inv₀ hR0 hz1).2 (hA z hz)) _
  refine (measureReal_mono hsub).trans ?_
  rw [chordalMeasure_centredDisc hl]
  exact Real.one_sub_inv_le_log_of_pos hR0

/-- A bound of the distribution functions that does not depend on `N`. -/
theorem exists_mul_superlevel_le (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Ioc (0 : ℝ) 1, (N + 1) *
      superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t ≤
        K * Real.log (K / t) := by
  obtain ⟨K, hK, hbound⟩ := exists_scaledDensity_le_div P
  refine ⟨max 4 (2 * K), lt_max_of_lt_left four_pos, ?_⟩
  filter_upwards [hbound, eventually_ne_atTop 0,
    (tendsto_normConst h1).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
    with N hN hN0 hcN t ht
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN0
  have hc0 : 0 < polyNorm N (rescale N P) ^ 2 := lt_trans (by norm_num) hcN
  set L := 2 * K / t with hL
  have hL1 : 1 ≤ L := by
    rw [hL, one_le_div ht.1]
    linarith [ht.2]
  have hL0 : 0 < L := one_pos.trans_le hL1
  set R := L ^ (2 / (N : ℝ)) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 (by positivity)
  have hmu : superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t ≤
      Real.log R := by
    refine chordalMeasure_real_norm_le hR1 fun z hz ↦ ?_
    rw [mem_ofPred_eq, density_normalized hN0, lt_div_iff₀ hc0] at hz
    set w : ℂ := ((√(N / Real.pi) : ℝ) : ℂ) * z
    have hy : 1 + Real.pi * ‖w‖ ^ 2 / N = 1 + ‖z‖ ^ 2 := by
      simp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity)]
      field_simp
    have h2 := ((mul_lt_mul_of_pos_left hcN ht.1).trans hz).trans_le (hN w)
    rw [hy] at h2
    have hy0 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have h3 : (1 + ‖z‖ ^ 2) ^ ((N : ℝ) / 2) ≤ L := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos hy0 _)] at h2
      rw [hL, le_div_iff₀ ht.1]
      nlinarith
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hy0.le _) h3
      (show (0 : ℝ) ≤ 2 / N by positivity)
    have he : (N : ℝ) / 2 * (2 / N) = 1 := by field_simp
    rwa [← Real.rpow_mul hy0.le, he, Real.rpow_one] at h4
  rw [hR, Real.log_rpow hL0] at hmu
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h5 : (N + 1) * superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t ≤
      4 * Real.log L := by
    refine (mul_le_mul_of_nonneg_left hmu (by positivity)).trans ?_
    have : ((N : ℝ) + 1) * (2 / N) ≤ 4 := by
      rw [mul_div_assoc', div_le_iff₀ hN']
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right this hlog
  refine h5.trans (mul_le_mul (le_max_left _ _) ?_ hlog (le_trans (by norm_num) (le_max_left _ _)))
  exact Real.log_le_log hL0 (div_le_div_of_nonneg_right (le_max_right _ _) ht.1.le)

/-- `F_N ≤ u e^{x²/(2N)}`, `x = π|w|²`. -/
private lemma scaledDensity_le_mul_exp (P : ℂ[X]) {N : ℕ} (hN : N ≠ 0) (w : ℂ) :
    scaledDensity P N w ≤ fockDensity (fun z ↦ P.eval z) w *
      Real.exp ((Real.pi * ‖w‖ ^ 2) ^ 2 / (2 * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set x := Real.pi * ‖w‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h : Real.exp (x - x ^ 2 / (2 * N)) ≤ (1 + x / N) ^ N := by
    have hlog := Real.le_log_one_add_of_nonneg (show 0 ≤ x / N by positivity)
    have h1 : x - x ^ 2 / (2 * N) ≤ N * (2 * (x / N) / (x / N + 2)) := by
      have e : N * (2 * (x / N) / (x / N + 2)) - (x - x ^ 2 / (2 * N)) =
          x ^ 3 / (2 * N * (x + 2 * N)) := by
        field_simp
        ring
      have : 0 ≤ x ^ 3 / (2 * N * (x + 2 * N)) := by positivity
      linarith
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hlog hN'.le)
    refine (Real.exp_le_exp.2 h2).trans_eq ?_
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
  rw [scaledDensity, fockDensity, neg_mul, ← hx, mul_assoc, ← Real.exp_add, neg_add_eq_sub,
    ← neg_sub, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _) h

/-- The suprema of the densities converge. -/
private lemma tendsto_iSup_scaledDensity (P : ℂ[X]) :
    Tendsto (fun N ↦ ⨆ w, scaledDensity P N w) atTop
      (𝓝 (⨆ w, fockDensity (fun z ↦ P.eval z) w)) := by
  set d := fockDensity fun z ↦ P.eval z with hd
  set S := ⨆ w, d w
  have hbdd : BddAbove (range d) := by
    refine ⟨fockNorm (fun z ↦ P.eval z) ^ 2, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (memFock_polynomial P).fockDensity_le w
  have hdS (w : ℂ) : d w ≤ S := le_ciSup hbdd w
  have hS : 0 ≤ S := le_trans (by rw [hd]; unfold fockDensity; positivity) (hdS 0)
  obtain ⟨C, hC, hbound⟩ := exists_scaledDensity_le P
  have hbddN : ∀ᶠ N : ℕ in atTop, BddAbove (range (scaledDensity P N)) := by
    filter_upwards [hbound] with N hN
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (hN w).trans (div_le_self hC
      (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))))
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup hb
    filter_upwards [(tendsto_scaledDensity P a).eventually_const_lt ha, hbddN] with N h1 h2
    exact h1.trans_le (le_ciSup h2 a)
  · intro b hb
    obtain ⟨b', hSb, hbb⟩ := exists_between hb
    have hb' : 0 < b' := hS.trans_lt hSb
    set R := √(C / b')
    have hexp : Tendsto (fun N : ℕ ↦ S * Real.exp ((Real.pi * R ^ 2) ^ 2 / (2 * N))) atTop
        (𝓝 S) := by
      have h := (Real.continuous_exp.tendsto 0).comp ((tendsto_const_nhds
        (x := (Real.pi * R ^ 2) ^ 2)).div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop
          (two_pos (α := ℝ))))
      simpa using h.const_mul S
    filter_upwards [hbound, eventually_ne_atTop 0, hexp.eventually_lt_const hSb]
      with N h1 hN h2
    refine lt_of_le_of_lt (ciSup_le fun w ↦ ?_) hbb
    rcases le_total ‖w‖ R with hw | hw
    · refine (scaledDensity_le_mul_exp P hN w).trans (le_trans ?_ h2.le)
      exact mul_le_mul (hdS w) (Real.exp_le_exp.2 (by gcongr)) (Real.exp_pos _).le hS
    · refine (h1 w).trans ?_
      have h3 : C / b' ≤ ‖w‖ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [div_le_iff₀ hb'] at h3
      rw [div_le_iff₀ (by positivity)]
      have : 1 + ‖w‖ ^ 2 ≤ (1 + ‖w‖ ^ 2) ^ 2 :=
        le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) two_ne_zero
      nlinarith

/-- `Q / ‖Q‖_N` has norm `1`. -/
theorem polyNorm_inv_polyNorm_mul {N : ℕ} {Q : ℂ[X]} (h : 0 < polyNorm N Q) :
    polyNorm N (C ((polyNorm N Q : ℝ) : ℂ)⁻¹ * Q) = 1 := by
  rw [polyNorm_C_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le,
    inv_mul_cancel₀ h.ne']

/-- The normalized rescaled polynomials are eventually in `𝒫_N` and have norm `1`. -/
theorem eventually_normalized (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    ∀ᶠ N : ℕ in atTop, N ≠ 0 ∧ 0 < polyNorm N (rescale N P) ∧
      (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P).natDegree ≤ N ∧
      polyNorm N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) = 1 := by
  filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop P.natDegree,
    (tendsto_normConst h1).eventually_const_lt one_pos] with N hN hNd hcN
  have hc0 : 0 < polyNorm N (rescale N P) := by
    refine (show 0 ≤ polyNorm N (rescale N P) from Real.sqrt_nonneg _).lt_of_ne' fun h ↦ ?_
    rw [h, zero_pow two_ne_zero] at hcN
    exact lt_irrefl _ hcN
  exact ⟨hN, hc0, (natDegree_C_mul_le _ _).trans ((natDegree_rescale_le N P).trans hNd),
    polyNorm_inv_polyNorm_mul hc0⟩

/-- The limit of the suprema of the densities of the normalized rescaled polynomials. -/
theorem tendsto_supDensity (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    Tendsto (fun N : ℕ ↦
      supDensity N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P)) atTop
      (𝓝 (⨆ z, fockDensity (fun z ↦ P.eval z) z)) := by
  have h := (tendsto_iSup_scaledDensity P).div (tendsto_normConst h1) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hs : Function.Surjective fun z : ℂ ↦ ((√(N / Real.pi) : ℝ) : ℂ) * z := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact mul_left_surjective₀
      (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  simp only [Pi.div_apply, supDensity, density_normalized hN,
    div_eq_inv_mul (b := polyNorm N (rescale N P) ^ 2)]
  rw [← Real.mul_iSup_of_nonneg (by positivity), hs.iSup_comp (scaledDensity P N)]

/-- **Lemma 4.3**, second limit. -/
theorem lemma4_3_kernelDist (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    Tendsto (fun N : ℕ ↦
      kernelDist N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P)) atTop
      (𝓝 (fockKernelDist fun z ↦ P.eval z)) := by
  have hlim := (((tendsto_supDensity h1).sqrt.const_sub 1).const_mul 2).sqrt
  have hD : fockKernelDist (fun z ↦ P.eval z) =
      √(2 * (1 - √(⨆ w, fockDensity (fun z ↦ P.eval z) w))) := by
    rw [← (memFock_polynomial P).fockKernelDist_sq h1, Real.sqrt_sq]
    exact Real.iInf_nonneg fun p ↦ Real.sqrt_nonneg _
  rw [hD]
  refine hlim.congr' ?_
  filter_upwards [eventually_normalized h1] with N ⟨_, _, hdeg, hnorm⟩
  rw [← kernelDist_sq hdeg hnorm, Real.sqrt_sq]
  exact Real.iInf_nonneg fun p ↦ Real.sqrt_nonneg _

end ConcStab
