/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.HarmonicEstimates
public import ConcStab.RadialTaylor
import ConcStab.RadialTaylor.Implicit

/-!
# Lemma 2.1: the measure of the superlevel sets near the maximum

Steps 1, 3 and 5 of the proof, for normalized families.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]}

/-- The part of positive degree of a polynomial of degree at most `N`. -/
def tailEval (N : ℕ) (P : ℂ[X]) (z : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 N, P.coeff n * z ^ n

/-- The values of a polynomial of degree at most `N`, the constant term apart. -/
private theorem eval_eq_coeff_add_tail {P : ℂ[X]} (hP : P.natDegree ≤ N) (z : ℂ) :
    P.eval z = P.coeff 0 + tailEval N P z := by
  rw [tailEval, eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), Nat.succ_eq_add_one, zero_add,
    Finset.Ico_add_one_right_eq_Icc, pow_zero, mul_one]

/-- `∑_{n=1}^N (N choose n) yⁿ = (1 + y)^N - 1`. -/
private theorem sum_Icc_one_choose (N : ℕ) (y : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (N.choose n : ℝ) * y ^ n = (1 + y) ^ N - 1 := by
  have h : (1 + y) ^ N = ∑ n ∈ Finset.range (N + 1), (N.choose n : ℝ) * y ^ n := by
    rw [add_comm (1 : ℝ), add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [h, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
    Nat.succ_eq_add_one, zero_add, Finset.Ico_add_one_right_eq_Icc]
  simp

/-- Cauchy-Schwarz for the terms of positive degree. -/
private theorem norm_sq_tailEval_le (P : ℂ[X]) (z : ℂ) :
    ‖tailEval N P z‖ ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 N, ‖P.coeff n‖ ^ 2 / (N.choose n : ℝ)) *
        ((1 + ‖z‖ ^ 2) ^ N - 1) := by
  have h1 : ‖tailEval N P z‖ ≤ ∑ n ∈ Finset.Icc 1 N,
      (‖P.coeff n‖ / √(N.choose n)) * (√(N.choose n) * ‖z‖ ^ n) := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
    have : 0 < √(N.choose n : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.choose_pos (Finset.mem_Icc.1 hn).2))
    rw [norm_mul, norm_pow]
    field_simp
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  rw [← sum_Icc_one_choose]
  refine congrArg₂ _ (Finset.sum_congr rfl fun n _ ↦ ?_) (Finset.sum_congr rfl fun n _ ↦ ?_)
  · rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, mul_comm n]

/-- If `u(0) = T`, the constant terms have square sum `T`. -/
theorem IsNormalizedFamily.sum_norm_sq_coeff_zero (h0 : famDensity N R 0 = famSup N R) :
    ∑ j, ‖(R j).coeff 0‖ ^ 2 = famSup N R := by
  rw [← h0]
  simp [famDensity, density, ← coeff_zero_eq_eval_zero]

/-- If `u(0) = T`, the other coefficients have square sum `1 - T`. -/
theorem IsNormalizedFamily.sum_tail_coeff (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) :
    ∑ j, ∑ n ∈ Finset.Icc 1 N, ‖(R j).coeff n‖ ^ 2 / (N.choose n : ℝ) = 1 - famSup N R := by
  have h1 : ∑ j, polyNorm N (R j) ^ 2 = ∑ j, (‖(R j).coeff 0‖ ^ 2 +
      ∑ n ∈ Finset.Icc 1 N, ‖(R j).coeff n‖ ^ 2 / (N.choose n : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyNorm_sq_eq_sum (hR.natDegree_le j), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), Nat.succ_eq_add_one, zero_add,
      Finset.Ico_add_one_right_eq_Icc, Nat.choose_zero_right, Nat.cast_one, div_one]
  rw [hR.sum_eq_one, Finset.sum_add_distrib,
    IsNormalizedFamily.sum_norm_sq_coeff_zero h0] at h1
  linarith

/-- The terms of positive degree are bounded by `(1 - T) ((1 + |z|²)^N - 1)`. -/
theorem IsNormalizedFamily.sum_norm_sq_tailEval_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (z : ℂ) :
    ∑ j, ‖tailEval N (R j) z‖ ^ 2 ≤ (1 - famSup N R) * ((1 + ‖z‖ ^ 2) ^ N - 1) := by
  rw [← hR.sum_tail_coeff h0, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ norm_sq_tailEval_le (R j) z

/-- The expansion of `u` around `0`. -/
theorem IsNormalizedFamily.famDensity_eq_tail (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) (z : ℂ) :
    famDensity N R z = (famSup N R +
      2 * ∑ j, (conj ((R j).coeff 0) * tailEval N (R j) z).re +
        ∑ j, ‖tailEval N (R j) z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N := by
  rw [← IsNormalizedFamily.sum_norm_sq_coeff_zero h0, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [density, eval_eq_coeff_add_tail (hR.natDegree_le j)]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_add]
  rw [← Complex.conj_re (_ * conj _), map_mul, Complex.conj_conj]
  ring

/-- If `u` attains its maximum at `0`, the linear term of `u` vanishes. -/
private theorem sum_conj_coeff_mul_coeff_one_eq_zero
    (hmax : ∀ z, famDensity N R z ≤ famDensity N R 0) :
    ∑ j, conj ((R j).coeff 0) * (R j).coeff 1 = 0 := by
  set d := ∑ j, conj ((R j).coeff 0) * (R j).coeff 1 with hd
  set w := conj d
  have hnum (j : Fin k) : HasDerivAt (fun t : ℝ ↦ ‖(R j).eval ((t : ℂ) * w)‖ ^ 2)
      (2 * (conj ((R j).coeff 0) * (R j).coeff 1 * w).re) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (R j).eval ((t : ℂ) * w)) ((R j).coeff 1 * w) 0 := by
      have h2 : HasDerivAt (fun x : ℂ ↦ (R j).eval (x * w)) ((R j).coeff 1 * w) ((0 : ℝ) : ℂ) := by
        have h3 : HasDerivAt (fun x : ℂ ↦ x * w) w ((0 : ℝ) : ℂ) := by
          simpa using (hasDerivAt_id (((0 : ℝ) : ℂ))).mul_const w
        have h4 := HasDerivAt.comp (h := fun x : ℂ ↦ x * w) (h₂ := fun y ↦ (R j).eval y)
          ((0 : ℝ) : ℂ) ((R j).hasDerivAt _) h3
        simpa [← coeff_zero_eq_eval_zero, coeff_derivative, Function.comp_def] using h4
      exact h2.comp_ofReal
    refine h1.norm_sq.congr_deriv ?_
    rw [Complex.inner]
    simp only [Complex.ofReal_zero, zero_mul, ← coeff_zero_eq_eval_zero]
    ring_nf
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + ‖(t : ℂ) * w‖ ^ 2) ^ N) 0 0 := by
    have h : (fun t : ℝ ↦ (1 + ‖(t : ℂ) * w‖ ^ 2) ^ N) =
        fun t ↦ (1 + t ^ 2 * ‖w‖ ^ 2) ^ N := by
      funext t
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h]
    exact ((((hasDerivAt_pow 2 (0 : ℝ)).mul_const _).const_add 1).fun_pow N).congr_deriv (by simp)
  have hu : HasDerivAt (fun t : ℝ ↦ famDensity N R ((t : ℂ) * w))
      (∑ j, 2 * (conj ((R j).coeff 0) * (R j).coeff 1 * w).re) 0 := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact ((hnum j).div hden (by simp)).congr_deriv (by simp)
  have h0 : IsLocalMax (fun t : ℝ ↦ famDensity N R ((t : ℂ) * w)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmax ((t : ℂ) * w)
  have h := h0.hasDerivAt_eq_zero hu
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, ← hd, Complex.mul_conj] at h
  simpa using h


/-- Cauchy-Schwarz in `j`: the coefficients `d_n = ∑_j conj(c_{j,0}) c_{j,n}`, `n ≥ 2`. -/
private theorem sum_norm_sq_mixed_div_choose_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) :
    ∑ n ∈ Finset.Icc 2 N, ‖∑ j, conj ((R j).coeff 0) * (R j).coeff n‖ ^ 2 / (N.choose n : ℝ) ≤
      famSup N R * (1 - famSup N R) := by
  have hT := hR.famSup_mem.1.le
  have h1 (n : ℕ) : ‖∑ j, conj ((R j).coeff 0) * (R j).coeff n‖ ^ 2 ≤
      famSup N R * ∑ j, ‖(R j).coeff n‖ ^ 2 := by
    have h2 : ‖∑ j, conj ((R j).coeff 0) * (R j).coeff n‖ ≤
        ∑ j, ‖(R j).coeff 0‖ * ‖(R j).coeff n‖ :=
      (norm_sum_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_conj])
    rw [← IsNormalizedFamily.sum_norm_sq_coeff_zero h0]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc _ ≤ ∑ n ∈ Finset.Icc 2 N,
        famSup N R * ∑ j, ‖(R j).coeff n‖ ^ 2 / (N.choose n : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [← Finset.sum_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h1 n) (Nat.cast_nonneg _)
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
          famSup N R * ∑ j, ‖(R j).coeff n‖ ^ 2 / (N.choose n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left one_le_two)
          fun n _ _ ↦ mul_nonneg hT (by positivity)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm, hR.sum_tail_coeff h0]

/-- Step 1: if the supremum `T` is attained at `0`, then
`u ≤ (T - ε² + 2√T ε h) / (1 + |z|²)^N + ε²`, with `ε² = 1 - T` and `h` as in Step 2. -/
theorem IsNormalizedFamily.exists_density_le (hR : IsNormalizedFamily N R)
    (h0 : famDensity N R 0 = famSup N R) :
    ∃ q : ℕ → ℂ, ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1 ∧ ∀ z, famDensity N R z ≤
      (famSup N R - (1 - famSup N R) + 2 * √(famSup N R) * √(1 - famSup N R) * harmPart N q z) /
        (1 + ‖z‖ ^ 2) ^ N + (1 - famSup N R) := by
  set T := famSup N R
  have hTm : T ∈ Ioc (0 : ℝ) 1 := hR.famSup_mem
  set c : Fin k → ℕ → ℂ := fun j n ↦ (R j).coeff n with hc
  set d : ℕ → ℂ := fun n ↦ ∑ j, conj (c j 0) * c j n with hd
  set e : ℝ := √T * √(1 - T) with he
  set q : ℕ → ℂ := fun n ↦ d n / ((√(N.choose n) : ℝ) * (e : ℂ)) with hq
  have he2 : e ^ 2 = T * (1 - T) := by
    rw [he, mul_pow, Real.sq_sqrt hTm.1.le, Real.sq_sqrt (sub_nonneg.2 hTm.2)]
  have hdle : ∑ n ∈ Finset.Icc 2 N, ‖d n‖ ^ 2 / (N.choose n : ℝ) ≤ e ^ 2 :=
    (sum_norm_sq_mixed_div_choose_le hR h0).trans_eq he2.symm
  have hqd : ∀ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * (e : ℂ) = d n := by
    intro n hn
    have hC : (√(N.choose n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.choose_pos (Finset.mem_Icc.1 hn).2))).ne'
    by_cases he0 : e = 0
    · have h1 := (Finset.single_le_sum (fun n _ ↦ by positivity) hn).trans hdle
      rw [he0, zero_pow two_ne_zero, div_le_iff₀ (Nat.cast_pos.2
        (Nat.choose_pos (Finset.mem_Icc.1 hn).2)), zero_mul] at h1
      have : d n = 0 := by simpa using le_antisymm h1 (sq_nonneg _)
      simp [he0, this]
    · have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he0
      simp only [hq]
      field_simp
  refine ⟨q, ?_, fun z ↦ ?_⟩
  · have h1 (n : ℕ) : ‖q n‖ ^ 2 = ‖d n‖ ^ 2 / (N.choose n : ℝ) / e ^ 2 := by
      rw [hq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity), div_pow,
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_div]
    simp only [h1, ← Finset.sum_div]
    exact div_le_one_of_le₀ hdle (sq_nonneg _)
  set S : Fin k → ℂ := fun j ↦ tailEval N (R j) z with hS
  have hlin : ∑ j, (conj (c j 0) * S j).re = e * harmPart N q z := by
    have h1 : ∑ j, conj (c j 0) * S j = ∑ n ∈ Finset.Icc 1 N, d n * z ^ n := by
      simp only [hS, hc, hd, tailEval, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have hd1 : d 1 = 0 := sum_conj_coeff_mul_coeff_one_eq_zero fun w ↦
      (hR.density_le_famSup w).trans_eq h0.symm
    have h2 : ∑ n ∈ Finset.Icc 1 N, d n * z ^ n = ∑ n ∈ Finset.Icc 2 N, d n * z ^ n := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_left one_le_two) fun n hn hn2 ↦ ?_).symm
      have : n = 1 := by
        simp only [Finset.mem_Icc] at hn hn2
        omega
      rw [this, hd1, zero_mul]
    rw [← Complex.re_sum, h1, h2, harmPart, ← Complex.re_ofReal_mul, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun n hn ↦ ?_)
    rw [← hqd n hn]
    ring
  have hsq := hR.sum_norm_sq_tailEval_le h0 z
  have hu : famDensity N R z =
      (T + 2 * (e * harmPart N q z) + ∑ j, ‖S j‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ N := by
    rw [← hlin]
    exact hR.famDensity_eq_tail h0 z
  rw [hu, div_add' _ _ _ (by positivity), he]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [hsq]

/-- `∫_{ζ(r) ≤ Z} r dr / (π (1 + r²)²) ≤ Z / (2π)`, where `ζ(r) = r² / (1 + r²)`. -/
private theorem lintegral_radial_le {Z : ℝ} (hZ : 0 ≤ Z) :
    ∫⁻ r in Ioi (0 : ℝ), {r : ℝ | r ^ 2 / (1 + r ^ 2) ≤ Z}.indicator
      (fun r ↦ ENNReal.ofReal (r / (Real.pi * (1 + r ^ 2) ^ 2))) r ≤
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Z) := by
  have := Real.pi_pos
  set g : ℝ → ℝ := fun r ↦ r / (Real.pi * (1 + r ^ 2) ^ 2) with hg
  set G : ℝ → ℝ := fun r ↦ -(2 * Real.pi)⁻¹ * (1 + r ^ 2)⁻¹ with hG
  have hGd (r : ℝ) : HasDerivAt G (g r) r := by
    have h1 : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
    refine ((((hasDerivAt_pow 2 r).const_add 1).inv h1).const_mul _).congr_deriv ?_
    simp only [hg]
    push_cast
    field_simp
  have : Continuous G := continuous_iff_continuousAt.2 fun r ↦ (hGd r).continuousAt
  have hg0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r := fun r (hr : 0 < r) ↦ by positivity
  have hmeas : MeasurableSet {r : ℝ | r ^ 2 / (1 + r ^ 2) ≤ Z} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  rcases le_or_gt 1 Z with h1 | h1
  · have hlim : Filter.Tendsto G atTop (𝓝 0) := by
      have h2 : Filter.Tendsto (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa only [mul_zero] using h2.const_mul (-(2 * Real.pi)⁻¹)
    have hint := integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hGd r) hg0 hlim
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hGd r) hg0 hlim
    refine (lintegral_mono_set inter_subset_right).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono hg0), hval]
    have h3 : (0 : ℝ) - G 0 = (2 * Real.pi)⁻¹ := by simp [hG]
    rw [h3]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) h1)
  · set ρ := √(Z / (1 - Z))
    have hZ1 : 0 < 1 - Z := by linarith
    have hρ : ρ ^ 2 = Z / (1 - Z) := Real.sq_sqrt (div_nonneg hZ hZ1.le)
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hsub : {r : ℝ | r ^ 2 / (1 + r ^ 2) ≤ Z} ∩ Ioi 0 ⊆ Ioc 0 ρ := by
      rintro r ⟨hr, hr0 : 0 < r⟩
      refine ⟨hr0, (Real.le_sqrt hr0.le (div_nonneg hZ hZ1.le)).2 ?_⟩
      have h2 : r ^ 2 / (1 + r ^ 2) ≤ Z := hr
      rw [div_le_iff₀ (by positivity)] at h2
      rw [le_div_iff₀ hZ1]
      linarith
    have hcont : Continuous g := by
      refine continuous_id.div (by fun_prop) fun r ↦ ?_
      positivity
    refine (lintegral_mono_set hsub).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hg0 r hr.1),
      ← intervalIntegral.integral_of_le hρ0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hGd r)
        (hcont.intervalIntegrable _ _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h4 : 1 + ρ ^ 2 = (1 - Z)⁻¹ := by
      rw [hρ]
      field_simp
      ring
    simp only [hG, h4, inv_inv]
    ring

/-- The measure of a set contained in `{r e^{iθ} : r² / (1 + r²) ≤ Z(θ)}`. -/
theorem chordalMeasure_le_of_radial {E : Set ℂ} {Z : ℝ → ℝ} (hZ : Continuous Z)
    (hZ0 : ∀ θ, 0 ≤ Z θ) (hE : ∀ (r θ : ℝ), 0 < r → (r * Complex.exp (θ * Complex.I) : ℂ) ∈ E →
      r ^ 2 / (1 + r ^ 2) ≤ Z θ) :
    chordalMeasure.real E ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Z θ := by
  set F : Set ℂ := {0} ∪ {z | ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ≤ Z (Complex.arg z)} with hF
  have hEF : E ⊆ F := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl rfl
    refine Or.inr (hE ‖z‖ (Complex.arg z) (norm_pos_iff.2 hz0) ?_)
    rwa [Complex.norm_mul_exp_arg_mul_I]
  have hFm : MeasurableSet F :=
    (measurableSet_singleton 0).union (measurableSet_le (by fun_prop)
      (hZ.measurable.comp Complex.measurable_arg))
  have hint : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, Z θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ hZ0 θ
  have key : chordalMeasure F ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Z θ) := by
    rw [chordalMeasure, withDensity_apply _ hFm, ← lintegral_indicator hFm,
      ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod_symm]
    swap
    · refine Measurable.aemeasurable ?_
      have : Measurable fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
        have h : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
            fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
          funext p
          rw [Complex.polarCoord_symm_apply]
        rw [h]
        fun_prop
      exact (measurable_fst.ennreal_ofReal).smul
        ((Measurable.indicator (by fun_prop) hFm).comp this)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
      refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_))
        (lintegral_radial_le (hZ0 θ))
      have hr0 : 0 < r := hr
      have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
      have harg : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := by
        rw [Complex.polarCoord_symm_apply]
        simp only [Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_mul_cos_add_sin_mul_I hr0 ⟨hθ.1, hθ.2.le⟩
      have hmem : Complex.polarCoord.symm (r, θ) ∈ F ↔ r ∈ {r : ℝ | r ^ 2 / (1 + r ^ 2) ≤ Z θ} := by
        have h0 : Complex.polarCoord.symm (r, θ) ≠ 0 :=
          norm_pos_iff.1 (hn.symm ▸ hr0)
        simp only [hF, mem_union, mem_singleton_iff, h0, false_or, mem_ofPred_eq, hn, harg]
      simp only [smul_eq_mul]
      by_cases h : r ∈ {r : ℝ | r ^ 2 / (1 + r ^ 2) ≤ Z θ}
      · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, hn, ← ENNReal.ofReal_mul hr0.le,
          mul_one_div]
      · rw [indicator_of_notMem (mt hmem.1 h), indicator_of_notMem h, mul_zero]
    · exact ((hZ.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
    · exact ae_of_all _ fun θ ↦ mul_nonneg (by positivity) (hZ0 θ)
  calc chordalMeasure.real E ≤ chordalMeasure.real F := measureReal_mono hEF
    _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hint) key

/-- The derivative of `G(y) = 1 - ((t - y) / (T - y))^(1/N)` is at most `2 G / t` for
`y ≤ t / 2`. -/
private theorem exists_hasDerivAt_one_sub_rpow {N : ℕ} (hN : N ≠ 0) {t T y : ℝ} (ht : 0 < t)
    (htT : t < T) (hy : y ≤ t / 2) :
    ∃ G', HasDerivAt (fun y ↦ 1 - ((t - y) / (T - y)) ^ (1 / (N : ℝ))) G' y ∧
      G' ≤ 2 / t * (1 - ((t - y) / (T - y)) ^ (1 / (N : ℝ))) := by
  have hty : 0 < t - y := by linarith
  have hTy : 0 < T - y := by linarith
  set q := (t - y) / (T - y) with hq
  have hq0 : 0 < q := div_pos hty hTy
  have hq1 : q ≤ 1 := (div_le_one hTy).2 (by linarith)
  set w := q ^ (1 / (N : ℝ)) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hq0.le _
  have hw1 : w ≤ 1 := Real.rpow_le_one hq0.le hq1 (by positivity)
  have hwN : w ^ N = q := by
    rw [hw, one_div]
    exact Real.rpow_inv_natCast_pow hq0.le hN
  have hqd : HasDerivAt (fun y ↦ (t - y) / (T - y)) (-(T - t) / (T - y) ^ 2) y :=
    (((hasDerivAt_id y).const_sub t).div ((hasDerivAt_id y).const_sub T) hTy.ne').congr_deriv
      (by simp only [id_eq]; ring)
  refine ⟨_, (hqd.rpow_const (Or.inl hq0.ne')).const_sub 1, ?_⟩
  have h1 : -(-(T - t) / (T - y) ^ 2 * (1 / (N : ℝ)) * q ^ (1 / (N : ℝ) - 1)) =
      w * (1 - q) / N / (t - y) := by
    rw [Real.rpow_sub_one hq0.ne', ← hw, hq]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp
    ring
  have h2 : w * (1 - q) / N ≤ 1 - w := by
    have hsum : w * ∑ i ∈ Finset.range N, w ^ i ≤ N := by
      have h3 : ∑ i ∈ Finset.range N, w ^ i ≤ N := by
        refine (Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hw0 hw1).trans_eq ?_
        simp
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ pow_nonneg hw0 i) hw1).trans h3
    rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)), ← hwN, ← mul_neg_geom_sum]
    nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hw1)]
  rw [h1]
  have h4 : 1 / (t - y) ≤ 2 / t := by
    rw [div_le_div_iff₀ hty ht]
    linarith
  calc w * (1 - q) / N / (t - y) ≤ (1 - w) / (t - y) := by gcongr
    _ = 1 / (t - y) * (1 - w) := by ring
    _ ≤ 2 / t * (1 - w) := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hw1)

/-- The end of Step 5: `1 - ((t - x) / (T - x))^(1/N) ≤ (1 + (4 / t) x) (1 - (t / T)^(1/N))`. -/
theorem one_sub_div_rpow_le (N : ℕ) {t T x : ℝ} (ht : 0 < t) (htT : t ≤ T) (hx : 0 ≤ x)
    (hxt : x ≤ t / 2) :
    1 - ((t - x) / (T - x)) ^ (1 / (N : ℝ)) ≤
      (1 + 4 / t * x) * (1 - (t / T) ^ (1 / (N : ℝ))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hT : 0 < T := ht.trans_le htT
  rcases eq_or_lt_of_le htT with rfl | htT'
  · have hx' : t - x ≠ 0 := by linarith
    rw [div_self hx', div_self ht.ne', Real.one_rpow, sub_self, mul_zero]
  set G : ℝ → ℝ := fun y ↦ 1 - ((t - y) / (T - y)) ^ (1 / (N : ℝ)) with hG
  have hG0 : 0 ≤ G 0 := by
    simp only [hG, sub_zero, sub_nonneg]
    exact Real.rpow_le_one (by positivity) ((div_le_one hT).2 htT) (by positivity)
  have hder : ∀ y ∈ Icc 0 x, ∃ G', HasDerivAt G G' y ∧ G' ≤ 2 / t * G y := fun y hy ↦
    exists_hasDerivAt_one_sub_rpow hN ht htT' (hy.2.trans hxt)
  have hgr := le_exp_mul_of_deriv_le hx hder
  have ha0 : 0 ≤ 2 / t * x := by positivity
  have ha1 : 2 / t * x ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one ht]
    linarith
  have hexp : Real.exp (2 / t * x) ≤ 1 + 4 / t * x := by
    have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le
      (show |2 / t * x| ≤ 1 by rwa [abs_of_nonneg ha0]))).2
    have h' : (2 / t * x) ^ 2 ≤ 2 / t * x := by
      rw [sq]
      exact mul_le_of_le_one_left ha0 ha1
    have : 4 / t * x = 2 * (2 / t * x) := by ring
    linarith
  refine hgr.trans ((mul_le_mul_of_nonneg_right hexp hG0).trans_eq ?_)
  simp only [hG, sub_zero]

/-- The conclusion of `exists_radial_taylor`, for the constants `τ` and `K`. -/
private def RadialTaylorBound (τ K : ℝ) : Prop :=
  ∀ (N : ℕ) (A B r₀ : ℝ) (h h' h'' : ℝ → ℝ), 2 ≤ N → 0 ≤ B →
      τ ≤ A - B / √2 → 0 < r₀ → A * (1 + r₀ ^ 2) ^ N = 1 →
      (∀ r, HasDerivAt h (h' r) r) → (∀ r, HasDerivAt h' (h'' r) r) →
      (∀ r, 0 ≤ r → |h r| ≤ N / √2 * r ^ 2 * √(1 + r ^ 2) ^ N) →
      (∀ r, 0 ≤ r → |h' r| ≤ √2 * N * r * √(1 + r ^ 2) ^ N) →
      (∀ r, 0 ≤ r → |h'' r| ≤ 2 * N * (1 + N * r ^ 2) * √(1 + r ^ 2) ^ (N - 2)) →
      ∀ r, 0 < r → A * (1 + r ^ 2) ^ N - B * h r < 1 →
        r ^ 2 / (1 + r ^ 2) ≤ r₀ ^ 2 / (1 + r₀ ^ 2) +
          B * h r₀ / (N * A * (1 + r₀ ^ 2) ^ (N + 1)) + K * B ^ 2 * (r₀ ^ 2 / (1 + r₀ ^ 2))

/-- For `N < 2`, `h = 0`: the set `{A (1 + r²)^N < 1}` of a ray is bounded by `r₀`. -/
private theorem sq_div_le_of_mul_pow_lt {N : ℕ} {A r r₀ : ℝ} (hA0 : 0 < A) (hr : 0 < r)
    (hr₀ : 0 < r₀) (hA : A * (1 + r₀ ^ 2) ^ N = 1) (hlt : A * (1 + r ^ 2) ^ N < 1) :
    r ^ 2 / (1 + r ^ 2) ≤ r₀ ^ 2 / (1 + r₀ ^ 2) := by
  rw [← hA] at hlt
  have h3 := lt_of_mul_lt_mul_left hlt hA0.le
  have h4 := lt_of_pow_lt_pow_left₀ N (by positivity) h3
  have hrr : r < r₀ := lt_of_pow_lt_pow_left₀ 2 hr₀.le (by linarith)
  have : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr.le hrr.le 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The mean of `a + c h` on the circle of radius `r` is `a`. -/
private theorem integral_add_mul_harmPart (N : ℕ) (q : ℕ → ℂ) (a c r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (a + c * harmPart N q (r * Complex.exp (θ * Complex.I))) =
      2 * Real.pi * a := by
  have hc : Continuous fun θ : ℝ ↦ harmPart N q (r * Complex.exp (θ * Complex.I)) := by
    simp only [harmPart]
    fun_prop
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((hc.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_harmPart_circle, mul_zero, add_zero,
    smul_eq_mul]
  ring

/-- The bound of `ζ(r) = r² / (1 + r²)` on the ray of angle `θ`, where `ζ(r₀) = 1 - w`. -/
private theorem sq_div_le_of_level {N : ℕ} {q : ℕ → ℂ} {A B K τ w r₀ : ℝ}
    (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (hB : 0 ≤ B) (hA0 : 0 < A) (hK : 0 < K)
    (hw1 : w < 1) (htaylor : RadialTaylorBound τ K) (hAB : τ ≤ A - B / √2) (hr₀ : 0 < r₀)
    (hA : A * (1 + r₀ ^ 2) ^ N = 1) (hζ₀ : r₀ ^ 2 / (1 + r₀ ^ 2) = 1 - w) (r θ : ℝ) (hr : 0 < r)
    (hlt : A * (1 + r ^ 2) ^ N - B * harmPart N q (r * Complex.exp (θ * Complex.I)) < 1) :
    r ^ 2 / (1 + r ^ 2) ≤ (1 + K * B ^ 2) * (1 - w) +
      B / (N * A * (1 + r₀ ^ 2) ^ (N + 1)) *
        harmPart N q (r₀ * Complex.exp (θ * Complex.I)) := by
  rcases lt_or_ge N 2 with h2 | h2
  · have h0 (z : ℂ) : harmPart N q z = 0 := by
      rw [harmPart, Finset.Icc_eq_empty (by omega), Finset.sum_empty, Complex.zero_re]
    rw [h0, mul_zero, sub_zero] at hlt
    simp only [h0, mul_zero, add_zero]
    refine ((sq_div_le_of_mul_pow_lt hA0 hr hr₀ hA hlt).trans_eq hζ₀).trans
      (le_mul_of_one_le_left (by linarith) ?_)
    exact le_add_of_nonneg_right (by positivity)
  have := htaylor N A B r₀ (fun r ↦ harmPart N q (r * Complex.exp (θ * Complex.I)))
    (harmPartDeriv N q θ) (harmPartDeriv2 N q θ) h2 hB hAB hr₀ hA
    (hasDerivAt_harmPart N q θ) (hasDerivAt_harmPartDeriv N q θ)
    (fun s hs ↦ (abs_harmPart_le hq _).trans_eq (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs]))
    (fun s hs ↦ abs_harmPartDeriv_le hq θ hs)
    (fun s hs ↦ abs_harmPartDeriv2_le hq θ hs) r hr hlt
  rw [hζ₀] at this
  refine this.trans_eq ?_
  ring

/-- The measure of the set `{A (1 + |z|²)^N - B h < 1}`, from Taylor's formula on each ray and the
mean value property of `h`. -/
private theorem chordalMeasure_real_le_of_level {q : ℕ → ℂ} {A B K τ : ℝ} {E : Set ℂ}
    (hN : N ≠ 0) (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (hB : 0 ≤ B) (hA0 : 0 < A)
    (hA1 : A < 1) (hK : 0 < K)
    (htaylor : RadialTaylorBound τ K)
    (hAB : τ ≤ A - B / √2)
    (hE : ∀ z ∈ E, A * (1 + ‖z‖ ^ 2) ^ N - B * harmPart N q z < 1) :
    chordalMeasure.real E ≤ (1 + K * B ^ 2) * (1 - A ^ (1 / (N : ℝ))) := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set w := A ^ (1 / (N : ℝ)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hA0 _
  have hw1 : w < 1 := Real.rpow_lt_one hA0.le hA1 (by positivity)
  have hwN : w ^ N = A := by
    rw [hw, one_div]
    exact Real.rpow_inv_natCast_pow hA0.le hN
  set r₀ := √(w⁻¹ - 1)
  have hwi : 0 < w⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hw0).2 hw1)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 hwi
  have h1r : 1 + r₀ ^ 2 = w⁻¹ := by rw [Real.sq_sqrt hwi.le]; ring
  have hA : A * (1 + r₀ ^ 2) ^ N = 1 := by
    rw [h1r, inv_pow, hwN, mul_inv_cancel₀ hA0.ne']
  have hζ₀ : r₀ ^ 2 / (1 + r₀ ^ 2) = 1 - w := by
    rw [h1r, Real.sq_sqrt hwi.le]
    field_simp
  set c := B / (N * A * (1 + r₀ ^ 2) ^ (N + 1))
  set H : ℝ → ℝ := fun θ ↦ harmPart N q (r₀ * Complex.exp (θ * Complex.I)) with hH
  set Z : ℝ → ℝ := fun θ ↦ (1 + K * B ^ 2) * (1 - w) + c * H θ
  have hHc : Continuous H := by
    simp only [hH, harmPart]
    fun_prop
  have hZc : Continuous Z := by fun_prop
  have hray : ∀ (r θ : ℝ), 0 < r →
      A * (1 + r ^ 2) ^ N - B * harmPart N q (r * Complex.exp (θ * Complex.I)) < 1 →
        r ^ 2 / (1 + r ^ 2) ≤ Z θ :=
    sq_div_le_of_level hq hB hA0 hK hw1 htaylor hAB hr₀ hA hζ₀
  have hZ0 : ∀ θ, 0 ≤ Z θ := by
    intro θ
    have hcont : Continuous fun r : ℝ ↦
        A * (1 + r ^ 2) ^ N - B * harmPart N q (r * Complex.exp (θ * Complex.I)) := by
      simp only [harmPart]
      fun_prop
    have h0 : A * (1 + (0 : ℝ) ^ 2) ^ N -
        B * harmPart N q ((0 : ℝ) * Complex.exp (θ * Complex.I)) < 1 := by
      have : harmPart N q 0 = 0 := by
        rw [harmPart, Finset.sum_eq_zero fun n hn ↦ ?_, Complex.zero_re]
        rw [zero_pow (by have := (Finset.mem_Icc.1 hn).1; omega), mul_zero]
      simpa [this] using hA1
    have hev := (hcont.continuousAt.eventually_lt_const h0).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact (by positivity : (0 : ℝ) ≤ r ^ 2 / (1 + r ^ 2)).trans (hray r θ hr0 hr)
  have hmean : ∫ θ in (-Real.pi)..Real.pi, Z θ =
      2 * Real.pi * ((1 + K * B ^ 2) * (1 - w)) := integral_add_mul_harmPart N q _ c r₀
  refine (chordalMeasure_le_of_radial hZc hZ0 fun r θ hr hz ↦ hray r θ hr ?_).trans_eq ?_
  · have := hE _ hz
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at this
  · rw [hmean]
    field_simp

/-- The constants `A = (t - x) / (T - x)` and `B = 2 √T √x / (T - x)` of Step 5, `x = 1 - T`,
satisfy the assumptions of Steps 3 and 4. -/
private theorem level_constants {t₀ t T x : ℝ} (ht0 : 0 < t₀) (ht1 : t₀ < 1) (ht : t₀ ≤ t)
    (htT : t < T) (hT1 : T ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ t₀ ^ 2 / 128) (hxT : x = 1 - T) :
    0 < (t - x) / (T - x) ∧ (t - x) / (T - x) < 1 ∧ 0 ≤ 2 * √T * √x / (T - x) ∧
      (2 * √T * √x / (T - x)) ^ 2 ≤ 16 * x ∧
      t₀ / 4 ≤ (t - x) / (T - x) - 2 * √T * √x / (T - x) / √2 := by
  have ht2 : t₀ ^ 2 ≤ t₀ := by nlinarith
  have : x ≤ t / 2 := by linarith
  have : x ≤ 1 / 4 := by nlinarith
  set A := (t - x) / (T - x) with hA
  set B := 2 * √T * √x / (T - x) with hB
  have hTx : 1 / 2 ≤ T - x := by linarith
  have hTx0 : 0 < T - x := by linarith
  have hA0 : 0 < A := div_pos (by linarith) hTx0
  have hA1 : A < 1 := (div_lt_one hTx0).2 (by linarith)
  have hB0 : 0 ≤ B := by positivity
  have hsT : √T ≤ 1 := Real.sqrt_le_one.2 hT1
  have hB4 : B ≤ 4 * √x := by
    rw [hB, div_le_iff₀ hTx0]
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.2 hsT),
      mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.2 hTx)]
  have h16 : B ^ 2 ≤ 16 * x := by
    refine (pow_le_pow_left₀ hB0 hB4 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hx0]
    norm_num
  have h1 : t₀ / 2 ≤ A := by
    rw [hA, le_div_iff₀ hTx0]
    nlinarith
  have h2 : B / √2 ≤ t₀ / 4 := by
    have h3 : √x ≤ t₀ / (8 * √2) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    rw [div_le_iff₀ (by positivity)]
    refine hB4.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans ?_)
    have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    refine le_of_eq ?_
    linear_combination -2 * t₀ * hs2
  exact ⟨hA0, hA1, hB0, h16, by linarith⟩

/-- The last inequality of Step 5. -/
private theorem one_add_mul_one_add_le {t₀ t K x : ℝ} (ht0 : 0 < t₀) (ht : t₀ ≤ t) (hK : 0 ≤ K)
    (hx0 : 0 ≤ x) (hx1 : x ≤ t₀ ^ 2 / 128) (ht1 : t₀ < 1) :
    (1 + K * (16 * x)) * (1 + 4 / t * x) ≤ 1 + (48 * K + 4 / t₀) * x := by
  have h6 : 4 / t * x ≤ 4 / t₀ * x := by gcongr
  have h7 : 4 / t₀ * x ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
    nlinarith
  have : 0 ≤ 4 / t₀ * x := by positivity
  have hKx : 0 ≤ K * x := mul_nonneg hK hx0
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h6) (by positivity)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h7 hKx]

/-- Step 5 for one family with `u(0) = T`, with `K` the constant of `exists_radial_taylor`. -/
private theorem famSuperlevel_le_of_normalForm {t₀ t K : ℝ} (hN : N ≠ 0)
    (hR : IsNormalizedFamily N R) (ht0 : 0 < t₀) (ht1 : t₀ < 1) (hK : 0 < K)
    (htaylor : RadialTaylorBound (t₀ / 4) K)
    (h0 : famDensity N R 0 = famSup N R)
    (hT : max (1 - t₀ ^ 2 / 128) ((1 + t₀) / 2) ≤ famSup N R) (ht : t ∈ Icc t₀ (famSup N R)) :
    famSuperlevel N R t ≤ (1 + (48 * K + 4 / t₀) * (1 - famSup N R)) *
      (1 - (t / famSup N R) ^ (1 / (N : ℝ))) := by
  obtain ⟨q, hq, hle⟩ := hR.exists_density_le h0
  have hTm := hR.famSup_mem
  set T := famSup N R
  have htpos : 0 < t := ht0.trans_le ht.1
  have hT0 : 0 < T := hTm.1
  have : (1 : ℝ) / N ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 hN)
  rcases eq_or_lt_of_le ht.2 with htT | htT
  · have he : {z | t < famDensity N R z} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦
        (lt_of_lt_of_le (show t < famDensity N R z from hz)
          (htT ▸ hR.density_le_famSup z)).false
    rw [famSuperlevel, he, measureReal_empty, htT, div_self hT0.ne', Real.one_rpow, sub_self,
      mul_zero]
  set x := 1 - T with hxT
  have hx0 : 0 ≤ x := sub_nonneg.2 hTm.2
  have hx1 : x ≤ t₀ ^ 2 / 128 := by linarith [(le_max_left _ _).trans hT]
  have hxt : x ≤ t / 2 := by nlinarith [ht.1]
  obtain ⟨hA0, hA1, hB0, h16, hAB⟩ := level_constants ht0 ht1 ht.1 htT hTm.2 hx0 hx1 hxT
  have hTx0 : 0 < T - x := by nlinarith [ht.1]
  set A := (t - x) / (T - x) with hA
  set B := 2 * √T * √x / (T - x) with hB
  set E := {z | t < famDensity N R z}
  have hEh : ∀ z ∈ E, A * (1 + ‖z‖ ^ 2) ^ N - B * harmPart N q z < 1 := by
    intro z hz
    have hw : 0 < (1 + ‖z‖ ^ 2) ^ N := by positivity
    have h1 := lt_of_lt_of_le (show t < famDensity N R z from hz) (hle z)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hw] at h1
    have h2 : A * (1 + ‖z‖ ^ 2) ^ N - B * harmPart N q z =
        ((t - x) * (1 + ‖z‖ ^ 2) ^ N - 2 * √T * √x * harmPart N q z) / (T - x) := by
      rw [hA, hB]
      ring
    rw [h2, div_lt_one hTx0]
    linarith
  have hbound := chordalMeasure_real_le_of_level hN hq hB0 hA0 hA1 hK htaylor hAB hEh
  have h5 := one_sub_div_rpow_le N htpos htT.le hx0 hxt
  have hζ : 0 ≤ 1 - A ^ (1 / (N : ℝ)) :=
    sub_nonneg.2 (Real.rpow_le_one hA0.le hA1.le (by positivity))
  have hζ' : 0 ≤ 1 - (t / T) ^ (1 / (N : ℝ)) :=
    sub_nonneg.2 (Real.rpow_le_one (by positivity) ((div_le_one hT0).2 htT.le) (by positivity))
  refine hbound.trans ((mul_le_mul (by gcongr : 1 + K * B ^ 2 ≤ 1 + K * (16 * x)) h5 hζ
    (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_mul_one_add_le ht0 ht.1 hK.le hx0 hx1 ht1) hζ'

/-- **Lemma 2.1**, for normalized families. The constants do not depend on `N`. -/
theorem exists_famSuperlevel_le {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ T₀ ∈ Ioo t₀ 1, ∃ C₀ > 0, ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 → IsNormalizedFamily N R →
      T₀ ≤ famSup N R → ∀ t ∈ Icc t₀ (famSup N R),
        famSuperlevel N R t ≤ (1 + C₀ * (1 - famSup N R)) *
          (1 - (t / famSup N R) ^ (1 / (N : ℝ))) := by
  obtain ⟨ht0, ht1⟩ := ht₀
  obtain ⟨K, hK, htaylor⟩ := exists_radial_taylor (τ := t₀ / 4) (by positivity)
  set T₀ := max (1 - t₀ ^ 2 / 128) ((1 + t₀) / 2)
  have : t₀ ^ 2 ≤ t₀ := by nlinarith
  refine ⟨T₀, ⟨lt_max_of_lt_right (by linarith), max_lt (by nlinarith) (by linarith)⟩,
    48 * K + 4 / t₀, by positivity, fun N k R hN hR hT t ht ↦ ?_⟩
  obtain ⟨a, b, hab, h0⟩ := hR.exists_normalForm
  have hR' := hR.rotate hab
  have hsup := famSup_rotate (N := N) (R := R) hab hR.natDegree_le
  have hmu : famSuperlevel N (fun j ↦ rotatePolynomial a b N (R j)) = famSuperlevel N R :=
    famSuperlevel_congr hab (famDensity_rotate hab hR.natDegree_le)
  rw [← hmu, ← hsup]
  exact famSuperlevel_le_of_normalForm hN hR' ht0 ht1 hK htaylor (h0.trans hsup.symm)
    (hsup.symm ▸ hT) (hsup.symm ▸ ht)

end ConcStab
