/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Basic

/-!
# Estimates for `h = Re Q` (Step 2 of the proof of Lemma 2.1)

`Q = ∑_{n ≥ 2} q_n e_n` with `∑ |q_n|² ≤ 1`, `e_n(z) = √(N choose n) zⁿ`, and `h = Re Q`.

Deviation from the paper: the constant in (14) is `√2`; the printed `1` is not correct for `N ≥ 3`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- `h(z) = Re ∑_{n=2}^N q_n √(N choose n) zⁿ`. -/
noncomputable def harmPart (N : ℕ) (q : ℕ → ℂ) (z : ℂ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * z ^ n).re

/-- The first radial derivative of `h` at `r e^{iθ}`. -/
noncomputable def harmPartDeriv (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * n * r ^ (n - 1) *
    Complex.exp (n * θ * Complex.I)).re

/-- The second radial derivative of `h` at `r e^{iθ}`. -/
noncomputable def harmPartDeriv2 (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * (n * (n - 1)) * r ^ (n - 2) *
    Complex.exp (n * θ * Complex.I)).re

variable {N : ℕ} {q : ℕ → ℂ}

/-- Cauchy-Schwarz in `n`: the common step of (13)-(15). -/
private theorem abs_re_sum_le (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (c : ℕ → ℂ)
    (a : ℕ → ℝ) (hc : ∀ n ∈ Finset.Icc 2 N, ‖c n‖ = ‖q n‖ * a n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ n ∈ Finset.Icc 2 N, a n ^ 2 ≤ B ^ 2) :
    |(∑ n ∈ Finset.Icc 2 N, c n).re| ≤ B := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.sum_congr rfl hc]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have h1 : √(∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 hq
  have h2 : √(∑ n ∈ Finset.Icc 2 N, a n ^ 2) ≤ B :=
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hB)
  calc _ ≤ 1 * B := mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one
    _ = B := one_mul B

/-- The shift `n = k + 2` in the binomial sums. -/
private theorem sum_Icc_two_eq (hN : 2 ≤ N) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 2 N, f n = ∑ k ∈ Finset.range (N - 2 + 1), f (k + 2) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by congr 1; omega) fun k _ ↦ by rw [add_comm]

/-- `n (n - 1) (N choose n) = N (N - 1) (N - 2 choose n - 2)`, with `n = k + 2`. -/
private theorem cast_choose_add_two (hN : 2 ≤ N) (k : ℕ) :
    ((k : ℝ) + 2) * ((k : ℝ) + 1) * (N.choose (k + 2) : ℝ) =
      N * (N - 1) * ((N - 2).choose k : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (M + 1) (k + 1)
  have h2 := Nat.add_one_mul_choose_eq M k
  have key : (k + 2) * (k + 1) * (M + 2).choose (k + 2) = (M + 2) * (M + 1) * M.choose k :=
    calc (k + 2) * (k + 1) * (M + 2).choose (k + 2)
        = (k + 1) * ((M + 2).choose (k + 2) * (k + 2)) := by ring
      _ = (k + 1) * ((M + 2) * (M + 1).choose (k + 1)) := by rw [← h1]
      _ = (M + 2) * ((M + 1).choose (k + 1) * (k + 1)) := by ring
      _ = (M + 2) * ((M + 1) * M.choose k) := by rw [← h2]
      _ = _ := by ring
  rw [Nat.add_sub_cancel]
  have := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at this ⊢
  linear_combination this

/-- The binomial theorem in the form used here. -/
private theorem sum_choose_mul_pow (M : ℕ) (y : ℝ) :
    ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * y ^ k = (1 + y) ^ M := by
  rw [add_comm (1 : ℝ), add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]

/-- The second derivative of `x² (1 + x)^M`, expanded in two ways. -/
private theorem sum_add_two_mul_choose (M : ℕ) (y : ℝ) :
    ∑ k ∈ Finset.range (M + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (M.choose k : ℝ) * y ^ k =
      2 * (1 + y) ^ M + 4 * y * (M * (1 + y) ^ (M - 1)) +
        y ^ 2 * (M * ((M - 1 : ℕ) * (1 + y) ^ (M - 1 - 1))) := by
  have hF : (fun x : ℝ ↦ x ^ 2 * (1 + x) ^ M) =
      fun x ↦ ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * x ^ (k + 2) := by
    funext x
    rw [← sum_choose_mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpow (m : ℕ) (x : ℝ) : HasDerivAt (fun x ↦ (1 + x) ^ m) (m * (1 + x) ^ (m - 1)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).fun_pow m
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2 * (1 + x) ^ M) =
      fun x : ℝ ↦ 2 * x * (1 + x) ^ M + x ^ 2 * (M * (1 + x) ^ (M - 1)) := by
    funext x
    exact (((hasDerivAt_pow 2 x).mul (hpow M x)).congr_deriv (by simp)).deriv
  have hd2 : deriv (fun x : ℝ ↦ x ^ 2 * (1 + x) ^ M) = fun x : ℝ ↦
      ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * (((k + 2 : ℕ) : ℝ) * x ^ (k + 1)) := by
    funext x
    rw [hF]
    exact (HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow (k + 2) x).const_mul _).deriv
  have h1 : HasDerivAt (deriv (fun x : ℝ ↦ x ^ 2 * (1 + x) ^ M))
      (2 * (1 + y) ^ M + 2 * y * (M * (1 + y) ^ (M - 1)) +
        (2 * y * (M * (1 + y) ^ (M - 1)) +
          y ^ 2 * (M * ((M - 1 : ℕ) * (1 + y) ^ (M - 1 - 1))))) y := by
    rw [hd1]
    have a := (((hasDerivAt_id y).const_mul 2).mul (hpow M y)).add
      ((hasDerivAt_pow 2 y).mul ((hpow (M - 1) y).const_mul (M : ℝ)))
    exact a.congr_deriv (by simp)
  have h2 : HasDerivAt (deriv (fun x : ℝ ↦ x ^ 2 * (1 + x) ^ M))
      (∑ k ∈ Finset.range (M + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (M.choose k : ℝ) * y ^ k) y := by
    rw [hd2]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    refine (((hasDerivAt_pow (k + 1) y).const_mul _).const_mul _).congr_deriv ?_
    push_cast
    ring
  rw [h2.unique h1]
  ring

/-- The sum of (13). -/
private theorem sum_choose_le (hN : 2 ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ Finset.Icc 2 N, (N.choose n : ℝ) * y ^ n ≤ (N : ℝ) ^ 2 / 2 * y ^ 2 * (1 + y) ^ N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : (0 : ℝ) ≤ N * (N - 1) := by nlinarith
  rw [sum_Icc_two_eq hN]
  have hle : ∀ k ∈ Finset.range (N - 2 + 1), (N.choose (k + 2) : ℝ) * y ^ (k + 2) ≤
      N * (N - 1) / 2 * y ^ 2 * (((N - 2).choose k : ℝ) * y ^ k) := by
    intro k _
    have h2 : (2 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have := cast_choose_add_two hN k
    have h3 : (N.choose (k + 2) : ℝ) ≤ N * (N - 1) / 2 * ((N - 2).choose k : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (N.choose (k + 2)).cast_nonneg (α := ℝ)]
    calc _ ≤ N * (N - 1) / 2 * ((N - 2).choose k : ℝ) * y ^ (k + 2) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum, sum_choose_mul_pow]
  have h1 : (1 + y) ^ (N - 2) ≤ (1 + y) ^ N := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (N : ℝ) * (N - 1) / 2 ≤ (N : ℝ) ^ 2 / 2 := by nlinarith
  gcongr

/-- The sum of (14). -/
private theorem sum_sq_mul_choose_le (hN : 2 ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ 2 * (N.choose n : ℝ) * y ^ (n - 1) ≤
      2 * (N : ℝ) ^ 2 * y * (1 + y) ^ N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : (0 : ℝ) ≤ N * (N - 1) := by nlinarith
  rw [sum_Icc_two_eq hN]
  have hle : ∀ k ∈ Finset.range (N - 2 + 1),
      ((k + 2 : ℕ) : ℝ) ^ 2 * (N.choose (k + 2) : ℝ) * y ^ (k + 2 - 1) ≤
        2 * (N * (N - 1)) * y * (((N - 2).choose k : ℝ) * y ^ k) := by
    intro k _
    have h2 : ((k : ℝ) + 2) ^ 2 ≤ 2 * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have h3 : ((k : ℝ) + 2) ^ 2 * (N.choose (k + 2) : ℝ) ≤
        2 * (N * (N - 1)) * ((N - 2).choose k : ℝ) := by
      have := cast_choose_add_two hN k
      nlinarith [mul_le_mul_of_nonneg_right h2 (N.choose (k + 2)).cast_nonneg (α := ℝ)]
    rw [show k + 2 - 1 = k + 1 by omega]
    push_cast
    calc _ ≤ 2 * (N * (N - 1)) * ((N - 2).choose k : ℝ) * y ^ (k + 1) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum, sum_choose_mul_pow]
  have h1 : (1 + y) ^ (N - 2) ≤ (1 + y) ^ N := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (N : ℝ) * (N - 1) ≤ (N : ℝ) ^ 2 := by nlinarith
  gcongr

/-- The sum of (15). -/
private theorem sum_sq_mul_sq_choose_le (hN : 2 ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) * (n - 1)) ^ 2 * (N.choose n : ℝ) * y ^ (n - 2) ≤
      4 * (N : ℝ) ^ 2 * (1 + N * y) ^ 2 * (1 + y) ^ (N - 2) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : (0 : ℝ) ≤ N * (N - 1) := by nlinarith
  have heq : ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) * (n - 1)) ^ 2 * (N.choose n : ℝ) * y ^ (n - 2) =
      N * (N - 1) * ∑ k ∈ Finset.range (N - 2 + 1),
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((N - 2).choose k : ℝ) * y ^ k := by
    rw [sum_Icc_two_eq hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination ((k : ℝ) + 2) * ((k : ℝ) + 1) * y ^ k * cast_choose_add_two hN k
  rw [heq, sum_add_two_mul_choose]
  set M := N - 2
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (by omega : M ≤ N)
  have hM1 : ((M - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : M - 1 ≤ N)
  have h1 : (1 + y) ^ (M - 1) ≤ (1 + y) ^ M := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1 + y) ^ (M - 1 - 1) ≤ (1 + y) ^ M := pow_le_pow_right₀ (by linarith) (by omega)
  have hS : 2 * (1 + y) ^ M + 4 * y * (M * (1 + y) ^ (M - 1)) +
      y ^ 2 * (M * ((M - 1 : ℕ) * (1 + y) ^ (M - 1 - 1))) ≤
        4 * (1 + N * y) ^ 2 * (1 + y) ^ M := by
    have a : 4 * y * (M * (1 + y) ^ (M - 1)) ≤ 4 * y * (N * (1 + y) ^ M) := by gcongr
    have b : y ^ 2 * (M * ((M - 1 : ℕ) * (1 + y) ^ (M - 1 - 1))) ≤
        y ^ 2 * (N * (N * (1 + y) ^ M)) := by gcongr
    have c : 0 ≤ (2 + 4 * (N * y) + 3 * (N * y) ^ 2) * (1 + y) ^ M := by positivity
    nlinarith
  have h3 : (N : ℝ) * (N - 1) ≤ (N : ℝ) ^ 2 := by nlinarith
  refine (mul_le_mul h3 hS (by positivity) (by positivity)).trans_eq (by ring)

/-- `√(x)^(2 m) = x^m`. -/
private theorem sqrt_pow_sq {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : (√x ^ m) ^ 2 = x ^ m := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]

/-- For `N < 2` there are no terms. -/
private theorem Icc_two_eq_empty (hN : ¬ 2 ≤ N) : Finset.Icc 2 N = ∅ :=
  Finset.Icc_eq_empty (by omega)


/-- The first radial derivative. -/
theorem hasDerivAt_harmPart (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ harmPart N q (r * Complex.exp (θ * Complex.I)))
      (harmPartDeriv N q θ r) r := by
  have hfun : (fun r : ℝ ↦ harmPart N q (r * Complex.exp (θ * Complex.I))) = fun r : ℝ ↦
      (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * Complex.exp (n * θ * Complex.I) *
        (r : ℂ) ^ n).re := by
    funext r
    refine congrArg Complex.re (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [mul_pow, ← Complex.exp_natCast_mul, ← mul_assoc (n : ℂ)]
    ring
  rw [hfun]
  have h : HasDerivAt (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 2 N,
      q n * (√(N.choose n) : ℝ) * Complex.exp (n * θ * Complex.I) * (r : ℂ) ^ n)
      (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * n * r ^ (n - 1) *
        Complex.exp (n * θ * Complex.I)) r := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    refine (((hasDerivAt_pow n (r : ℂ)).comp_ofReal).const_mul _).congr_deriv ?_
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h

/-- The second radial derivative. -/
theorem hasDerivAt_harmPartDeriv (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) :
    HasDerivAt (harmPartDeriv N q θ) (harmPartDeriv2 N q θ r) r := by
  have h : HasDerivAt (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 2 N,
      q n * (√(N.choose n) : ℝ) * n * r ^ (n - 1) * Complex.exp (n * θ * Complex.I))
      (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * (n * (n - 1)) * r ^ (n - 2) *
        Complex.exp (n * θ * Complex.I)) r := by
    refine HasDerivAt.fun_sum fun n hn ↦ ?_
    have h2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
    refine ((((hasDerivAt_pow (n - 1) (r : ℂ)).comp_ofReal).const_mul _).mul_const _).congr_deriv
      ?_
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.sub_sub, Nat.cast_one]
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h

/-- (13). -/
theorem abs_harmPart_le (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (z : ℂ) :
    |harmPart N q z| ≤ N / √2 * ‖z‖ ^ 2 * √(1 + ‖z‖ ^ 2) ^ N := by
  by_cases hN : 2 ≤ N
  swap
  · rw [harmPart, Icc_two_eq_empty hN, Finset.sum_empty, Complex.zero_re, abs_zero]
    positivity
  refine abs_re_sum_le hq _ (fun n ↦ √(N.choose n) * ‖z‖ ^ n) (fun n _ ↦ ?_) (by positivity) ?_
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_assoc]
  have h := sum_choose_le hN (sq_nonneg ‖z‖)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ ?_) (h.trans_eq ?_)
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, mul_comm n]
  · rw [mul_pow, mul_pow, sqrt_pow_sq (by positivity), div_pow, Real.sq_sqrt zero_le_two]

/-- (14), with the constant corrected. -/
theorem abs_harmPartDeriv_le (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (θ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : |harmPartDeriv N q θ r| ≤ √2 * N * r * √(1 + r ^ 2) ^ N := by
  by_cases hN : 2 ≤ N
  swap
  · rw [harmPartDeriv, Icc_two_eq_empty hN, Finset.sum_empty, Complex.zero_re, abs_zero]
    positivity
  refine abs_re_sum_le hq _ (fun n ↦ √(N.choose n) * n * r ^ (n - 1)) (fun n _ ↦ ?_)
    (by positivity) ?_
  · have he : ‖Complex.exp (n * θ * Complex.I)‖ = 1 := by
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (n * θ)
    simp only [norm_mul, norm_pow, Complex.norm_real, he, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg hr, Complex.norm_natCast, mul_one]
    ring
  have h := sum_sq_mul_choose_le hN (sq_nonneg r)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ ?_) (h.trans_eq ?_)
  · rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul,
      mul_comm (n - 1)]
    ring
  · rw [mul_pow, mul_pow, mul_pow, sqrt_pow_sq (by positivity), Real.sq_sqrt zero_le_two]

/-- (15), with an explicit constant. -/
theorem abs_harmPartDeriv2_le (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (θ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    |harmPartDeriv2 N q θ r| ≤ 2 * N * (1 + N * r ^ 2) * √(1 + r ^ 2) ^ (N - 2) := by
  by_cases hN : 2 ≤ N
  swap
  · rw [harmPartDeriv2, Icc_two_eq_empty hN, Finset.sum_empty, Complex.zero_re, abs_zero]
    positivity
  refine abs_re_sum_le hq _ (fun n ↦ √(N.choose n) * (n * (n - 1)) * r ^ (n - 2)) (fun n hn ↦ ?_)
    (by positivity) ?_
  · have he : ‖Complex.exp (n * θ * Complex.I)‖ = 1 := by
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (n * θ)
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans one_le_two (Finset.mem_Icc.1 hn).1
    have hsub : ‖(n : ℂ) - 1‖ = n - 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 h1)]
    simp only [norm_mul, norm_pow, Complex.norm_real, he, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg hr, Complex.norm_natCast, hsub, mul_one]
    ring
  have h := sum_sq_mul_sq_choose_le hN (sq_nonneg r)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ ?_) (h.trans_eq ?_)
  · rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul,
      mul_comm (n - 2)]
    ring
  · rw [mul_pow, mul_pow, mul_pow, sqrt_pow_sq (by positivity)]
    ring

/-- The mean value of `h` on the circles of centre `0` is `h(0) = 0`. -/
theorem integral_harmPart_circle (N : ℕ) (q : ℕ → ℂ) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, harmPart N q (r * Complex.exp (θ * Complex.I)) = 0 := by
  have h0 : ∀ n ∈ Finset.Icc 2 N,
      ∫ θ in (-Real.pi)..Real.pi, q n * (√(N.choose n) : ℝ) *
        ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n = 0 := by
    intro n hn
    have hn0 : (n : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.2 ?_) Complex.I_ne_zero
      have := (Finset.mem_Icc.1 hn).1
      omega
    have hfun (θ : ℝ) : q n * (√(N.choose n) : ℝ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n =
        q n * (√(N.choose n) : ℝ) * (r : ℂ) ^ n * Complex.exp ((n * Complex.I) * θ) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]
      ring_nf
    have hper : Complex.exp ((n * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp ((n * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    simp only [hfun]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hn0, hper, sub_self,
      zero_div, mul_zero]
  have hint : ∀ n ∈ Finset.Icc 2 N, IntervalIntegrable (fun θ : ℝ ↦ q n * (√(N.choose n) : ℝ) *
      ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n) volume (-Real.pi) Real.pi :=
    fun n _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hre := Complex.reCLM.intervalIntegral_comp_comm (IntervalIntegrable.sum _ hint)
  simp only [Finset.sum_apply, Complex.reCLM_apply] at hre
  simp only [harmPart]
  rw [hre, intervalIntegral.integral_finsetSum hint, Finset.sum_eq_zero h0, Complex.zero_re]

end ConcStab
