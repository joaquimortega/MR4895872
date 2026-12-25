/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.ChordalDiscs

/-!
# The space `𝒫_N`: basis, kernel, distribution functions, normal form

Section 1 and the beginning of Section 2 of the paper. The estimates are proved for finite families
`P₁, …, P_k` of polynomials with `∑ ‖P_j‖² = 1` and `u = ∑ |P_j|² / (1 + |z|²)^N`: one polynomial is
the case `k = 1`, and the operators of Section 6 are the general case.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {P Q : ℂ[X]}

/-! ### Coefficients, basis, kernel -/

/-- A monomial `zⁿ z̄ᵐ` with `n, m ≤ N` over the weight is integrable. -/
private lemma integrable_monomial {n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) :
    Integrable (fun z : ℂ ↦ z ^ n * conj z ^ m / (1 + (‖z‖ : ℂ) ^ 2) ^ N) chordalMeasure := by
  have h0 : ∀ z : ℂ, (1 + (‖z‖ : ℂ) ^ 2) ^ N = (((1 + ‖z‖ ^ 2) ^ N : ℝ) : ℂ) := fun z ↦ by
    push_cast; rfl
  have hne : ∀ z : ℂ, (1 + (‖z‖ : ℂ) ^ 2) ^ N ≠ 0 := fun z ↦ by
    rw [h0]; exact Complex.ofReal_ne_zero.2 (by positivity)
  refine Integrable.of_bound (Continuous.div (by fun_prop) (by fun_prop) hne).aestronglyMeasurable
    1 (ae_of_all _ fun z ↦ ?_)
  have h1 : ∀ k ≤ N, ‖z‖ ^ k ≤ √(1 + ‖z‖ ^ 2) ^ N := fun k hk ↦ by
    have h2 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : 1 ≤ √(1 + ‖z‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖z‖])
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 k).trans (pow_le_pow_right₀ h3 hk)
  rw [norm_div, h0, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_pow,
    norm_pow, Complex.norm_conj, div_le_one (by positivity)]
  refine (mul_le_mul (h1 n hn) (h1 m hm) (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.mul_self_sqrt (by positivity)]

/-- The integrals of the monomials, normalized. -/
private lemma integral_monomial {n m : ℕ} (hn : n ≤ N) :
    (N + 1) * ∫ z : ℂ, z ^ n * conj z ^ m / (1 + (‖z‖ : ℂ) ^ 2) ^ N ∂chordalMeasure =
      if n = m then (N.choose n : ℂ)⁻¹ else 0 := by
  split_ifs with h
  · subst h
    have h1 : ∀ z : ℂ, z ^ n * conj z ^ n / (1 + (‖z‖ : ℂ) ^ 2) ^ N =
        ((‖z‖ ^ (2 * n) / (1 + ‖z‖ ^ 2) ^ N : ℝ) : ℂ) := fun z ↦ by
      rw [← mul_pow, Complex.mul_conj']
      push_cast
      rw [pow_mul]
    have h2 : (N.choose n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    have h3 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    simp only [h1]
    rw [integral_complex_ofReal, integral_norm_pow_div_one_add_pow hn]
    push_cast
    field_simp
  · have h1 := integral_pow_mul_conj_pow_of_ne N h
    push_cast at h1
    rw [h1, mul_zero]

/-- The inner product is hermitian. -/
theorem conj_polyInner (N : ℕ) (P Q : ℂ[X]) : conj (polyInner N P Q) = polyInner N Q P := by
  rw [polyInner, polyInner, map_mul, ← integral_conj]
  congr 1
  · simp
  · congr 1
    funext z
    rw [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm]

/-- The inner product is linear in the first variable for constants. -/
theorem polyInner_C_mul_left (N : ℕ) (c : ℂ) (P Q : ℂ[X]) :
    polyInner N (C c * P) Q = c * polyInner N P Q := by
  rw [polyInner, polyInner, mul_left_comm c, ← integral_const_mul c]
  congr 2
  funext z
  rw [eval_mul, eval_C, mul_assoc, mul_div_assoc]

/-- The inner product is conjugate linear in the second variable for constants. -/
theorem polyInner_C_mul_right (N : ℕ) (c : ℂ) (P Q : ℂ[X]) :
    polyInner N P (C c * Q) = conj c * polyInner N P Q := by
  rw [← conj_polyInner N (C c * Q), polyInner_C_mul_left, map_mul, conj_polyInner]

/-- The inner product of `𝒫_N` in terms of the coefficients. -/
theorem polyInner_eq_sum (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N) :
    polyInner N P Q =
      ∑ n ∈ Finset.range (N + 1), P.coeff n * conj (Q.coeff n) / (N.choose n : ℂ) := by
  have h : ∀ z : ℂ, P.eval z * conj (Q.eval z) / (((1 + ‖z‖ ^ 2) ^ N : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), P.coeff n * conj (Q.coeff m) *
        (z ^ n * conj z ^ m / (1 + (‖z‖ : ℂ) ^ 2) ^ N) := fun z ↦ by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), eval_eq_sum_range' (Nat.lt_succ_of_le hQ),
      map_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow]
    push_cast
    ring
  have hi : ∀ n ∈ Finset.range (N + 1), ∀ m ∈ Finset.range (N + 1),
      Integrable (fun z : ℂ ↦ P.coeff n * conj (Q.coeff m) *
        (z ^ n * conj z ^ m / (1 + (‖z‖ : ℂ) ^ 2) ^ N)) chordalMeasure := fun n hn m hm ↦
    (integrable_monomial (Finset.mem_range_succ_iff.1 hn)
      (Finset.mem_range_succ_iff.1 hm)).const_mul _
  rw [polyInner]
  simp only [h]
  rw [integral_finsetSum _ fun n hn ↦ integrable_finsetSum _ (hi n hn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ (hi n hn), Finset.mul_sum]
  have h2 : ∀ m, (N + 1) * ∫ z : ℂ, P.coeff n * conj (Q.coeff m) *
      (z ^ n * conj z ^ m / (1 + (‖z‖ : ℂ) ^ 2) ^ N) ∂chordalMeasure =
      if n = m then P.coeff n * conj (Q.coeff m) / (N.choose n : ℂ) else 0 := fun m ↦ by
    rw [integral_const_mul, mul_left_comm, integral_monomial (Finset.mem_range_succ_iff.1 hn),
      mul_ite, mul_zero, div_eq_mul_inv]
  simp only [h2]
  rw [Finset.sum_ite_eq, ite_eq_left hn]

/-- `⟨P, P⟩_N = ‖P‖_N²`. -/
theorem polyInner_self (N : ℕ) (P : ℂ[X]) :
    polyInner N P P = ((polyNorm N P ^ 2 : ℝ) : ℂ) := by
  have h : 0 ≤ ((N : ℝ) + 1) * ∫ z, density N P z ∂chordalMeasure :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ by unfold density; positivity)
  rw [polyNorm, Real.sq_sqrt h, polyInner, Complex.ofReal_mul, ← integral_complex_ofReal]
  push_cast
  congr 2
  funext z
  rw [Complex.mul_conj', density]
  push_cast
  rfl

/-- The norm of `𝒫_N` in terms of the coefficients. -/
theorem polyNorm_sq_eq_sum (hP : P.natDegree ≤ N) :
    polyNorm N P ^ 2 = ∑ n ∈ Finset.range (N + 1), ‖P.coeff n‖ ^ 2 / (N.choose n : ℝ) := by
  apply Complex.ofReal_injective
  rw [← polyInner_self, polyInner_eq_sum hP hP, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- The norm of `𝒫_N` is definite. -/
theorem polyNorm_eq_zero_iff (hP : P.natDegree ≤ N) : polyNorm N P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, polyNorm, density]⟩
  have h0 := polyNorm_sq_eq_sum hP
  rw [h, zero_pow two_ne_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg
    fun n _ ↦ by positivity] at h0
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ N
  · have h1 := h0 n (Finset.mem_range_succ_iff.2 hn)
    have h2 : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    simpa [h2] using h1
  · exact coeff_eq_zero_of_natDegree_lt (hP.trans_lt (not_le.1 hn))

/-- The norm of a difference. -/
theorem polyNorm_sub_sq (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N) :
    polyNorm N (P - Q) ^ 2 =
      polyNorm N P ^ 2 + polyNorm N Q ^ 2 - 2 * (polyInner N P Q).re := by
  have hPQ : (P - Q).natDegree ≤ N := (natDegree_sub_le _ _).trans (max_le hP hQ)
  rw [polyNorm_sq_eq_sum hPQ, polyNorm_sq_eq_sum hP, polyNorm_sq_eq_sum hQ,
    polyInner_eq_sum hP hQ, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_sub, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
    Complex.div_natCast_re]
  ring

/-- The functions `e_n(z) = √(N choose n) zⁿ`, `n ≤ N`, are orthonormal in `𝒫_N`. -/
theorem polyInner_basis {n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) :
    polyInner N (C ((√(N.choose n) : ℝ) : ℂ) * X ^ n) (C ((√(N.choose m) : ℝ) : ℂ) * X ^ m) =
      if n = m then 1 else 0 := by
  have h : ∀ i ≤ N, (C ((√(N.choose i) : ℝ) : ℂ) * X ^ i).natDegree ≤ N := fun i hi ↦
    (natDegree_C_mul_X_pow_le _ _).trans hi
  rw [polyInner_eq_sum (h n hn) (h m hm), Finset.sum_eq_single n]
  · simp only [coeff_C_mul_X_pow, ite_true]
    split_ifs with hnm
    · subst hnm
      have h1 : (N.choose n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        Complex.ofReal_natCast, div_self h1]
    · simp
  · intro i _ hi
    simp [hi]
  · exact fun h ↦ absurd (Finset.mem_range_succ_iff.2 hn) h

/-- The reproducing kernel `k_N(·, a)` has degree at most `N`. -/
theorem natDegree_reprKernel_le (N : ℕ) (a : ℂ) : (reprKernel N a).natDegree ≤ N := by
  refine natDegree_pow_le_of_le N ?_ |>.trans_eq (mul_one N)
  rw [add_comm, ← C_1]
  exact natDegree_linear_le

/-- The reproducing formula `⟨P, k_N(·, a)⟩_N = P(a)`. -/
theorem polyInner_reprKernel (hP : P.natDegree ≤ N) (a : ℂ) :
    polyInner N P (reprKernel N a) = P.eval a := by
  rw [polyInner, ← integral_reproducing_polynomial hP a]
  congr 2
  funext z
  simp [reprKernel]

/-- The normalized reproducing kernels have degree at most `N`. -/
theorem natDegree_normKernel_le (N : ℕ) (a : ℂ) : (normKernel N a).natDegree ≤ N := by
  have h := (normKernelMem N a).property
  rw [Polynomial.mem_degreeLE, ← Polynomial.natDegree_le_iff_degree_le] at h
  exact h

/-- A polynomial with `⟨P, P⟩_N = 1` has norm `1`. -/
theorem polyNorm_eq_one_of_polyInner_self (h : polyInner N P P = 1) : polyNorm N P = 1 := by
  rw [polyInner_self, Complex.ofReal_eq_one] at h
  exact (pow_eq_one_iff_of_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 h

/-- The normalized reproducing kernels have norm `1`. -/
theorem polyNorm_normKernel (N : ℕ) (a : ℂ) : polyNorm N (normKernel N a) = 1 := by
  have h : polyInner N (normKernel N a) (normKernel N a) = 1 := by
    have h1 : (reprKernel N a).eval a = ((√(1 + ‖a‖ ^ 2) ^ N : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← pow_mul, mul_comm N, pow_mul,
        Real.sq_sqrt (by positivity), reprKernel, eval_pow, eval_add, eval_one, eval_mul,
        eval_C, eval_X, Complex.conj_mul']
      push_cast
      rfl
    have h2 : ((√(1 + ‖a‖ ^ 2) ^ N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne')
    rw [normKernel, polyInner_C_mul_left, polyInner_C_mul_right,
      polyInner_reprKernel (natDegree_reprKernel_le N a), h1, map_inv₀, Complex.conj_ofReal]
    field_simp
  exact polyNorm_eq_one_of_polyInner_self h

/-- `u_{cQ} = |c|² u_Q`. -/
theorem density_C_mul (N : ℕ) (c : ℂ) (Q : ℂ[X]) (z : ℂ) :
    density N (C c * Q) z = ‖c‖ ^ 2 * density N Q z := by
  rw [density, density, eval_mul, eval_C, norm_mul, mul_pow, mul_div_assoc]

/-- `‖c Q‖_N = |c| ‖Q‖_N`. -/
theorem polyNorm_C_mul (N : ℕ) (c : ℂ) (Q : ℂ[X]) :
    polyNorm N (C c * Q) = ‖c‖ * polyNorm N Q := by
  simp only [polyNorm, density_C_mul, integral_const_mul]
  rw [mul_left_comm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The constant polynomial `1` has norm `1`. -/
theorem polyNorm_one (N : ℕ) : polyNorm N 1 = 1 := by
  have h : normKernel N 0 = 1 := by simp [normKernel, reprKernel]
  rw [← h, polyNorm_normKernel]

/-- The density is nonnegative. -/
theorem density_nonneg (N : ℕ) (P : ℂ[X]) (z : ℂ) : 0 ≤ density N P z := by
  unfold density
  positivity

/-- The density is continuous. -/
theorem continuous_density (N : ℕ) (P : ℂ[X]) : Continuous (density N P) := by
  unfold density
  exact Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity

/-- The pointwise bound `|P(z)|² / (1 + |z|²)^N ≤ ‖P‖_N²`. -/
theorem density_le (hP : P.natDegree ≤ N) (z : ℂ) : density N P z ≤ polyNorm N P ^ 2 := by
  rw [polyNorm, Real.sq_sqrt (mul_nonneg (by positivity)
    (integral_nonneg fun w ↦ density_nonneg N P w))]
  exact norm_eval_sq_div_le hP z

/-- The density of an element of `𝒫_N` is integrable. -/
theorem integrable_density (hP : P.natDegree ≤ N) :
    Integrable (density N P) chordalMeasure := by
  refine Integrable.of_bound (continuous_density N P).aestronglyMeasurable (polyNorm N P ^ 2)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (density_nonneg N P z)]
  exact density_le hP z

/-! ### Families -/

/-- The function `u = ∑ |P_j|² / (1 + |z|²)^N` of a family of polynomials. -/
noncomputable def famDensity (N : ℕ) (P : Fin k → ℂ[X]) (z : ℂ) : ℝ := ∑ j, density N (P j) z

/-- The supremum `T` of `u`. -/
noncomputable def famSup (N : ℕ) (P : Fin k → ℂ[X]) : ℝ := ⨆ z, famDensity N P z

/-- The distribution function `μ(t) = m({u > t})`. -/
noncomputable def famSuperlevel (N : ℕ) (P : Fin k → ℂ[X]) (t : ℝ) : ℝ :=
  chordalMeasure.real {z | t < famDensity N P z}

/-- The polynomials `P_j` have degree at most `N` and `∑ ‖P_j‖_N² = 1`. -/
structure IsNormalizedFamily (N : ℕ) (P : Fin k → ℂ[X]) : Prop where
  natDegree_le : ∀ j, (P j).natDegree ≤ N
  sum_eq_one : ∑ j, polyNorm N (P j) ^ 2 = 1

/-- A polynomial of norm `1` is a normalized family with one element. -/
theorem isNormalizedFamily_single (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    IsNormalizedFamily N ![P] := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [Matrix.cons_val_fin_one]; exact hP
  · simp [h1]

/-- The density of a family with one element. -/
theorem famDensity_single (N : ℕ) (P : ℂ[X]) : famDensity N ![P] = density N P := by
  funext z
  simp [famDensity]

variable {R : Fin k → ℂ[X]}

/-- The supremum for the family of one polynomial. -/
theorem famSup_single (N : ℕ) (P : ℂ[X]) : famSup N ![P] = supDensity N P := by
  rw [famSup, supDensity, famDensity_single]

/-- The distribution function for the family of one polynomial. -/
theorem famSuperlevel_single (N : ℕ) (P : ℂ[X]) :
    famSuperlevel N ![P] = superlevel N P := by
  funext t
  rw [famSuperlevel, superlevel, famDensity_single]

/-- The density of a family is continuous. -/
theorem continuous_famDensity (N : ℕ) (R : Fin k → ℂ[X]) : Continuous (famDensity N R) := by
  unfold famDensity
  exact continuous_finsetSum _ fun j _ ↦ continuous_density N (R j)

/-- The density of a family is nonnegative. -/
theorem famDensity_nonneg (N : ℕ) (R : Fin k → ℂ[X]) (z : ℂ) : 0 ≤ famDensity N R z := by
  exact Finset.sum_nonneg fun j _ ↦ density_nonneg N (R j) z

/-- The density of a family of elements of `𝒫_N` is integrable. -/
theorem integrable_famDensity (hR : ∀ j, (R j).natDegree ≤ N) :
    Integrable (famDensity N R) chordalMeasure :=
  integrable_finsetSum _ fun j _ ↦ integrable_density (hR j)

/-- The distribution function of a family does not increase. -/
theorem antitone_famSuperlevel (N : ℕ) (R : Fin k → ℂ[X]) : Antitone (famSuperlevel N R) :=
  fun _ _ hst ↦ measureReal_mono fun _ hz ↦ lt_of_le_of_lt hst hz

/-- The density of a family is bounded by the sum of the squares of the norms. -/
private lemma famDensity_le_sum (hR : ∀ j, (R j).natDegree ≤ N) (z : ℂ) :
    famDensity N R z ≤ ∑ j, polyNorm N (R j) ^ 2 :=
  Finset.sum_le_sum fun j _ ↦ density_le (hR j) z

/-- The density of a family is bounded above. -/
private lemma bddAbove_famDensity (hR : ∀ j, (R j).natDegree ≤ N) :
    BddAbove (range (famDensity N R)) :=
  ⟨_, forall_mem_range.2 (famDensity_le_sum hR)⟩

/-- The density of a normalized family is at most `1`. -/
theorem IsNormalizedFamily.density_le_one (hR : IsNormalizedFamily N R) (z : ℂ) :
    famDensity N R z ≤ 1 := by
  exact (famDensity_le_sum hR.natDegree_le z).trans_eq hR.sum_eq_one

/-- `u ≤ T`. -/
theorem IsNormalizedFamily.density_le_famSup (hR : IsNormalizedFamily N R) (z : ℂ) :
    famDensity N R z ≤ famSup N R := by
  exact le_ciSup (bddAbove_famDensity hR.natDegree_le) z

/-- `∫ u dm = 1 / (N + 1)`. -/
theorem IsNormalizedFamily.integral_density (hR : IsNormalizedFamily N R) :
    ∫ z, famDensity N R z ∂chordalMeasure = 1 / (N + 1) := by
  have h : ∀ j, ∫ z, density N (R j) z ∂chordalMeasure = polyNorm N (R j) ^ 2 / (N + 1) :=
    fun j ↦ by
      rw [polyNorm, Real.sq_sqrt (mul_nonneg (by positivity)
        (integral_nonneg fun w ↦ density_nonneg N (R j) w)),
        mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero N)]
  unfold famDensity
  rw [integral_finsetSum _ fun j _ ↦ integrable_density (hR.natDegree_le j)]
  simp only [h]
  rw [← Finset.sum_div, hR.sum_eq_one]

/-- `0 < T ≤ 1`. -/
theorem IsNormalizedFamily.famSup_mem (hR : IsNormalizedFamily N R) :
    famSup N R ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ciSup_le hR.density_le_one⟩
  by_contra! h
  have h0 : famDensity N R = 0 := funext fun z ↦
    le_antisymm ((hR.density_le_famSup z).trans h) (famDensity_nonneg N R z)
  have h1 := hR.integral_density
  rw [h0, integral_zero', eq_comm] at h1
  exact one_div_ne_zero (Nat.cast_add_one_ne_zero N) h1

/-- The layer cake formula: `∫_Ω u dm = ∫_0^1 m(Ω ∩ {u > t}) dt`. -/
theorem IsNormalizedFamily.setIntegral_density (hR : IsNormalizedFamily N R) (Ω : Set ℂ) :
    ∫ z in Ω, famDensity N R z ∂chordalMeasure =
      ∫ t in (0 : ℝ)..1, chordalMeasure.real ({z | t < famDensity N R z} ∩ Ω) := by
  have hm : ∀ t : ℝ, MeasurableSet {z | t < famDensity N R z} := fun t ↦
    (isOpen_lt continuous_const (continuous_famDensity N R)).measurableSet
  rw [(integrable_famDensity hR.natDegree_le).restrict.integral_eq_integral_meas_lt
      (ae_of_all _ (famDensity_nonneg N R)),
    intervalIntegral.integral_of_le zero_le_one]
  simp only [measureReal_restrict_apply (hm _)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun t ht ↦ ?_
  have h1 : 1 < t := not_le.1 fun h ↦ ht.2 ⟨ht.1, h⟩
  have h2 : {z | t < famDensity N R z} = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ (hz.trans_le (hR.density_le_one z)).not_gt h1
  rw [h2, empty_inter, measureReal_empty]

/-! ### The constant function and the discs -/

/-- The square of the chordal distance to `0` is continuous. -/
theorem continuous_chordalDist_zero_sq : Continuous fun z : ℂ ↦ chordalDist z 0 ^ 2 :=
  (continuous_chordalDist.comp (continuous_id.prodMk continuous_const)).pow 2

/-- A set with `0 < m(Ω) < 1` has its measure in `(0, 1)`, as a real number. -/
theorem chordalMeasure_real_mem_Ioo {Ω : Set ℂ} (h0 : 0 < chordalMeasure Ω)
    (h1 : chordalMeasure Ω < 1) : chordalMeasure.real Ω ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_pos h0.ne' (measure_ne_top _ _), ?_⟩
  have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 h1
  rwa [ENNReal.toReal_one] at this

/-- The disc `Ω*` has measure `ℓ`. -/
theorem chordalMeasure_centredDisc {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) 1) :
    chordalMeasure.real (centredDisc ℓ) = ℓ := by
  have h : centredDisc ℓ = {w | chordalDist w 0 ≤ √ℓ} := by
    ext z
    exact (Real.le_sqrt (chordalDist_nonneg _ _) hℓ.1).symm
  rw [measureReal_def, h,
    chordalMeasure_setOf_chordalDist_le 0 (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hℓ.2),
    Real.sq_sqrt hℓ.1, ENNReal.toReal_ofReal hℓ.1]

/-- `u₀(z) = (1 + |z|²)^(-N)`, and `1 / (1 + |z|²) = 1 - |z|² / (1 + |z|²)`. -/
theorem density_one_eq (N : ℕ) (z : ℂ) : density N 1 z = (1 - chordalDist z 0 ^ 2) ^ N := by
  have h : 1 - chordalDist z 0 ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
    rw [chordalDist_sq_eq, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_one]
    field_simp
    ring
  rw [h, density, eval_one, norm_one, one_pow, inv_pow, one_div]

/-- `chordalDist z 0 ^ 2` is uniformly distributed on `[0, 1]`. -/
private lemma map_chordalDist_sq :
    chordalMeasure.map (fun z ↦ chordalDist z 0 ^ 2) = volume.restrict (Ioo (0 : ℝ) 1) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg continuous_chordalDist_zero_sq.measurable, lintegral_comp_chordalDist_sq hg]

/-- The concentration of the constant `1` in the disc `Ω*`. -/
theorem concentration_centredDisc_one (N : ℕ) {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) 1) :
    concentration N (centredDisc ℓ) 1 = 1 - (1 - ℓ) ^ (N + 1) := by
  have h2 : ∫ z in centredDisc ℓ, density N 1 z ∂chordalMeasure =
      ∫ y in Iic ℓ, (1 - y) ^ N ∂(chordalMeasure.map fun z ↦ chordalDist z 0 ^ 2) := by
    rw [setIntegral_map measurableSet_Iic (by fun_prop)
      continuous_chordalDist_zero_sq.measurable.aemeasurable]
    simp only [density_one_eq]
    rfl
  have h3 : (Iic ℓ ∩ Ioo 0 1 : Set ℝ) =ᵐ[volume] Ioc 0 ℓ := by
    have : (Iic ℓ ∩ Ioo 0 1 : Set ℝ) =ᵐ[volume] (Iic ℓ ∩ Ioc 0 1 : Set ℝ) :=
      ae_eq_set_inter Filter.EventuallyEqSet.rfl Ioo_ae_eq_Ioc
    rwa [inter_comm (Iic ℓ) (Ioc 0 1), Ioc_inter_Iic, min_eq_right hℓ.2] at this
  have h4 : ∫ y in (0 : ℝ)..ℓ, (1 - y) ^ N = (1 - (1 - ℓ) ^ (N + 1)) / (N + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y ^ N) 1]
    simp
  rw [concentration, polyNorm_one, one_pow, div_one, h2, map_chordalDist_sq,
    Measure.restrict_restrict measurableSet_Iic, setIntegral_congr_set h3,
    ← intervalIntegral.integral_of_le hℓ.1, h4,
    mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero N)]

/-- (4): the distribution function of the constant `1` is `μ₀`. -/
theorem superlevel_one (hN : N ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    superlevel N 1 t = modelSuperlevel N t := by
  have hr : (t ^ (1 / (N : ℝ))) ^ N = t := by
    rw [one_div, Real.rpow_inv_natCast_pow ht.1 hN]
  have hr0 : 0 ≤ t ^ (1 / (N : ℝ)) := Real.rpow_nonneg ht.1 _
  have hr1 : t ^ (1 / (N : ℝ)) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by positivity)
  have h : {z | t < density N 1 z} =
      (fun z ↦ chordalDist z 0 ^ 2) ⁻¹' Iio (1 - t ^ (1 / (N : ℝ))) := by
    ext z
    have h1 : 0 ≤ 1 - chordalDist z 0 ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (chordalDist_nonneg _ _) (chordalDist_le_one _ _))
    rw [mem_ofPred_eq, mem_preimage, mem_Iio, density_one_eq, lt_sub_comm,
      ← pow_lt_pow_iff_left₀ hr0 h1 hN, hr]
  have h2 : Iio (1 - t ^ (1 / (N : ℝ))) ∩ Ioo 0 1 = Ioo 0 (1 - t ^ (1 / (N : ℝ))) := by
    rw [inter_comm, Ioo_inter_Iio, min_eq_right (by linarith)]
  rw [superlevel, h, ← map_measureReal_apply continuous_chordalDist_zero_sq.measurable
      measurableSet_Iio, map_chordalDist_sq,
    measureReal_restrict_apply measurableSet_Iio, h2,
    Real.volume_real_Ioo_of_le (by linarith), sub_zero, modelSuperlevel]

/-! ### Rotations and normal form -/

/-- A rotated family is normalized. -/
theorem IsNormalizedFamily.rotate (hR : IsNormalizedFamily N R) {a b : ℂ}
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    IsNormalizedFamily N fun j ↦ rotatePolynomial a b N (R j) := by
  refine ⟨fun j ↦ natDegree_rotatePolynomial_le a b N (R j), ?_⟩
  rw [← hR.sum_eq_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold polyNorm density
  rw [integral_rotatePolynomial h (hR.natDegree_le j)]

/-- The density of a rotated family is the composition of `u` with the rotation. -/
theorem famDensity_rotate {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hR : ∀ j, (R j).natDegree ≤ N) :
    famDensity N (fun j ↦ rotatePolynomial a b N (R j)) =ᵐ[chordalMeasure]
      famDensity N R ∘ chordalRotation a b := by
  filter_upwards [ae_ne_pole_chordalRotation h] with z hz
  exact Finset.sum_congr rfl fun j _ ↦ norm_eval_rotatePolynomial_sq_div h (hR j) hz

/-- A bound that holds almost everywhere for a continuous function holds everywhere. -/
private lemma le_of_ae_le_chordalMeasure {f : ℂ → ℝ} {c : ℝ} (hf : Continuous f)
    (h : ∀ᵐ z ∂chordalMeasure, f z ≤ c) (z : ℂ) : f z ≤ c := by
  have h1 : (fun z ↦ min (f z) c) =ᵐ[chordalMeasure] f := h.mono fun z hz ↦ min_eq_left hz
  rw [Continuous.ae_eq_iff_eq chordalMeasure (hf.min continuous_const) hf] at h1
  exact min_eq_left_iff.1 (congrFun h1 z)

/-- The supremum of `u` does not change under rotations. -/
theorem famSup_rotate {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (hR : ∀ j, (R j).natDegree ≤ N) :
    famSup N (fun j ↦ rotatePolynomial a b N (R j)) = famSup N R := by
  have hR' : ∀ j, (rotatePolynomial a b N (R j)).natDegree ≤ N := fun j ↦
    natDegree_rotatePolynomial_le a b N (R j)
  have he := famDensity_rotate h hR
  refine le_antisymm (ciSup_le ?_) (ciSup_le ?_)
  · refine le_of_ae_le_chordalMeasure (continuous_famDensity N _) (he.mono fun z hz ↦ ?_)
    rw [hz]
    exact le_ciSup (bddAbove_famDensity hR) _
  · refine le_of_ae_le_chordalMeasure (continuous_famDensity N R) ?_
    have hmp := measurePreserving_chordalRotation h
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
      (measurableSet_le (continuous_famDensity N R).measurable measurable_const)]
    refine he.mono fun z hz ↦ ?_
    rw [← Function.comp_apply (f := famDensity N R), ← hz]
    exact le_ciSup (bddAbove_famDensity hR') z

/-- After a rotation of the sphere the supremum of `u` is attained at `0`. The rotation can send the
point at infinity to `0`. -/
theorem IsNormalizedFamily.exists_normalForm (hR : IsNormalizedFamily N R) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
      famDensity N (fun j ↦ rotatePolynomial a b N (R j)) 0 = famSup N R := by
  set G : ℂ × ℂ → ℝ := fun p ↦ famDensity N (fun j ↦ rotatePolynomial p.1 p.2 N (R j)) 0
    with hG
  set S : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}
  have hGc : Continuous G := by
    simp only [hG, famDensity, density, rotatePolynomial, eval_finsetSum, eval_mul, eval_pow,
      eval_add, eval_C, eval_X, mul_zero, zero_add, norm_zero, zero_pow two_ne_zero, add_zero,
      one_pow, div_one]
    fun_prop
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset fun p hp ↦ ?_)
    have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    constructor <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2]
  obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn ⟨(1, 0), by simp [S]⟩ hGc.continuousOn
  refine ⟨p.1, p.2, hp, le_antisymm ?_ (ciSup_le fun z ↦ ?_)⟩
  · rw [← famSup_rotate hp hR.natDegree_le]
    exact le_ciSup (bddAbove_famDensity fun j ↦ natDegree_rotatePolynomial_le _ _ _ _) 0
  set s : ℝ := √(1 + ‖z‖ ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set a : ℂ := (s : ℂ)⁻¹
  set b : ℂ := z / s
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    simp only [a, b, norm_inv, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    rw [inv_pow, div_pow, hs, Real.sq_sqrt (by positivity)]
    field_simp
  have hpole : -conj b * 0 + conj a ≠ 0 := by simp [a, hs0.ne']
  have hz : chordalRotation a b 0 = z := by
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    simp only [chordalRotation, mul_zero, zero_add, a, b, map_inv₀, Complex.conj_ofReal]
    field_simp
  have h1 : G (a, b) = famDensity N R z :=
    Finset.sum_congr rfl fun j _ ↦ by
      have := norm_eval_rotatePolynomial_sq_div hab (hR.natDegree_le j) hpole
      rwa [hz] at this
  exact h1.symm.trans_le (hmax (show (a, b) ∈ S from hab))

/-- The distribution function does not change under rotations. -/
theorem famSuperlevel_congr {k' : ℕ} {R' : Fin k' → ℂ[X]} {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hR : famDensity N R' =ᵐ[chordalMeasure] famDensity N R ∘ chordalRotation a b) :
    famSuperlevel N R' = famSuperlevel N R := by
  funext t
  have hm : MeasurableSet {z | t < famDensity N R z} :=
    (isOpen_lt continuous_const (continuous_famDensity N R)).measurableSet
  have h1 : {z | t < famDensity N R' z} =ᵐ[chordalMeasure]
      chordalRotation a b ⁻¹' {z | t < famDensity N R z} := by
    refine eventuallyEqSet_iff.2 (hR.mono fun z hz ↦ ?_)
    change t < famDensity N R' z ↔ t < famDensity N R (chordalRotation a b z)
    rw [hz, Function.comp_apply]
  unfold famSuperlevel
  rw [measureReal_congr h1,
    (measurePreserving_chordalRotation h).measureReal_preimage hm.nullMeasurableSet]

end ConcStab
