/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Main
public import ConcStab.PolySpaceInner

/-!
# Operators (Section 6)

Theorems 6.1 and 6.2. The exponent of `1 - m(Ω)` in Theorem 6.1 is `-(N + 1)` (the paper prints
`N + 1`), and the extremal operator is `Π_1 = kernelProj N 0`, not the identity.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ}

/-! ### The reproducing kernels and pure states -/

/-- The inner product with a normalized reproducing kernel. -/
private lemma polyInner_normKernelMem (q : PolySpace N) (a : ℂ) :
    polyInner N q (normKernelMem N a) =
      (((√(1 + ‖a‖ ^ 2) ^ N : ℝ) : ℂ))⁻¹ * (q : ℂ[X]).eval a := by
  change polyInner N q (normKernel N a) = _
  rw [normKernel, polyInner_C_mul_right, polyInner_reprKernel q.natDegree_le, map_inv₀,
    Complex.conj_ofReal]

/-- `|⟨q, κ_a⟩|² = |q(a)|² / (1 + |a|²)^N`. -/
private lemma norm_polyInner_normKernelMem_sq (q : PolySpace N) (a : ℂ) :
    ‖polyInner N q (normKernelMem N a)‖ ^ 2 = density N q a := by
  rw [polyInner_normKernelMem, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, ← pow_mul, mul_comm N, pow_mul,
    Real.sq_sqrt (by positivity), density, inv_mul_eq_div]

/-- The normalized reproducing kernels have norm `1`. -/
private lemma polyInner_normKernelMem_self (a : ℂ) :
    polyInner N (normKernelMem N a) (normKernelMem N a) = 1 := by
  change polyInner N (normKernel N a) (normKernel N a) = 1
  rw [polyInner_self, polyNorm_normKernel, one_pow, Complex.ofReal_one]

/-- The quadratic form of the difference of two rank one projections is real. -/
private lemma im_polyInner_sub_projections {A : PolySpace N →ₗ[ℂ] PolySpace N} {p r : PolySpace N}
    (hA : ∀ q, A q = polyInner N q p • p - polyInner N q r • r) (q : PolySpace N) :
    (polyInner N (A q) q).im = 0 := by
  rw [hA, polyInner_sub_left, polyInner_smul_left, polyInner_smul_left, polyInner_mul_swap,
    polyInner_mul_swap, ← Complex.ofReal_sub, Complex.ofReal_im]

/-- (43), (44): the spectral decomposition of `ρ`. The weights are included in the polynomials. -/
theorem IsDensityOperator.exists_family {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ) : ∃ R : Fin (N + 1) → PolySpace N,
      IsNormalizedFamily N (fun j ↦ (R j : ℂ[X])) ∧
      (∀ i j, i ≠ j → polyInner N (R i) (R j) = 0) ∧
      (∀ q, ρ q = ∑ j, polyInner N q (R j) • R j) ∧
      ∀ z, opDensity N ρ z = famDensity N (fun j ↦ (R j : ℂ[X])) z := by
  obtain ⟨x, e, he, hρe, -⟩ := exists_eigenbasis hρ.im_eq_zero
  have hq : ∀ j, polyInner N (ρ (e j)) (e j) = x j := fun j ↦ by
    rw [hρe, polyInner_smul_left, he, ite_eq_left rfl, mul_one]
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ by
    have := hρ.re_nonneg (e j)
    rwa [hq, Complex.ofReal_re] at this
  have hx1 : ∑ j, x j = 1 := by
    have := hρ.trace_eq_one
    rw [he.trace_eq] at this
    simp only [hq] at this
    exact_mod_cast this
  have hsq : ∀ j, ((√(x j) : ℝ) : ℂ) * (√(x j) : ℝ) = x j := fun j ↦ by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hx0 j)]
  set R : Fin (N + 1) → PolySpace N := fun j ↦ ((√(x j) : ℝ) : ℂ) • e j with hR
  have happ : ∀ q, ρ q = ∑ j, polyInner N q (R j) • R j := fun q ↦ by
    conv_lhs => rw [← he.sum_eq q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hR, map_smul, hρe, polyInner_smul_right, Complex.conj_ofReal, smul_smul]
    rw [← hsq]
    ring_nf
  refine ⟨R, ⟨fun j ↦ (R j).natDegree_le, ?_⟩, fun i j hij ↦ ?_, happ, fun z ↦ ?_⟩
  · rw [← hx1]
    refine Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_injective ?_
    rw [← polyInner_self, hR]
    simp only [polyInner_smul_left, polyInner_smul_right, he j j, ite_true, mul_one,
      Complex.conj_ofReal, hsq]
  · simp only [hR, polyInner_smul_left, polyInner_smul_right, he i j, ite_eq_right hij, mul_zero]
  · have h : polyInner N (normKernelMem N z) (ρ (normKernelMem N z)) =
        ((famDensity N (fun j ↦ (R j : ℂ[X])) z : ℝ) : ℂ) := by
      rw [happ, polyInner_sum_right, famDensity, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conj_polyInner, mul_comm, polyInner_mul_swap, ← conj_polyInner, Complex.norm_conj,
        norm_polyInner_normKernelMem_sq]
    rw [opDensity, h, Complex.ofReal_re]

/-- The density operator `∑ w_j ⟨·, P_j⟩ P_j` of a mixed state; the `P_j` need not be orthogonal. -/
theorem isDensityOperator_of_sum {k : ℕ} {w : Fin k → ℝ} {R : Fin k → PolySpace N}
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hR : ∀ j, polyNorm N (R j) = 1)
    {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : ∀ q, ρ q = ∑ j, ((w j : ℂ) * polyInner N q (R j)) • R j) : IsDensityOperator N ρ := by
  have hquad : ∀ q, polyInner N (ρ q) q =
      ((∑ j, w j * ‖polyInner N q (R j)‖ ^ 2 : ℝ) : ℂ) := fun q ↦ by
    rw [hρ, polyInner_sum_left, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, polyInner_mul_swap, ← Complex.ofReal_mul]
  refine ⟨fun q ↦ ?_, fun q ↦ by rw [hquad, Complex.ofReal_im], ?_⟩
  · rw [hquad, Complex.ofReal_re]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)
  obtain ⟨e, he, -⟩ := exists_isOrthoBasis_monomial N
  rw [he.trace_eq]
  simp only [hρ, polyInner_sum_left, mul_assoc]
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ n, (w j : ℂ) * (polyInner N (e n) (R j) * polyInner N (R j) (e n)) =
      w j := fun j ↦ by
    rw [← Finset.mul_sum]
    simp only [mul_comm (polyInner N (e _) (R j))]
    rw [he.sum_polyInner_mul, polyInner_self, hR, one_pow, Complex.ofReal_one, mul_one]
  simp only [h]
  exact_mod_cast hw1

/-- For a pure state `ρ = ⟨·, P⟩ P` the function `u` is the one of `P`. -/
theorem opDensity_pure {P : PolySpace N} {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : ∀ q, ρ q = polyInner N q P • P) (z : ℂ) : opDensity N ρ z = density N P z := by
  rw [opDensity, hρ, polyInner_smul_right, conj_polyInner, ← conj_polyInner N P,
    Complex.mul_conj', ← norm_polyInner_normKernelMem_sq]
  norm_cast

/-- `Π_{κ_{N,a}}` is the orthogonal projection on the normalized reproducing kernel. -/
theorem kernelProj_apply (a : ℂ) (q : PolySpace N) :
    kernelProj N a q = polyInner N q (normKernelMem N a) • normKernelMem N a := by
  rw [polyInner_normKernelMem]
  rfl

section TwoProjections

variable {A : PolySpace N →ₗ[ℂ] PolySpace N} {P Q : PolySpace N} {d : ℝ}
  (hA : ∀ q, A q = polyInner N q P • P - polyInner N q Q • Q)
  (hPP : polyInner N P P = 1) (hQQ : polyInner N Q Q = 1)
  (hd : (d : ℂ) = 1 - polyInner N P Q * conj (polyInner N P Q))

include hA hPP hQQ hd

/-- `A³ = d A`, for the difference `A` of the projections on two unit vectors `P`, `Q`, with
`d = 1 - |⟨P, Q⟩|²`. -/
private lemma cube_sub_projections (q : PolySpace N) : A (A (A q)) = (d : ℂ) • A q := by
  have hQP : polyInner N Q P = conj (polyInner N P Q) := (conj_polyInner N P Q).symm
  have hAP : A P = P - polyInner N P Q • Q := by rw [hA, hPP, one_smul]
  have hAQ : A Q = conj (polyInner N P Q) • P - Q := by rw [hA, hQQ, one_smul, hQP]
  have hAAP : A (A P) = (d : ℂ) • P := by
    rw [hAP, map_sub, map_smul, hAP, hAQ, hd]
    module
  have hAAQ : A (A Q) = (d : ℂ) • Q := by
    rw [hAQ, map_sub, map_smul, hAP, hAQ, hd]
    module
  rw [hA q]
  simp only [map_sub, map_smul, hAAP, hAAQ, smul_sub, smul_comm (d : ℂ)]

/-- The trace of `A²` is `2 d`. -/
private lemma sum_sq_eigenvalue_sub_projections {x : Fin (N + 1) → ℝ}
    {f : Fin (N + 1) → PolySpace N} (hf : IsOrthoBasis N f) (hAf : ∀ j, A (f j) = (x j : ℂ) • f j) :
    ∑ j, x j ^ 2 = 2 * d := by
  set α : ℂ := polyInner N P Q with hα
  have hQP : polyInner N Q P = conj α := (conj_polyInner N P Q).symm
  have hAP : A P = P - α • Q := by rw [hA, hPP, one_smul]
  have hAQ : A Q = conj α • P - Q := by rw [hA, hQQ, one_smul, hQP]
  have h : ∀ j, ((x j ^ 2 : ℝ) : ℂ) =
      polyInner N P (f j) * polyInner N (f j) P -
        α * (polyInner N Q (f j) * polyInner N (f j) P) -
        conj α * (polyInner N P (f j) * polyInner N (f j) Q) +
        polyInner N Q (f j) * polyInner N (f j) Q := fun j ↦ by
    have h2 : polyInner N (A (A (f j))) (f j) = ((x j ^ 2 : ℝ) : ℂ) := by
      rw [hAf, map_smul, hAf, smul_smul, polyInner_smul_left, hf, ite_eq_left rfl, mul_one,
        sq, Complex.ofReal_mul]
    rw [← h2, hA (f j), map_sub, map_smul, map_smul, hAP, hAQ]
    simp only [polyInner_sub_left, polyInner_smul_left]
    ring
  have h3 : ∑ j, ((x j ^ 2 : ℝ) : ℂ) = 2 * (d : ℂ) := by
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hf.sum_polyInner_mul, hPP, hQQ, hQP, ← hα]
    rw [hd]
    ring
  exact_mod_cast h3

end TwoProjections

/-- The trace norm of the difference of a pure state and a coherent state. -/
theorem schattenNorm_pure_sub {P : PolySpace N} (h1 : polyNorm N P = 1)
    {ρ : PolySpace N →ₗ[ℂ] PolySpace N} (hρ : ∀ q, ρ q = polyInner N q P • P) (a : ℂ) :
    schattenNorm 1 (ρ - kernelProj N a) = 2 * √(1 - density N P a) := by
  set Q : PolySpace N := normKernelMem N a with hQ
  set A := ρ - kernelProj N a with hAdef
  have hA : ∀ q, A q = polyInner N q P • P - polyInner N q Q • Q := fun q ↦ by
    rw [hAdef, LinearMap.sub_apply, hρ, kernelProj_apply]
  have hPP : polyInner N P P = 1 := by rw [polyInner_self, h1, one_pow, Complex.ofReal_one]
  have hQQ : polyInner N Q Q = 1 := polyInner_normKernelMem_self a
  set d : ℝ := 1 - density N P a with hd
  have hd0 : 0 ≤ d := by
    have := density_le P.natDegree_le a
    rw [h1, one_pow] at this
    linarith
  have hdα : (d : ℂ) = 1 - polyInner N P Q * conj (polyInner N P Q) := by
    rw [Complex.mul_conj', hQ, hd, ← norm_polyInner_normKernelMem_sq]
    push_cast
    rfl
  obtain ⟨x, f, hf, hAf, hr⟩ := exists_eigenbasis (im_polyInner_sub_projections hA)
  have hx3 : ∀ j, x j ^ 3 = d * x j := fun j ↦ by
    have h := congrArg (fun q : PolySpace N ↦ polyInner N q (f j))
      (cube_sub_projections hA hPP hQQ hdα (f j))
    simp only [hAf, map_smul, smul_smul, polyInner_smul_left, hf j j, ite_true, mul_one] at h
    have h' : x j * x j * x j = d * x j := by exact_mod_cast h
    rw [← h']
    ring
  have hx2 := sum_sq_eigenvalue_sub_projections hA hPP hQQ hdα hf hAf
  have habs : ∀ j, √d * |x j| = x j ^ 2 := fun j ↦ by
    by_cases h0 : x j = 0
    · simp [h0]
    have h2 : x j ^ 2 = d := mul_right_cancel₀ h0 (by rw [← pow_succ]; exact hx3 j)
    rw [← h2, Real.sqrt_sq_eq_abs, ← sq, sq_abs]
  have hsum : ∑ j, |x j| = 2 * √d := by
    rcases hd0.eq_or_lt with h0 | h0
    · have hx0 : ∀ j, x j = 0 := fun j ↦ by
        have := habs j
        rw [← h0, Real.sqrt_zero, zero_mul] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 this.symm
      simp [hx0, ← h0]
    · refine mul_left_cancel₀ (Real.sqrt_pos.2 h0).ne' ?_
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ habs j, hx2, mul_left_comm,
        Real.mul_self_sqrt hd0]
  rw [schattenNorm_eq hr, div_one, Real.rpow_one]
  simp only [Real.rpow_one, hsum]

/-- A density operator as a mixture of pure states of norm `1`, and its function `u`. -/
private lemma IsDensityOperator.exists_pure_decomposition {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ) :
    ∃ (w : Fin (N + 1) → ℝ) (P : Fin (N + 1) → PolySpace N), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      (∀ j, polyNorm N (P j) = 1) ∧ (∀ q, ρ q = ∑ j, (w j : ℂ) • polyInner N q (P j) • P j) ∧
      ∀ a, ∑ j, w j * density N (P j) a = opDensity N ρ a := by
  obtain ⟨R, hR, -, happ, hu⟩ := hρ.exists_family
  set w : Fin (N + 1) → ℝ := fun j ↦ polyNorm N (R j) ^ 2 with hw
  set P : Fin (N + 1) → PolySpace N := fun j ↦
    if (R j : ℂ[X]) = 0 then normKernelMem N 0 else ((polyNorm N (R j) : ℂ))⁻¹ • R j with hP
  have hne : ∀ j, (R j : ℂ[X]) ≠ 0 → (polyNorm N (R j) : ℂ) ≠ 0 := fun j h ↦
    Complex.ofReal_ne_zero.2 (mt (polyNorm_eq_zero_iff (R j).natDegree_le).1 h)
  have hR0 : ∀ j, (R j : ℂ[X]) = 0 → w j = 0 ∧ R j = 0 := fun j h ↦
    ⟨by simp [hw, h, polyNorm, density], Subtype.ext h⟩
  have hPR : ∀ j, (R j : ℂ[X]) ≠ 0 → R j = (polyNorm N (R j) : ℂ) • P j := fun j h ↦ by
    simp only [hP, ite_eq_right h, smul_smul, mul_inv_cancel₀ (hne j h), one_smul]
  have hP1 : ∀ j, polyNorm N (P j) = 1 := fun j ↦ by
    by_cases h : (R j : ℂ[X]) = 0
    · simp only [hP, ite_eq_left h]
      exact polyNorm_normKernel N 0
    have e : P j = ((polyNorm N (R j) : ℂ))⁻¹ • R j := ite_eq_right h
    refine polyNorm_eq_one_of_polyInner_self ?_
    rw [e, polyInner_smul_left, polyInner_smul_right, polyInner_self N (R j), map_inv₀,
      Complex.conj_ofReal, Complex.ofReal_pow]
    have := hne j h
    field_simp
  have hwP : ∀ (j) (q : PolySpace N),
      polyInner N q (R j) • R j = (w j : ℂ) • polyInner N q (P j) • P j := fun j q ↦ by
    by_cases h : (R j : ℂ[X]) = 0
    · rw [(hR0 j h).1, (hR0 j h).2, smul_zero, Complex.ofReal_zero, zero_smul]
    conv_lhs => rw [hPR j h]
    rw [polyInner_smul_right, Complex.conj_ofReal, smul_smul, smul_smul]
    congr 1
    simp only [hw]
    push_cast
    ring
  have hwu : ∀ a j, w j * density N (P j) a = density N (R j) a := fun a j ↦ by
    by_cases h : (R j : ℂ[X]) = 0
    · rw [(hR0 j h).1, zero_mul, h]
      simp [density]
    conv_rhs => rw [hPR j h]
    rw [← norm_polyInner_normKernelMem_sq, ← norm_polyInner_normKernelMem_sq,
      polyInner_smul_left, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨w, P, fun j ↦ sq_nonneg _, hR.sum_eq_one, hP1, fun q ↦ ?_, fun a ↦ ?_⟩
  · simp only [happ, hwP]
  · simp only [hwu, hu]
    rfl

/-- `‖ρ - Π_{κ_{N,a}}‖₁ ≤ 2 √(1 - u(a))`. -/
theorem IsDensityOperator.schattenNorm_sub_le {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ) (a : ℂ) :
    schattenNorm 1 (ρ - kernelProj N a) ≤ 2 * √(1 - opDensity N ρ a) := by
  obtain ⟨w, P, hw0, hw1, hP1, happ, hu⟩ := hρ.exists_pure_decomposition
  set B : Fin (N + 1) → PolySpace N →ₗ[ℂ] PolySpace N := fun j ↦
    (innerLeft N (P j)).smulRight (P j) - kernelProj N a with hB
  have hBq : ∀ j q, B j q = polyInner N q (P j) • P j -
      polyInner N q (normKernelMem N a) • normKernelMem N a := fun j q ↦ by
    rw [hB, LinearMap.sub_apply, kernelProj_apply]
    rfl
  have hAB : ∀ q, (ρ - kernelProj N a) q = ∑ j, (w j : ℂ) • B j q := fun q ↦ by
    simp only [hBq, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul, ← happ,
      LinearMap.sub_apply, kernelProj_apply]
  have him : ∀ q, (polyInner N ((ρ - kernelProj N a) q) q).im = 0 := fun q ↦ by
    rw [LinearMap.sub_apply, polyInner_sub_left, Complex.sub_im, hρ.im_eq_zero,
      kernelProj_apply, polyInner_smul_left, polyInner_mul_swap, Complex.ofReal_im, sub_zero]
  obtain ⟨x, f, hf, hAf, hr⟩ := exists_eigenbasis him
  have hx : ∀ i, |x i| = ‖polyInner N ((ρ - kernelProj N a) (f i)) (f i)‖ := fun i ↦ by
    rw [hAf, polyInner_smul_left, hf, ite_eq_left rfl, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hu1 : ∀ j, 0 ≤ 1 - density N (P j) a := fun j ↦ by
    have := density_le (P j).natDegree_le a
    rw [hP1, one_pow] at this
    linarith
  have hsum : ∑ j, w j * (1 - density N (P j) a) = 1 - opDensity N ρ a := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1, hu]
  calc schattenNorm 1 (ρ - kernelProj N a) = ∑ i, |x i| := by
        rw [schattenNorm_eq hr, div_one, Real.rpow_one]
        simp only [Real.rpow_one]
    _ ≤ ∑ i, ∑ j, w j * ‖polyInner N (B j (f i)) (f i)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hx, hAB, polyInner_sum_left]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 j)]
    _ = ∑ j, w j * ∑ i, ‖polyInner N (B j (f i)) (f i)‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ j, w j * (2 * √(1 - density N (P j) a)) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 j)
        refine (sum_norm_polyInner_le (im_polyInner_sub_projections (hBq j)) hf).trans_eq ?_
        exact schattenNorm_pure_sub (hP1 j)
          (ρ := (innerLeft N (P j)).smulRight (P j)) (fun q ↦ rfl) a
    _ = 2 * ∑ j, √(w j) * √(w j * (1 - density N (P j) a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.sqrt_mul (hw0 j), ← mul_assoc (√(w j)), Real.mul_self_sqrt (hw0 j)]
        ring
    _ ≤ 2 * (√(∑ j, w j) * √(∑ j, w j * (1 - density N (P j) a))) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ hw0
          fun j ↦ mul_nonneg (hw0 j) (hu1 j)) zero_le_two
    _ = 2 * √(1 - opDensity N ρ a) := by rw [hw1, hsum, Real.sqrt_one, one_mul]

/-- `κ_{N,0} = 1`. -/
private lemma normKernel_zero (N : ℕ) : normKernel N 0 = 1 := by
  simp [normKernel, reprKernel]

/-- The function `u` of `Π_1` is the one of the constant `1`. -/
private lemma opDensity_kernelProj_zero (N : ℕ) :
    opDensity N (kernelProj N 0) = density N 1 := by
  funext z
  rw [opDensity_pure (kernelProj_apply 0)]
  change density N (normKernel N 0) z = _
  rw [normKernel_zero]

/-- The deficit of `ρ` is the deficit of the family of its spectral decomposition. -/
private lemma opDeficit_eq_famDeficit {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    {R : Fin (N + 1) → ℂ[X]} (hR : IsNormalizedFamily N R)
    (hu : ∀ z, opDensity N ρ z = famDensity N R z) (Ω : Set ℂ) :
    opDeficit N ρ Ω = famDeficit N R Ω := by
  have h1 : IsNormalizedFamily N ![(1 : ℂ[X])] :=
    isNormalizedFamily_single (natDegree_one.trans_le (Nat.zero_le _)) (polyNorm_one_eq_one N)
  have hint : ∫ z, density N 1 z ∂chordalMeasure = 1 / (N + 1) := by
    rw [← famDensity_single]
    exact h1.integral_density
  have hdisc : opConcentration N (centredDisc (chordalMeasure.real Ω)) (kernelProj N 0) =
      1 - (1 - chordalMeasure.real Ω) ^ (N + 1) := by
    rw [← concentration_centredDisc_one N ⟨measureReal_nonneg, measureReal_le_one⟩,
      opConcentration, concentration, opDensity_kernelProj_zero, polyNorm_one_eq_one, one_pow,
      div_one, hint, div_div_eq_mul_div, div_one, mul_comm]
  rw [opDeficit, famDeficit, hdisc, opConcentration, funext hu, hR.integral_density,
    div_div_eq_mul_div, div_one, mul_comm (∫ z in Ω, _ ∂_)]

/-- `0 ≤ D_N[ρ]` and `D_N[ρ]² ≤ 4 (1 - T)`. -/
private lemma opKernelDist_nonneg_and_sq_le {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ)
    {R : Fin (N + 1) → ℂ[X]} (hR : IsNormalizedFamily N R)
    (hu : ∀ z, opDensity N ρ z = famDensity N R z) :
    0 ≤ opKernelDist N ρ ∧ opKernelDist N ρ ^ 2 ≤ 4 * (1 - famSup N R) := by
  have h0 : ∀ a, 0 ≤ schattenNorm 1 (ρ - kernelProj N a) := fun a ↦ schattenNorm_nonneg _ _
  have hD : 0 ≤ opKernelDist N ρ := le_ciInf h0
  refine ⟨hD, ?_⟩
  have h : famSup N R ≤ 1 - opKernelDist N ρ ^ 2 / 4 := by
    refine ciSup_le fun a ↦ ?_
    have h1 : opKernelDist N ρ ≤ 2 * √(1 - famDensity N R a) := by
      refine (ciInf_le ⟨0, forall_mem_range.2 h0⟩ a).trans ?_
      rw [← hu]
      exact hρ.schattenNorm_sub_le a
    have h2 := pow_le_pow_left₀ hD h1 2
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 (hR.density_le_one a))] at h2
    linarith
  linarith

/-- The concentration of an operator is at most the one of `Π_1` in the disc. -/
theorem IsDensityOperator.opDeficit_nonneg {ρ : PolySpace N →ₗ[ℂ] PolySpace N}
    (hρ : IsDensityOperator N ρ) {Ω : Set ℂ} (h0 : 0 < chordalMeasure Ω) : 0 ≤ opDeficit N ρ Ω := by
  obtain ⟨R, hR, -, -, hu⟩ := hρ.exists_family
  rw [opDeficit_eq_famDeficit hR hu]
  exact hR.famDeficit_nonneg h0

/-- **Theorem 6.1.** -/
theorem theorem6_1 : ∃ c > 0, ∀ (N : ℕ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) (Ω : Set ℂ), N ≠ 0 →
    IsDensityOperator N ρ → MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
      opKernelDist N ρ ≤
        √(c * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ * opDeficit N ρ Ω) ∧
      asymmetry Ω ≤ c * (1 - chordalMeasure.real Ω) ^ (-(3 * (N + 1) / 2 : ℝ)) /
        chordalMeasure.real Ω * √(opDeficit N ρ Ω) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_one_sub_famSup_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_asymmetry_le
  refine ⟨max (4 * C₁) (2 * C₂), lt_max_of_lt_left (by positivity),
    fun N ρ Ω hN hρ hΩ h0 h1 ↦ ?_⟩
  obtain ⟨R, hR, -, -, hu⟩ := hρ.exists_family
  have hδ : 0 ≤ famDeficit N (fun j ↦ (R j : ℂ[X])) Ω := hR.famDeficit_nonneg h0
  rw [opDeficit_eq_famDeficit hR hu]
  have hσ := chordalMeasure_real_mem_Ioo h0 h1
  have hK : 0 ≤ ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ :=
    inv_nonneg.2 (pow_nonneg (by linarith [hσ.2]) _)
  have hT := h₁ N _ _ Ω hN hR h0 h1
  have hA := h₂ N _ _ Ω hN hR hΩ h0 h1
  constructor
  · obtain ⟨-, hD2⟩ := opKernelDist_nonneg_and_sq_le hρ hR hu
    refine Real.le_sqrt_of_sq_le (hD2.trans ?_)
    refine (mul_le_mul_of_nonneg_left hT zero_le_four).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact le_max_left _ _
  · refine hA.trans ?_
    have h3 := inv_pow_mul_one_add_le N hσ
    have h4 : 0 ≤ (1 - chordalMeasure.real Ω) ^ (-(3 * (N + 1) / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith [hσ.2]) _
    have h5 := hσ.1
    rw [mul_assoc C₂]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC₂.le)
      (Real.sqrt_nonneg _)).trans ?_
    calc _ = 2 * C₂ * (1 - chordalMeasure.real Ω) ^ (-(3 * (N + 1) / 2 : ℝ)) /
          chordalMeasure.real Ω * √(famDeficit N (fun j ↦ (R j : ℂ[X])) Ω) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

/-- **Theorem 6.2.** -/
theorem theorem6_2 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ) : ∃ c > 0, ∀ (N : ℕ)
    (ρ : PolySpace N →ₗ[ℂ] PolySpace N), N ≠ 0 → IsDensityOperator N ρ →
      opKernelDist N ρ ^ 2 ≤
        c * (opWehrlEntropy N Φ ρ - opWehrlEntropy N Φ (kernelProj N 0)) := by
  obtain ⟨C, hC, h⟩ := hΦ.exists_one_sub_famSup_le
  refine ⟨4 * C, by positivity, fun N ρ hN hρ ↦ ?_⟩
  obtain ⟨R, hR, -, -, hu⟩ := hρ.exists_family
  have h1 : opWehrlEntropy N Φ (kernelProj N 0) = wehrlEntropy N Φ 1 := by
    simp only [opWehrlEntropy, wehrlEntropy, opDensity_kernelProj_zero,
      polyNorm_one_eq_one, one_pow,
      div_one]
  have h2 : opWehrlEntropy N Φ ρ =
      -((N + 1) * ∫ z, Φ (famDensity N (fun j ↦ (R j : ℂ[X])) z) ∂chordalMeasure) := by
    simp only [opWehrlEntropy, hu]
  rw [h1, h2, mul_assoc]
  exact (opKernelDist_nonneg_and_sq_le hρ hR hu).2.trans
    (mul_le_mul_of_nonneg_left (h N _ _ hN hR) zero_le_four)

end ConcStab
