/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Orthonormal bases and eigenvalues in `𝒫_N`

The spectral theorem for the operators of `𝒫_N`, for the inner product `polyInner N`. The statements
do not use an instance of inner product space: `polyInner N` is linear in the first variable, and
Mathlib's inner product in the second.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit
open scoped ComplexConjugate

namespace ConcStab

variable {N : ℕ}

/-- The elements of `𝒫_N` have degree at most `N`. -/
theorem PolySpace.natDegree_le (q : PolySpace N) : (q : ℂ[X]).natDegree ≤ N :=
  natDegree_le_iff_degree_le.2 (mem_degreeLE.1 q.property)

/-- `𝒫_N` has dimension `N + 1`. -/
theorem finrank_polySpace (N : ℕ) : Module.finrank ℂ (PolySpace N) = N + 1 := by
  have h : degreeLE ℂ (N : WithBot ℕ) = degreeLT ℂ (N + 1) := by
    ext p
    rw [mem_degreeLE, mem_degreeLT]
    by_cases h0 : p = 0
    · rw [h0, degree_zero]
      exact iff_of_true bot_le (WithBot.bot_lt_coe _)
    · rw [degree_eq_natDegree h0]
      exact_mod_cast Nat.lt_succ_iff.symm
  unfold PolySpace
  rw [h, (degreeLTEquiv ℂ (N + 1)).finrank_eq, Module.finrank_fin_fun]

/-- The inner product `⟨·, r⟩_N`, as a linear map on `𝒫_N`. -/
noncomputable def innerLeft (N : ℕ) (r : PolySpace N) : PolySpace N →ₗ[ℂ] ℂ where
  toFun q := polyInner N q r
  map_add' p q := by
    rw [Submodule.coe_add, polyInner_eq_sum ((natDegree_add_le _ _).trans
        (max_le p.natDegree_le q.natDegree_le)) r.natDegree_le,
      polyInner_eq_sum p.natDegree_le r.natDegree_le,
      polyInner_eq_sum q.natDegree_le r.natDegree_le, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [coeff_add, add_mul, add_div]
  map_smul' c q := by
    rw [Submodule.coe_smul, smul_eq_C_mul, polyInner_C_mul_left, RingHom.id_apply, smul_eq_mul]

/-- `innerLeft N r q = ⟨q, r⟩_N`. -/
@[simp]
theorem innerLeft_apply (q r : PolySpace N) : innerLeft N r q = polyInner N q r := rfl

/-- The inner product space structure of `𝒫_N`, with `⟪x, y⟫ = ⟨y, x⟩_N`. It is not an
instance. -/
@[reducible]
private noncomputable def core (N : ℕ) : InnerProductSpace.Core ℂ (PolySpace N) where
  inner x y := polyInner N y x
  conj_inner_symm x y := conj_polyInner N x y
  re_inner_nonneg x := by
    rw [polyInner_self, RCLike.re_to_complex, Complex.ofReal_re]
    positivity
  add_left x y z := by
    change polyInner N z (x + y : PolySpace N) = polyInner N z x + polyInner N z y
    rw [← conj_polyInner N (x + y : PolySpace N), ← innerLeft_apply (x + y), map_add, map_add,
      innerLeft_apply, innerLeft_apply, conj_polyInner, conj_polyInner]
  smul_left x y c := by
    rw [Submodule.coe_smul, smul_eq_C_mul, polyInner_C_mul_right]
  definite x hx := by
    rw [polyInner_self, Complex.ofReal_eq_zero, sq_eq_zero_iff,
      polyNorm_eq_zero_iff x.natDegree_le] at hx
    exact Subtype.ext hx

/-- `e` is an orthonormal basis of `𝒫_N`. -/
def IsOrthoBasis (N : ℕ) (e : Fin (N + 1) → PolySpace N) : Prop :=
  ∀ i j, polyInner N (e i) (e j) = if i = j then 1 else 0

/-- The orthonormal basis `e_n(z) = √(N choose n) zⁿ`. -/
theorem exists_isOrthoBasis_monomial (N : ℕ) : ∃ e : Fin (N + 1) → PolySpace N,
    IsOrthoBasis N e ∧ ∀ n, (e n : ℂ[X]) = C ((√(N.choose n) : ℝ) : ℂ) * X ^ (n : ℕ) := by
  have h : ∀ n : Fin (N + 1),
      C ((√(N.choose n) : ℝ) : ℂ) * X ^ (n : ℕ) ∈ degreeLE ℂ (N : WithBot ℕ) := fun n ↦
    mem_degreeLE.2 (natDegree_le_iff_degree_le.1
      ((natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ n.isLt)))
  refine ⟨fun n ↦ ⟨_, h n⟩, fun i j ↦ ?_, fun n ↦ rfl⟩
  simp only [polyInner_basis (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt), Fin.val_inj]

/-- The expansion of a polynomial in an orthonormal basis. -/
theorem IsOrthoBasis.sum_eq {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e)
    (q : PolySpace N) : ∑ j, polyInner N q (e j) • e j = q := by
  let : NormedAddCommGroup (PolySpace N) := (core N).toNormedAddCommGroup
  let : InnerProductSpace ℂ (PolySpace N) := InnerProductSpace.ofCore (core N).toCore
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    change polyInner N (e j) (e i) = _
    rw [he j i]
    simp only [eq_comm]
  have hc : Fintype.card (Fin (N + 1)) = Module.finrank ℂ (PolySpace N) := by
    rw [Fintype.card_fin, finrank_polySpace]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank hc
  have h := (OrthonormalBasis.mk hon hsp.ge).sum_repr' q
  simp only [OrthonormalBasis.coe_mk] at h
  exact h

/-- The trace in an orthonormal basis. -/
theorem IsOrthoBasis.trace_eq {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e)
    (A : PolySpace N →ₗ[ℂ] PolySpace N) :
    LinearMap.trace ℂ (PolySpace N) A = ∑ j, polyInner N (A (e j)) (e j) := by
  let : NormedAddCommGroup (PolySpace N) := (core N).toNormedAddCommGroup
  let : InnerProductSpace ℂ (PolySpace N) := InnerProductSpace.ofCore (core N).toCore
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    change polyInner N (e j) (e i) = _
    rw [he j i]
    simp only [eq_comm]
  have hc : Fintype.card (Fin (N + 1)) = Module.finrank ℂ (PolySpace N) := by
    rw [Fintype.card_fin, finrank_polySpace]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank hc
  rw [LinearMap.trace_eq_sum_inner A (OrthonormalBasis.mk hon hsp.ge)]
  simp only [OrthonormalBasis.coe_mk]
  rfl

/-- The reproducing kernel in an orthonormal basis. -/
theorem IsOrthoBasis.sum_eval_mul {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e)
    (z w : ℂ) : ∑ j, (e j : ℂ[X]).eval z * star ((e j : ℂ[X]).eval w) = (1 + z * star w) ^ N := by
  have hk : (reprKernel N w).natDegree ≤ N := by
    refine natDegree_pow_le_of_le N ?_ |>.trans_eq (mul_one N)
    rw [add_comm, ← C_1]
    exact natDegree_linear_le
  set q : PolySpace N := ⟨reprKernel N w, mem_degreeLE.2 (natDegree_le_iff_degree_le.1 hk)⟩ with hq
  have h : ∀ j, polyInner N q (e j) = star ((e j : ℂ[X]).eval w) := fun j ↦ by
    rw [← conj_polyInner, hq, polyInner_reprKernel (e j).natDegree_le]
    rfl
  have h1 := congrArg (fun p : PolySpace N ↦ (p : ℂ[X]).eval z) (he.sum_eq q)
  simp only [h, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, eval_finsetSum,
    eval_smul, smul_eq_mul] at h1
  simp only [mul_comm ((e _ : ℂ[X]).eval z)]
  rw [h1, hq]
  simp only [reprKernel, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X,
    starRingEnd_apply]
  rw [mul_comm]

/-- **The spectral theorem** in `𝒫_N`, for an operator with a real quadratic form. The roots of the
characteristic polynomial are the eigenvalues, with their multiplicities. -/
theorem exists_eigenbasis {A : PolySpace N →ₗ[ℂ] PolySpace N}
    (hA : ∀ q, (polyInner N (A q) q).im = 0) :
    ∃ (x : Fin (N + 1) → ℝ) (e : Fin (N + 1) → PolySpace N), IsOrthoBasis N e ∧
      (∀ j, A (e j) = (x j : ℂ) • e j) ∧
      A.charpoly.roots = Finset.univ.val.map fun j ↦ (x j : ℂ) := by
  let : NormedAddCommGroup (PolySpace N) := (core N).toNormedAddCommGroup
  let : InnerProductSpace ℂ (PolySpace N) := InnerProductSpace.ofCore (core N).toCore
  have hs : A.IsSymmetric := by
    refine (LinearMap.isSymmetric_iff_inner_map_self_real A).2 fun v ↦ ?_
    change conj (polyInner N v (A v)) = polyInner N v (A v)
    rw [conj_polyInner, ← conj_polyInner N (A v), eq_comm, Complex.conj_eq_iff_im]
    exact hA v
  have hn := finrank_polySpace N
  refine ⟨hs.eigenvalues hn, hs.eigenvectorBasis hn, fun i j ↦ ?_,
    hs.apply_eigenvectorBasis hn, hs.roots_charpoly_eq_eigenvalues hn⟩
  have h := orthonormal_iff_ite.1 (hs.eigenvectorBasis hn).orthonormal j i
  change polyInner N _ _ = _ at h
  rw [h]
  simp only [eq_comm]

/-- The Schatten norm in terms of the eigenvalues. -/
theorem schattenNorm_eq {A : PolySpace N →ₗ[ℂ] PolySpace N} {x : Fin (N + 1) → ℝ}
    (hx : A.charpoly.roots = Finset.univ.val.map fun j ↦ (x j : ℂ)) (p : ℝ) :
    schattenNorm p A = (∑ j, |x j| ^ p) ^ (1 / p) := by
  rw [schattenNorm, hx, Multiset.map_map]
  simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- The trace norm is at least the sum of the diagonal in any orthonormal basis. -/
theorem sum_norm_polyInner_le {A : PolySpace N →ₗ[ℂ] PolySpace N}
    (hA : ∀ q, (polyInner N (A q) q).im = 0) {e : Fin (N + 1) → PolySpace N}
    (he : IsOrthoBasis N e) : ∑ j, ‖polyInner N (A (e j)) (e j)‖ ≤ schattenNorm 1 A := by
  obtain ⟨x, f, hf, hAf, hr⟩ := exists_eigenbasis hA
  set c : Fin (N + 1) → Fin (N + 1) → ℂ := fun i j ↦ polyInner N (f i) (e j)
  have hsum : ∀ (a : Fin (N + 1) → ℂ) (g : Fin (N + 1) → PolySpace N) (r : PolySpace N),
      polyInner N (∑ i, a i • g i : PolySpace N) r = ∑ i, a i * polyInner N (g i) r :=
    fun a g r ↦ by
      rw [← innerLeft_apply, map_sum]
      simp only [map_smul, innerLeft_apply, smul_eq_mul]
  have hconj : ∀ i j, polyInner N (e j) (f i) = conj (c i j) := fun i j ↦
    (conj_polyInner N _ _).symm
  have hdiag : ∀ j, polyInner N (A (e j)) (e j) =
      ∑ i, ((x i * ‖c i j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
    have h1 : A (e j) = ∑ i, (conj (c i j) * x i) • f i := by
      conv_lhs => rw [← hf.sum_eq (e j)]
      simp only [map_sum, map_smul, hAf, smul_smul, hconj]
    rw [h1, hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_right_comm, Complex.conj_mul']
    push_cast
    ring
  have hone : ∀ i, ∑ j, ‖c i j‖ ^ 2 = 1 := fun i ↦ by
    have h1 : polyInner N (f i) (f i) = ∑ j, c i j * polyInner N (e j) (f i) := by
      conv_lhs => arg 2; rw [← he.sum_eq (f i)]
      exact hsum _ _ _
    simp only [hf i i, ite_true, hconj, Complex.mul_conj'] at h1
    exact_mod_cast h1.symm
  calc ∑ j, ‖polyInner N (A (e j)) (e j)‖ ≤ ∑ j, ∑ i, |x i| * ‖c i j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hdiag]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    _ = ∑ i, |x i| := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hone, mul_one]
    _ = schattenNorm 1 A := by
        rw [schattenNorm_eq hr, div_one, Real.rpow_one]
        simp only [Real.rpow_one]

end ConcStab
