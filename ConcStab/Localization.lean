/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Operators
public import ConcStab.Riesz.Main
import AnalysisToolkit.Sphere.Stereographic

/-!
# The localization operator and its Schatten norms (Section 7)
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ} {Ω : Set ℂ} {A : PolySpace N →ₗ[ℂ] PolySpace N}

/-! ### The operator -/

/-- The integrand of the inner product of two elements of `𝒫_N` is integrable. -/
private lemma integrable_eval_mul (p q : PolySpace N) :
    Integrable (fun z : ℂ ↦ (p : ℂ[X]).eval z * conj ((q : ℂ[X]).eval z) /
      ((1 + ‖z‖ ^ 2) ^ N : ℝ)) chordalMeasure := by
  have hc : Continuous fun z : ℂ ↦ (p : ℂ[X]).eval z * conj ((q : ℂ[X]).eval z) /
      ((1 + ‖z‖ ^ 2) ^ N : ℝ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun z ↦
      Complex.ofReal_ne_zero.2 (by positivity)
  refine Integrable.mono' ((integrable_density p.natDegree_le).add
    (integrable_density q.natDegree_le)) hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Pi.add_apply, density, density, ← add_div]
  gcongr
  nlinarith [two_mul_le_add_sq ‖(p : ℂ[X]).eval z‖ ‖(q : ℂ[X]).eval z‖,
    norm_nonneg ((p : ℂ[X]).eval z), norm_nonneg ((q : ℂ[X]).eval z)]

/-- The inner product of `𝒫_N` restricted to `Ω`, without the factor `N + 1`. -/
private noncomputable def locInner (N : ℕ) (Ω : Set ℂ) (p q : PolySpace N) : ℂ :=
  ∫ z in Ω, (p : ℂ[X]).eval z * conj ((q : ℂ[X]).eval z) /
    ((1 + ‖z‖ ^ 2) ^ N : ℝ) ∂chordalMeasure

/-- `locInner` is linear in the first variable, for finite sums. -/
private lemma locInner_sum_left {ι : Type*} (t : Finset ι) (c : ι → ℂ) (p : ι → PolySpace N)
    (q : PolySpace N) :
    locInner N Ω (∑ i ∈ t, c i • p i) q = ∑ i ∈ t, c i * locInner N Ω (p i) q := by
  have h : ∀ z : ℂ, ((∑ i ∈ t, c i • p i : PolySpace N) : ℂ[X]).eval z *
      conj ((q : ℂ[X]).eval z) / ((1 + ‖z‖ ^ 2) ^ N : ℝ) =
      ∑ i ∈ t, c i * ((p i : ℂ[X]).eval z * conj ((q : ℂ[X]).eval z) /
        ((1 + ‖z‖ ^ 2) ^ N : ℝ)) := fun z ↦ by
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, eval_finsetSum, eval_smul,
      smul_eq_mul, Finset.sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]
  unfold locInner
  simp only [h]
  rw [integral_finsetSum _ fun i _ ↦ ((integrable_eval_mul (p i) q).restrict).const_mul _]
  simp only [integral_const_mul]

/-- `locInner p p` is the integral of the density. -/
private lemma locInner_self (p : PolySpace N) :
    locInner N Ω p p = ((∫ z in Ω, density N p z ∂chordalMeasure : ℝ) : ℂ) := by
  rw [locInner, ← integral_complex_ofReal]
  congr 1
  funext z
  rw [Complex.mul_conj', density]
  push_cast
  rfl

/-- The operator `p ↦ ∑_n (N + 1) ⟨p, e_n⟩_Ω e_n` has the values of `localizationFun`. -/
private lemma eval_sum_locInner {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e)
    (p : PolySpace N) (z : ℂ) :
    ((∑ n, ((N + 1) * locInner N Ω p (e n)) • e n : PolySpace N) : ℂ[X]).eval z =
      localizationFun N Ω p z := by
  have h : ∀ w : ℂ, (1 + z * conj w) ^ N / ((1 + ‖w‖ ^ 2) ^ N : ℝ) * (p : ℂ[X]).eval w =
      ∑ n, (e n : ℂ[X]).eval z * ((p : ℂ[X]).eval w * conj ((e n : ℂ[X]).eval w) /
        ((1 + ‖w‖ ^ 2) ^ N : ℝ)) := fun w ↦ by
    have hs := he.sum_eval_mul z w
    simp only [← starRingEnd_apply] at hs
    rw [← hs, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  unfold localizationFun
  simp only [h]
  rw [integral_finsetSum _ fun n _ ↦ ((integrable_eval_mul p (e n)).restrict).const_mul _,
    Finset.mul_sum]
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, eval_finsetSum, eval_smul,
    smul_eq_mul, integral_const_mul, locInner]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- A localization operator in an orthonormal basis. -/
private lemma IsLocalizationOp.apply_eq (hA : IsLocalizationOp N Ω A)
    {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e) (p : PolySpace N) :
    A p = ∑ n, ((N + 1) * locInner N Ω p (e n)) • e n :=
  Subtype.ext <| Polynomial.funext fun z ↦ (hA p z).trans (eval_sum_locInner he p z).symm

/-- The localization operator exists and is unique. -/
theorem exists_isLocalizationOp (N : ℕ) (Ω : Set ℂ) : ∃! A, IsLocalizationOp N Ω A := by
  obtain ⟨e, he, -⟩ := exists_isOrthoBasis_monomial N
  have hadd : ∀ p q r : PolySpace N,
      locInner N Ω (p + q) r = locInner N Ω p r + locInner N Ω q r := fun p q r ↦ by
    have := locInner_sum_left (Ω := Ω) Finset.univ (fun _ : Fin 2 ↦ 1) ![p, q] r
    simpa [Fin.sum_univ_two] using this
  have hsmul : ∀ (c : ℂ) (p r : PolySpace N),
      locInner N Ω (c • p) r = c * locInner N Ω p r := fun c p r ↦ by
    have := locInner_sum_left (Ω := Ω) Finset.univ (fun _ : Fin 1 ↦ c) ![p] r
    simpa using this
  set A : PolySpace N →ₗ[ℂ] PolySpace N :=
    { toFun := fun p ↦ ∑ n, ((N + 1) * locInner N Ω p (e n)) • e n
      map_add' := fun p q ↦ by
        simp only [hadd, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by
        simp only [hsmul, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_left_comm] }
  have hA : IsLocalizationOp N Ω A := fun p z ↦ eval_sum_locInner he p z
  exact ⟨A, hA, fun B hB ↦ LinearMap.ext fun p ↦ Subtype.ext <|
    Polynomial.funext fun z ↦ (hB p z).trans (hA p z).symm⟩

/-- `⟨L_Ω p, q⟩ = (N + 1) ∫_Ω p q̄ / (1 + |z|²)^N dm`: `L_Ω p` is the orthogonal projection of
`χ_Ω p` on `𝒫_N`, and `L_Ω` is self-adjoint and positive. -/
theorem IsLocalizationOp.polyInner_apply (hA : IsLocalizationOp N Ω A)
    (p q : PolySpace N) :
    polyInner N (A p) q = (N + 1) * ∫ z in Ω, (p : ℂ[X]).eval z * conj ((q : ℂ[X]).eval z) /
      ((1 + ‖z‖ ^ 2) ^ N : ℝ) ∂chordalMeasure := by
  obtain ⟨e, he, -⟩ := exists_isOrthoBasis_monomial N
  change _ = (N + 1) * locInner N Ω p q
  rw [hA.apply_eq he, ← innerLeft_apply, map_sum]
  simp only [map_smul, innerLeft_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have h : ∀ n, locInner N Ω p (e n) * polyInner N (e n) q =
      ∫ z in Ω, conj (polyInner N q (e n)) * ((p : ℂ[X]).eval z *
        conj ((e n : ℂ[X]).eval z) / ((1 + ‖z‖ ^ 2) ^ N : ℝ)) ∂chordalMeasure := fun n ↦ by
    rw [integral_const_mul, conj_polyInner, mul_comm, locInner]
  simp only [h]
  rw [← integral_finsetSum _ fun n _ ↦ ((integrable_eval_mul p (e n)).restrict).const_mul _,
    locInner]
  congr 1
  funext z
  have hq : (q : ℂ[X]).eval z = ∑ n, polyInner N q (e n) * (e n : ℂ[X]).eval z := by
    conv_lhs => rw [← he.sum_eq q]
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, eval_finsetSum, eval_smul,
      smul_eq_mul]
  rw [hq, map_sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring

/-! ### Eigenvalues -/

/-- `⟨L_Ω p, p⟩ = (N + 1) ∫_Ω u`. -/
private lemma IsLocalizationOp.polyInner_self_apply (hA : IsLocalizationOp N Ω A)
    (p : PolySpace N) :
    polyInner N (A p) p = (((N + 1) * ∫ z in Ω, density N p z ∂chordalMeasure : ℝ) : ℂ) := by
  rw [hA.polyInner_apply, ← locInner, locInner_self]
  push_cast
  rfl

/-- An orthonormal eigenbasis of `L_Ω`, with nonnegative eigenvalues. -/
private lemma IsLocalizationOp.exists_eigen (hA : IsLocalizationOp N Ω A) :
    ∃ (x : Fin (N + 1) → ℝ) (e : Fin (N + 1) → PolySpace N), IsOrthoBasis N e ∧
      (∀ j, A (e j) = (x j : ℂ) • e j) ∧
      (A.charpoly.roots = Finset.univ.val.map fun j ↦ (x j : ℂ)) ∧
      (∀ j, x j = (N + 1) * ∫ z in Ω, density N (e j) z ∂chordalMeasure) ∧ ∀ j, 0 ≤ x j := by
  obtain ⟨x, e, he, hAe, hr⟩ := exists_eigenbasis (A := A) fun q ↦ by
    rw [hA.polyInner_self_apply, Complex.ofReal_im]
  have hx : ∀ j, x j = (N + 1) * ∫ z in Ω, density N (e j) z ∂chordalMeasure := fun j ↦ by
    have h := hA.polyInner_self_apply (e j)
    rw [hAe, ← innerLeft_apply, map_smul, innerLeft_apply, he, ite_eq_left rfl, smul_eq_mul,
      mul_one] at h
    exact Complex.ofReal_injective h
  exact ⟨x, e, he, hAe, hr, hx, fun j ↦ (hx j).symm ▸
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ density_nonneg N _ z)⟩

/-- The eigenvalues of `L_Ω` are positive if `m(Ω) > 0`. -/
theorem IsLocalizationOp.eigenvalue_pos (hA : IsLocalizationOp N Ω A)
    (h0 : 0 < chordalMeasure Ω) {x : ℂ} (hx : x ∈ A.charpoly.roots) : 0 < x.re ∧ x.im = 0 := by
  obtain ⟨y, e, he, -, hr, hy, -⟩ := hA.exists_eigen
  rw [hr] at hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re, hy]
  refine mul_pos (by positivity) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ density_nonneg N _ z)
    (integrable_density (e j).natDegree_le).integrableOn]
  have hne : (e j : ℂ[X]) ≠ 0 := fun h ↦ by
    have h1 := he j j
    rw [ite_eq_left rfl, h] at h1
    simp [polyInner] at h1
  have hz : chordalMeasure {z | (e j : ℂ[X]).IsRoot z} = 0 :=
    withDensity_absolutelyContinuous _ _ ((finite_setOfPred_isRoot hne).measure_zero volume)
  refine h0.trans_le ?_
  rw [← measure_sdiff_null hz]
  refine measure_mono fun z hz ↦ ⟨?_, hz.1⟩
  have h1 : (e j : ℂ[X]).eval z ≠ 0 := hz.2
  exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 h1)) (pow_ne_zero _ (by positivity))

/-! ### The operator norm -/

/-- The largest eigenvalue is the norm of `L_Ω` and the largest concentration. -/
private lemma IsLocalizationOp.exists_max (hA : IsLocalizationOp N Ω A) :
    ∃ M : ℝ, (M : ℂ) ∈ A.charpoly.roots ∧ (∀ x : ℝ, (x : ℂ) ∈ A.charpoly.roots → x ≤ M) ∧
      opNorm N A = M ∧ (∀ p : PolySpace N, concentration N Ω p ≤ M) ∧
      ∃ p : PolySpace N, concentration N Ω p = M := by
  obtain ⟨x, e, he, hAe, hr, hx, hx0⟩ := hA.exists_eigen
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  replace hj : ∀ i, x i ≤ x j := fun i ↦ hj i (Finset.mem_univ i)
  have hsum : ∀ (a : Fin (N + 1) → ℂ) (r : PolySpace N),
      polyInner N (∑ i, a i • e i : PolySpace N) r = ∑ i, a i * polyInner N (e i) r :=
    fun a r ↦ by
      rw [← innerLeft_apply, map_sum]
      simp only [map_smul, innerLeft_apply, smul_eq_mul]
  have hself : ∀ (p : PolySpace N) (i), polyInner N p (e i) * polyInner N (e i) p =
      ((‖polyInner N p (e i)‖ ^ 2 : ℝ) : ℂ) := fun p i ↦ by
    rw [← conj_polyInner N p, Complex.mul_conj']
    push_cast
    rfl
  have hn : ∀ p : PolySpace N, polyNorm N p ^ 2 = ∑ i, ‖polyInner N p (e i)‖ ^ 2 := fun p ↦ by
    refine Complex.ofReal_injective ?_
    rw [← polyInner_self, Complex.ofReal_sum]
    conv_lhs => arg 2; rw [← he.sum_eq p]
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ ↦ hself p i
  have hAp : ∀ p : PolySpace N, A p = ∑ i, (polyInner N p (e i) * x i) • e i := fun p ↦ by
    conv_lhs => rw [← he.sum_eq p]
    simp only [map_sum, map_smul, hAe, smul_smul]
  have hAe' : ∀ (p : PolySpace N) (i), polyInner N (A p) (e i) = polyInner N p (e i) * x i :=
    fun p i ↦ by
      rw [hAp, hsum]
      have he' : ∀ a b, polyInner N (e a) (e b) = if a = b then 1 else 0 := he
      simp only [he', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hnorm : ∀ p : PolySpace N, polyNorm N (A p) ≤ x j * polyNorm N p := fun p ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg (hx0 j) (Real.sqrt_nonneg _))
    rw [mul_pow, hn, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hAe', norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hx0 i), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx0 i) (hj i) 2) (sq_nonneg _)
  have hquad : ∀ p : PolySpace N, (N + 1) * ∫ z in Ω, density N p z ∂chordalMeasure ≤
      x j * polyNorm N p ^ 2 := fun p ↦ by
    have h : (((N + 1) * ∫ z in Ω, density N p z ∂chordalMeasure : ℝ) : ℂ) =
        ((∑ i, x i * ‖polyInner N p (e i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hA.polyInner_self_apply, Complex.ofReal_sum]
      conv_lhs => rw [hAp p]
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_right_comm, hself, ← Complex.ofReal_mul, mul_comm]
    rw [Complex.ofReal_injective h, hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hj i) (sq_nonneg _)
  have h1 : polyNorm N (e j) = 1 := by
    have h := he j j
    rw [ite_eq_left rfl, polyInner_self, Complex.ofReal_eq_one] at h
    exact (pow_eq_one_iff_of_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 h
  have hratio : ∀ p : PolySpace N, polyNorm N (A p) / polyNorm N p ≤ x j := fun p ↦
    div_le_of_le_mul₀ (Real.sqrt_nonneg _) (hx0 j) (hnorm p)
  have hmem : ∀ y : ℝ, (y : ℂ) ∈ A.charpoly.roots ↔ ∃ i, x i = y := fun y ↦ by
    simp only [hr, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      Complex.ofReal_inj]
  refine ⟨x j, (hmem _).2 ⟨j, rfl⟩, fun y hy ↦ ?_, ?_, fun p ↦ ?_, e j, ?_⟩
  · obtain ⟨i, rfl⟩ := (hmem y).1 hy
    exact hj i
  · refine le_antisymm (ciSup_le hratio) (le_ciSup_of_le ⟨x j, forall_mem_range.2 hratio⟩
      (e j) ?_)
    have h2 : polyNorm N (A (e j)) = x j := by
      refine (pow_left_inj₀ (Real.sqrt_nonneg _) (hx0 j) two_ne_zero).1 ?_
      change polyNorm N (A (e j)) ^ 2 = x j ^ 2
      rw [hn]
      have he' : ∀ a b, polyInner N (e a) (e b) = if a = b then 1 else 0 := he
      simp only [hAe', he', ite_mul, one_mul, zero_mul, apply_ite (‖·‖ ^ 2),
        Complex.norm_real, Real.norm_of_nonneg (hx0 _), norm_zero, zero_pow two_ne_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h1, h2, div_one]
  · exact div_le_of_le_mul₀ (sq_nonneg _) (hx0 j) (hquad p)
  · rw [concentration, h1, one_pow, div_one, ← hx]

/-- `‖L_Ω‖ = sup C_{N,Ω}`. -/
theorem IsLocalizationOp.opNorm_eq (hA : IsLocalizationOp N Ω A) :
    opNorm N A = ⨆ p : PolySpace N, concentration N Ω p := by
  obtain ⟨M, -, -, hM, hle, p, hp⟩ := hA.exists_max
  rw [hM]
  exact le_antisymm (le_ciSup_of_le ⟨M, forall_mem_range.2 hle⟩ p hp.ge) (ciSup_le hle)

/-- `‖L_Ω‖` is the largest eigenvalue. -/
theorem IsLocalizationOp.isGreatest_opNorm (hA : IsLocalizationOp N Ω A) :
    IsGreatest {x : ℝ | (x : ℂ) ∈ A.charpoly.roots} (opNorm N A) := by
  obtain ⟨M, hmem, hmax, hM, -⟩ := hA.exists_max
  rw [hM]
  exact ⟨hmem, hmax⟩

/-- The norm of `L_Ω` is largest for the discs. -/
theorem IsLocalizationOp.opNorm_le (hN : N ≠ 0) (hA : IsLocalizationOp N Ω A)
    {B : PolySpace N →ₗ[ℂ] PolySpace N}
    (hB : IsLocalizationOp N (centredDisc (chordalMeasure.real Ω)) B) :
    opNorm N A ≤ opNorm N B := by
  obtain ⟨M, -, -, hM, -, p, hp⟩ := hA.exists_max
  obtain ⟨M', -, -, hM', hle, -⟩ := hB.exists_max
  have h1 : (1 : ℂ[X]) ∈ degreeLE ℂ (N : WithBot ℕ) :=
    mem_degreeLE.2 (natDegree_le_iff_degree_le.1 (natDegree_one.trans_le (Nat.zero_le _)))
  rw [hM, hM', ← hp]
  exact (concentration_le hN p.natDegree_le Ω).trans (hle ⟨1, h1⟩)

/-! ### Schatten norms -/

/-- `‖L_Ω‖₁ = (N + 1) m(Ω)`. -/
theorem IsLocalizationOp.schattenNorm_one (hA : IsLocalizationOp N Ω A) :
    schattenNorm 1 A = (N + 1) * chordalMeasure.real Ω := by
  obtain ⟨x, e, he, -, hr, hx, hx0⟩ := hA.exists_eigen
  have h1 : ∀ z : ℂ, ∑ j, density N (e j) z = 1 := fun z ↦ by
    have h : ((∑ j, ‖(e j : ℂ[X]).eval z‖ ^ 2 : ℝ) : ℂ) = (((1 + ‖z‖ ^ 2) ^ N : ℝ) : ℂ) := by
      have hs := he.sum_eval_mul z z
      simp only [← starRingEnd_apply, Complex.mul_conj'] at hs
      push_cast
      exact hs
    simp only [density]
    rw [← Finset.sum_div, Complex.ofReal_injective h, div_self (by positivity)]
  rw [schattenNorm_eq hr, div_one, Real.rpow_one]
  simp only [Real.rpow_one, abs_of_nonneg (hx0 _)]
  simp only [hx]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦
    (integrable_density (e j).natDegree_le).restrict]
  simp only [h1, setIntegral_const, smul_eq_mul, mul_one]

/-- The Hilbert-Schmidt norm of `L_Ω`. -/
theorem IsLocalizationOp.schattenNorm_two_sq (hA : IsLocalizationOp N Ω A) :
    schattenNorm 2 A ^ 2 = (N + 1) ^ 2 * ∫ w in Ω, ∫ ζ in Ω,
      ‖1 + w * conj ζ‖ ^ (2 * N) / ((1 + ‖ζ‖ ^ 2) ^ N * (1 + ‖w‖ ^ 2) ^ N)
        ∂chordalMeasure ∂chordalMeasure := by
  obtain ⟨x, e, he, hAe, hr, -, -⟩ := hA.exists_eigen
  have hsq : schattenNorm 2 A ^ 2 = ∑ j, x j ^ 2 := by
    rw [schattenNorm_eq hr]
    simp only [Real.rpow_two, sq_abs]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  have hx : ∀ j, ((x j ^ 2 : ℝ) : ℂ) = (N + 1) * locInner N Ω (A (e j)) (e j) := fun j ↦ by
    have h : polyInner N (A (A (e j))) (e j) = ((x j ^ 2 : ℝ) : ℂ) := by
      rw [hAe, map_smul, hAe, smul_smul, ← innerLeft_apply, map_smul, innerLeft_apply, he,
        ite_eq_left rfl, smul_eq_mul, mul_one, sq, Complex.ofReal_mul]
    rw [← h, hA.polyInner_apply, locInner]
  have hin : ∀ w : ℂ, ∑ j, (A (e j) : ℂ[X]).eval w * conj ((e j : ℂ[X]).eval w) /
      ((1 + ‖w‖ ^ 2) ^ N : ℝ) = (N + 1) * ((∫ ζ in Ω,
        ‖1 + w * conj ζ‖ ^ (2 * N) / ((1 + ‖ζ‖ ^ 2) ^ N * (1 + ‖w‖ ^ 2) ^ N)
          ∂chordalMeasure : ℝ) : ℂ) := fun w ↦ by
    have hi : ∀ j, Integrable (fun ζ : ℂ ↦ (1 + w * conj ζ) ^ N / ((1 + ‖ζ‖ ^ 2) ^ N : ℝ) *
        (e j : ℂ[X]).eval ζ * (conj ((e j : ℂ[X]).eval w) / ((1 + ‖w‖ ^ 2) ^ N : ℝ)))
        (chordalMeasure.restrict Ω) := fun j ↦ by
      have hk : (reprKernel N w).natDegree ≤ N := by
        refine natDegree_pow_le_of_le N ?_ |>.trans_eq (mul_one N)
        rw [add_comm, ← C_1]
        exact natDegree_linear_le
      refine ((integrable_eval_mul (e j) ⟨reprKernel N w, mem_degreeLE.2
        (natDegree_le_iff_degree_le.1 hk)⟩).restrict.mul_const
        (conj ((e j : ℂ[X]).eval w) / ((1 + ‖w‖ ^ 2) ^ N : ℝ))).congr
        (ae_of_all _ fun ζ ↦ ?_)
      simp only [reprKernel, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X, map_pow,
        map_add, map_one, map_mul, Complex.conj_conj]
      ring
    have h : ∀ j, (A (e j) : ℂ[X]).eval w * conj ((e j : ℂ[X]).eval w) /
        ((1 + ‖w‖ ^ 2) ^ N : ℝ) = (N + 1) * ∫ ζ in Ω,
          (1 + w * conj ζ) ^ N / ((1 + ‖ζ‖ ^ 2) ^ N : ℝ) * (e j : ℂ[X]).eval ζ *
            (conj ((e j : ℂ[X]).eval w) / ((1 + ‖w‖ ^ 2) ^ N : ℝ)) ∂chordalMeasure := fun j ↦ by
      rw [hA, localizationFun, integral_mul_const]
      ring
    simp only [h]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦ hi j, ← integral_complex_ofReal]
    congr 2
    funext ζ
    have hs := he.sum_eval_mul ζ w
    simp only [← starRingEnd_apply] at hs
    have h2 : (1 + w * conj ζ) ^ N * (1 + ζ * conj w) ^ N =
        ((‖1 + w * conj ζ‖ ^ (2 * N) : ℝ) : ℂ) := by
      have h3 : 1 + ζ * conj w = conj (1 + w * conj ζ) := by
        rw [map_add, map_one, map_mul, Complex.conj_conj, mul_comm]
      rw [h3, ← mul_pow, Complex.mul_conj', ← pow_mul]
      push_cast
      rfl
    rw [Complex.ofReal_div, ← h2, ← hs, Finset.mul_sum, Complex.ofReal_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum]
  simp only [hx, locInner]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦
    (integrable_eval_mul (A (e j)) (e j)).restrict]
  simp only [hin]
  rw [integral_const_mul, integral_complex_ofReal]
  push_cast
  ring

/-! ### Comparison of the Hilbert-Schmidt norms -/

/-- The double integral of the kernel over `s × s`, as a lower integral. -/
private lemma ofReal_integral_kernel (N : ℕ) (s : Set ℂ) :
    ENNReal.ofReal (∫ w in s, ∫ ζ in s, (1 - chordalDist w ζ ^ 2) ^ N
        ∂chordalMeasure ∂chordalMeasure) =
      ∫⁻ w in s, ∫⁻ ζ in s, ENNReal.ofReal ((1 - chordalDist w ζ ^ 2) ^ N)
        ∂chordalMeasure ∂chordalMeasure := by
  have hc : Continuous fun p : ℂ × ℂ ↦ (1 - chordalDist p.1 p.2 ^ 2) ^ N :=
    (continuous_const.sub (continuous_chordalDist.pow 2)).pow N
  have h01 : ∀ w ζ, 0 ≤ 1 - chordalDist w ζ ^ 2 ∧ 1 - chordalDist w ζ ^ 2 ≤ 1 := fun w ζ ↦
    ⟨sub_nonneg.2 (pow_le_one₀ (chordalDist_nonneg _ _) (chordalDist_le_one _ _)),
      sub_le_self _ (sq_nonneg _)⟩
  have h0 : ∀ w ζ, 0 ≤ (1 - chordalDist w ζ ^ 2) ^ N := fun w ζ ↦ pow_nonneg (h01 w ζ).1 _
  have h1 : ∀ w ζ, ‖(1 - chordalDist w ζ ^ 2) ^ N‖ ≤ 1 := fun w ζ ↦ by
    rw [Real.norm_of_nonneg (h0 w ζ)]
    exact pow_le_one₀ (h01 w ζ).1 (h01 w ζ).2
  have hi : ∀ w, Integrable (fun ζ ↦ (1 - chordalDist w ζ ^ 2) ^ N)
      (chordalMeasure.restrict s) := fun w ↦
    Integrable.of_bound (hc.comp (Continuous.prodMk_right w)).aestronglyMeasurable 1
      (ae_of_all _ (h1 w))
  have ho : Integrable (fun w ↦ ∫ ζ in s, (1 - chordalDist w ζ ^ 2) ^ N ∂chordalMeasure)
      (chordalMeasure.restrict s) := by
    refine Integrable.of_bound (hc.stronglyMeasurable.integral_prod_right'
      (ν := chordalMeasure.restrict s)).aestronglyMeasurable
      (chordalMeasure.real s) (ae_of_all _ fun w ↦ ?_)
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (h1 w))).trans_eq ?_
    rw [one_mul, measureReal_restrict_apply_univ]
  rw [ofReal_integral_eq_lintegral_ofReal ho
    (ae_of_all _ fun w ↦ integral_nonneg fun ζ ↦ h0 w ζ)]
  exact lintegral_congr fun w ↦
    ofReal_integral_eq_lintegral_ofReal (hi w) (ae_of_all _ (h0 w))

/-- The kernel of `schattenNorm_two_sq` is `(1 - chordalDist w ζ²)^N`. -/
private lemma kernel_eq (N : ℕ) (w ζ : ℂ) :
    ‖1 + w * conj ζ‖ ^ (2 * N) / ((1 + ‖ζ‖ ^ 2) ^ N * (1 + ‖w‖ ^ 2) ^ N) =
      (1 - chordalDist w ζ ^ 2) ^ N := by
  rw [← norm_chordalCoh_sq, chordalCoh, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), div_pow, mul_pow, pow_mul, mul_comm ((1 + ‖ζ‖ ^ 2) ^ N)]

/-- The normalized area of `𝕊²` is the image of `chordalMeasure`. -/
private lemma normSphereMeasure_two_eq_map :
    normSphereMeasure 2 = chordalMeasure.map sphereOfComplex := by
  rw [map_sphereOfComplex_chordalMeasure, normSphereMeasure, sphereMeasure,
    ← toSphere_univ_fin_three]

/-- The kernel of `𝒫_N` as a function of the distance in `𝕊²`. -/
private noncomputable def sphereProfile (N : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max 0 (1 - r ^ 2 / 4)) ^ N)

/-- The double integral of Theorem 7.1 for two indicators of the image of `t ⊆ ℂ`. -/
private lemma lintegral_indicator_sphereProfile (N : ℕ) {t : Set ℂ} (ht : MeasurableSet t) :
    ∫⁻ x, ∫⁻ y, (sphereOfComplex '' t).indicator 1 x * (sphereOfComplex '' t).indicator 1 y *
        sphereProfile N (dist x y) ∂normSphereMeasure 2 ∂normSphereMeasure 2 =
      ∫⁻ w in t, ∫⁻ ζ in t, ENNReal.ofReal ((1 - chordalDist w ζ ^ 2) ^ N)
        ∂chordalMeasure ∂chordalMeasure := by
  have hS : MeasurableEmbedding sphereOfComplex :=
    continuous_sphereOfComplex.measurableEmbedding injective_sphereOfComplex
  have hind : ∀ z, (sphereOfComplex '' t).indicator (1 : Sph 2 → ℝ≥0∞) (sphereOfComplex z) =
      t.indicator 1 z := fun z ↦ by
    by_cases hz : z ∈ t
    · rw [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem _ hz)]
      rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem
        (mt injective_sphereOfComplex.mem_set_image.1 hz)]
  have hφd : ∀ w ζ, sphereProfile N (dist (sphereOfComplex w) (sphereOfComplex ζ)) =
      ENNReal.ofReal ((1 - chordalDist w ζ ^ 2) ^ N) := fun w ζ ↦ by
    have h : 0 ≤ 1 - chordalDist w ζ ^ 2 := by
      rw [← norm_chordalCoh_sq]
      positivity
    simp only [sphereProfile, dist_sphereOfComplex]
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_cancel_left₀ _ four_ne_zero,
      max_eq_right h]
  have hmul : ∀ (u : ℂ) (g : ℂ → ℝ≥0∞), t.indicator 1 u * g u = t.indicator g u := fun u g ↦ by
    by_cases hu : u ∈ t <;> simp [hu]
  rw [normSphereMeasure_two_eq_map, hS.lintegral_map, ← lintegral_indicator ht]
  refine lintegral_congr fun w ↦ ?_
  rw [hS.lintegral_map]
  simp only [hind, hφd, mul_assoc]
  rw [lintegral_const_mul' _ _ (by by_cases hw : w ∈ t <;> simp [hw]),
    ← hmul w fun w ↦ ∫⁻ ζ in t, _ ∂chordalMeasure, ← lintegral_indicator ht]
  exact congrArg _ (lintegral_congr fun ζ ↦
    hmul ζ fun ζ ↦ ENNReal.ofReal ((1 - chordalDist w ζ ^ 2) ^ N))

/-- The Riesz inequality on `𝕊²`, for the kernel of `𝒫_N` and a set and the disc of the same
measure. -/
private lemma lintegral_kernel_le (N : ℕ) {s : Set ℂ} (hs : MeasurableSet s) :
    ∫⁻ w in s, ∫⁻ ζ in s, ENNReal.ofReal ((1 - chordalDist w ζ ^ 2) ^ N)
        ∂chordalMeasure ∂chordalMeasure ≤
      ∫⁻ w in centredDisc (chordalMeasure.real s), ∫⁻ ζ in centredDisc (chordalMeasure.real s),
        ENNReal.ofReal ((1 - chordalDist w ζ ^ 2) ^ N) ∂chordalMeasure ∂chordalMeasure := by
  set D : Set ℂ := centredDisc (chordalMeasure.real s)
  have hDm : MeasurableSet D :=
    (isClosed_le ((continuous_chordalDist.comp (continuous_id.prodMk continuous_const)).pow 2)
      continuous_const).measurableSet
  have hDs : chordalMeasure D = chordalMeasure s :=
    (measureReal_eq_measureReal_iff).1
      (chordalMeasure_centredDisc ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hS : MeasurableEmbedding sphereOfComplex :=
    continuous_sphereOfComplex.measurableEmbedding injective_sphereOfComplex
  have himg : ∀ t : Set ℂ,
      normSphereMeasure 2 (sphereOfComplex '' t) = chordalMeasure t := fun t ↦ by
    rw [normSphereMeasure_two_eq_map, hS.map_apply, injective_sphereOfComplex.preimage_image]
  set f : Sph 2 → ℝ≥0∞ := (sphereOfComplex '' s).indicator 1 with hf
  set fs : Sph 2 → ℝ≥0∞ := (sphereOfComplex '' D).indicator 1 with hfs
  have hfm : ∀ t : Set ℂ, MeasurableSet t →
      Measurable ((sphereOfComplex '' t).indicator (1 : Sph 2 → ℝ≥0∞)) := fun t ht ↦
    measurable_one.indicator (hS.measurableSet_image.2 ht)
  have hlev : ∀ (t : Set (Sph 2)) (c : ℝ≥0∞),
      {x | c < t.indicator (1 : Sph 2 → ℝ≥0∞) x} = if c < 1 then t else ∅ := fun t c ↦ by
    ext x
    by_cases hx : x ∈ t <;> split_ifs with hc <;> simp [hx, hc]
  have hr : IsSymmRearrangement (sphereOfComplex 0) f fs := by
    refine ⟨hfm D hDm, fun x y hxy ↦ ?_, fun t ↦ ?_⟩
    · by_cases hy : y ∈ sphereOfComplex '' D
      swap
      · rw [hfs, indicator_of_notMem hy]
        exact zero_le
      obtain ⟨w, hw, rfl⟩ := hy
      have hx : x ∈ sphereOfComplex '' D := by
        have h2 : chordalDist w 0 < 1 := by
          have h := norm_chordalCoh_sq w 0
          have : 0 < ‖chordalCoh w 0‖ := by
            rw [chordalCoh, map_zero, mul_zero, add_zero, norm_div, norm_one, Complex.norm_real]
            exact div_pos one_pos (norm_pos_iff.2 (by positivity))
          nlinarith [chordalDist_nonneg w 0]
        rw [dist_sphereOfComplex] at hxy
        have hxr : x ∈ range sphereOfComplex := by
          rw [range_sphereOfComplex]
          intro hN
          have hfar : dist x (sphereOfComplex 0) = 2 := by
            have h0 : (sphereOfComplex 0 : EuclideanSpace ℝ (Fin 3)) = -x := by
              rw [hN]
              ext i
              fin_cases i <;> simp [sphereOfComplex]
            rw [Subtype.dist_eq, h0, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
              mem_sphere_zero_iff_norm.1 x.property]
            norm_num
          linarith
        obtain ⟨z, rfl⟩ := hxr
        refine ⟨z, ?_, rfl⟩
        rw [dist_sphereOfComplex] at hxy
        exact (pow_le_pow_left₀ (chordalDist_nonneg _ _) (by linarith) 2).trans hw
      rw [hfs, indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hw), Pi.one_apply,
        Pi.one_apply]
    · rw [hf, hfs, hlev, hlev]
      split_ifs
      · rw [himg, himg, hDs]
      · rfl
  have hφa : AntitoneOn (sphereProfile N) (Ici 0) := fun a ha b _ hab ↦ by
    have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl (by linarith)) _)
  have h := theorem7_1 two_ne_zero (hfm s hs) (hfm s hs) hr hr hφa
  rwa [lintegral_indicator_sphereProfile N hs, lintegral_indicator_sphereProfile N hDm] at h

/-- The Hilbert-Schmidt norm of `L_Ω` is largest for the discs. -/
theorem IsLocalizationOp.schattenNorm_two_le (hA : IsLocalizationOp N Ω A) (hΩ : MeasurableSet Ω)
    {B : PolySpace N →ₗ[ℂ] PolySpace N}
    (hB : IsLocalizationOp N (centredDisc (chordalMeasure.real Ω)) B) :
    schattenNorm 2 A ≤ schattenNorm 2 B := by
  have h := lintegral_kernel_le N hΩ
  rw [← ofReal_integral_kernel, ← ofReal_integral_kernel, ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun w ↦ integral_nonneg fun ζ ↦ pow_nonneg (sub_nonneg.2
      (pow_le_one₀ (chordalDist_nonneg _ _) (chordalDist_le_one _ _))) _)] at h
  have hsq : schattenNorm 2 A ^ 2 ≤ schattenNorm 2 B ^ 2 := by
    rw [hA.schattenNorm_two_sq, hB.schattenNorm_two_sq]
    simp only [kernel_eq]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  refine le_of_sq_le_sq hsq (Real.rpow_nonneg (Multiset.sum_nonneg fun y hy ↦ ?_) _)
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
  positivity

end ConcStab
