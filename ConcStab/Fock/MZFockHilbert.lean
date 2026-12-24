/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
-- Provenance: copied, keeping only what is needed, from `FockHilbert.lean`,
-- `IncompleteGamma.lean` of
-- MR4492500/MZFock (same author), keeping the namespace `MZFock`.
module

public import ConcStab.Fock.MZFockNorm

/-!
# The Fock space as a Hilbert space

The isometry with `ℓ²`, the reproducing formula, orthogonality of the monomials and the pointwise
bound.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- `|e_k(w)|² = (π|w|²)ᵏ / k!`. -/
private theorem norm_sq_monomialFock (k : ℕ) (w : ℂ) :
    ‖monomialFock k w‖ ^ 2 = (Real.pi * ‖w‖ ^ 2) ^ k / k.factorial := by
  rw [monomialFock, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
    mul_comm k 2, pow_mul, mul_pow]
  ring

/-- The normalizations of `e_k` and of the `k`-th Taylor coefficient are inverse to each
other. -/
private theorem sqrt_factorial_div_mul_sqrt (k : ℕ) :
    √(k.factorial / Real.pi ^ k) * √(Real.pi ^ k / k.factorial) = 1 := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
  congr 1
  field_simp

/-- The conjugates of the values `e_k(w)` are square summable. -/
theorem memℓp_kernelVec (w : ℂ) : Memℓp (fun k : ℕ ↦ conj (monomialFock k w)) 2 := by
  refine memℓp_gen ?_
  simpa [norm_sq_monomialFock] using Real.summable_pow_div_factorial (Real.pi * ‖w‖ ^ 2)

/-- The vector of `ℓ²` which represents the kernel `k(·, w)`: its coordinates are the conjugates of
`e_k(w)`. -/
noncomputable def kernelVec (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ conj (monomialFock k w), memℓp_kernelVec w⟩

/-- The coordinates of `kernelVec`. -/
theorem kernelVec_apply (w : ℂ) (k : ℕ) : kernelVec w k = conj (monomialFock k w) := rfl

/-- The entire function `∑ c_k e_k`. -/
noncomputable def ofL2 (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ℂ := inner ℂ (kernelVec z) c

/-- The power series of `ofL2 c`. -/
theorem hasSum_ofL2 (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) :
    HasSum (fun k ↦ c k * monomialFock k z) (ofL2 c z) := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (kernelVec z) c).congr_fun fun k ↦ ?_
  rw [RCLike.inner_apply, kernelVec_apply, Complex.conj_conj]

/-- The power series of `ofL2 c`, with its Taylor coefficients. -/
private theorem hasSum_ofL2_pow (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) :
    HasSum (fun k ↦ (c k * (√(Real.pi ^ k / k.factorial) : ℝ)) * z ^ k) (ofL2 c z) := by
  simpa only [monomialFock, mul_assoc] using hasSum_ofL2 c z

/-- `‖c‖² = ∑ |c_k|²` in `ℓ²`. -/
private theorem hasSum_norm_sq (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k ↦ ‖c k‖ ^ 2) (‖c‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) c

/-- `ofL2` is an isometry. -/
theorem fockSq_ofL2 (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    fockSq (ofL2 c) = ENNReal.ofReal (‖c‖ ^ 2) := by
  rw [fockSq_of_hasSum (hasSum_ofL2_pow c), ← (hasSum_norm_sq c).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hasSum_norm_sq c).summable]
  refine tsum_congr fun k ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

/-- The Fock space is the image of `ℓ²`. -/
theorem memFock_iff_exists_ofL2 {f : ℂ → ℂ} : MemFock f ↔ ∃ c, f = ofL2 c := by
  constructor
  · intro hf
    set a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
    have hs : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z) :=
      hasSum_taylorCoeff_mul_pow hf.differentiable
    set d : ℕ → ℂ := fun k ↦ a k * (√(k.factorial / Real.pi ^ k) : ℝ) with hd
    have hsum : Summable fun k ↦ ‖d k‖ ^ 2 := by
      have hfin := hf.fockSq_lt_top.ne
      rw [fockSq_of_hasSum hs] at hfin
      refine (ENNReal.summable_toReal hfin).congr fun k ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm,
        ENNReal.toReal_ofReal (by positivity), hd]
      simp only
      rw [norm_mul (a k), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity)]
    have hmem : Memℓp d 2 := memℓp_gen (by simpa using hsum)
    refine ⟨⟨d, hmem⟩, funext fun z ↦ (hs z).unique ?_⟩
    refine (hasSum_ofL2_pow ⟨d, hmem⟩ z).congr_fun fun k ↦ ?_
    change a k * z ^ k = d k * _ * z ^ k
    rw [hd]
    simp only
    rw [mul_assoc (a k), ← Complex.ofReal_mul, sqrt_factorial_div_mul_sqrt, Complex.ofReal_one,
      mul_one]
  · rintro ⟨c, rfl⟩
    exact ⟨differentiable_of_hasSum_mul_pow (hasSum_ofL2_pow c),
      (fockSq_ofL2 c).trans_lt ENNReal.ofReal_lt_top⟩

/-- `ofL2` is additive. -/
theorem ofL2_add (c d : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ofL2 (c + d) z = ofL2 c z + ofL2 d z :=
  inner_add_right _ _ _

/-- `ofL2` is homogeneous. -/
theorem ofL2_smul (a : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ofL2 (a • c) z = a * ofL2 c z :=
  inner_smul_right _ _ _

/-- `ofL2` is injective. -/
theorem ofL2_injective : Function.Injective ofL2 := by
  intro c d h
  have h0 : ofL2 (c - d) = fun _ ↦ 0 := funext fun z ↦ by
    rw [ofL2, inner_sub_right]
    exact sub_eq_zero.2 (congrFun h z)
  have h1 := fockSq_ofL2 (c - d)
  rw [h0] at h1
  simp only [fockSq, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, lintegral_zero] at h1
  have h2 : ‖c - d‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h2 (sq_nonneg _))))

/-- `(e^{-π|z|²/2})² = e^{-π|z|²}`. -/
private theorem exp_half_mul_exp_half (z : ℂ) :
    Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) =
      Real.exp (-(Real.pi * ‖z‖ ^ 2)) := by
  rw [← Real.exp_add]
  ring_nf

/-- The function `(ofL2 c)(z) e^{-π|z|²/2}` belongs to `L²(ℂ)`, with norm `‖c‖`. -/
private theorem eLpNorm_ofL2_mul_exp (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    eLpNorm (fun z ↦ ofL2 c z * (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ)) 2 volume =
      ENNReal.ofReal ‖c‖ := by
  have h : ∫⁻ z, ‖ofL2 c z * (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ‖c‖ ^ (2 : ℝ) := by
    simp only [ENNReal.rpow_two]
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← fockSq_ofL2 c, fockSq]
    refine lintegral_congr fun z ↦ ?_
    rw [eNorm_mul, mul_pow, ← ofReal_norm (Complex.ofReal _), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le, sq,
      sq (Real.exp _), exp_half_mul_exp_half, ← sq]
  have hc : Continuous (ofL2 c) := (differentiable_of_hasSum_mul_pow (hasSum_ofL2_pow c)).continuous
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (by fun_prop : Continuous _).aestronglyMeasurable,
    ENNReal.toReal_ofNat, h, ← ENNReal.rpow_mul]
  norm_num

/-- The function `(ofL2 c)(z) e^{-π|z|²/2}` belongs to `L²(ℂ)`. -/
private theorem memLp_ofL2_mul_exp (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    MemLp (fun z ↦ ofL2 c z * (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ)) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_ofL2_mul_exp]
  exact ENNReal.ofReal_lt_top

/-- The linear isometry `c ↦ (ofL2 c)(z) e^{-π|z|²/2}` of `ℓ²` into `L²(ℂ)`. -/
private noncomputable def weightedL2 :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun c := (memLp_ofL2_mul_exp c).toLp _
  map_add' c d := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, ofL2_add, add_mul]
  map_smul' a c := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, ofL2_smul, smul_eq_mul, mul_assoc]
  norm_map' c := by
    change ‖(memLp_ofL2_mul_exp c).toLp _‖ = ‖c‖
    rw [Lp.norm_toLp, eLpNorm_ofL2_mul_exp, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- The inner product of the Fock space is the one of `ℓ²`. -/
theorem integral_ofL2_mul_conj (c d : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∫ z, ofL2 c z * conj (ofL2 d z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = inner ℂ d c := by
  rw [← weightedL2.inner_map_map d c, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ofL2_mul_exp c).coeFn_toLp, (memLp_ofL2_mul_exp d).coeFn_toLp]
    with z h1 h2
  change _ = inner ℂ ((memLp_ofL2_mul_exp d).toLp _ z) ((memLp_ofL2_mul_exp c).toLp _ z)
  rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← exp_half_mul_exp_half,
    Complex.ofReal_mul]
  ring

/-- `conj (e_k(w)) e_k(z) = (π z w̄)ᵏ / k!`. -/
private theorem conj_monomialFock_mul (k : ℕ) (z w : ℂ) :
    conj (monomialFock k w) * monomialFock k z = (Real.pi * z * conj w) ^ k / k.factorial := by
  have h : ((√(Real.pi ^ k / k.factorial) : ℝ) : ℂ) * (√(Real.pi ^ k / k.factorial) : ℝ) =
      (Real.pi : ℂ) ^ k / k.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [monomialFock, monomialFock, map_mul, map_pow, Complex.conj_ofReal, mul_mul_mul_comm, h,
    mul_pow, mul_pow]
  ring

/-- The exponential series of the kernel. -/
private theorem hasSum_fockKernel (z w : ℂ) :
    HasSum (fun k : ℕ ↦ (Real.pi * z * conj w) ^ k / (k.factorial : ℂ)) (fockKernel z w) := by
  rw [fockKernel, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- The reproducing property in `ℓ²`: `⟨k_z, k_w⟩ = k(z, w)`. -/
theorem inner_kernelVec (z w : ℂ) : inner ℂ (kernelVec z) (kernelVec w) = fockKernel z w := by
  have h := hasSum_ofL2 (kernelVec w) z
  have h2 : HasSum (fun k ↦ kernelVec w k * monomialFock k z) (fockKernel z w) := by
    refine (hasSum_fockKernel z w).congr_fun fun k ↦ ?_
    rw [kernelVec_apply, conj_monomialFock_mul]
  exact h.unique h2

/-! ### Properties of the reproducing kernels -/

/-- The monomials `e_k` are orthonormal. -/
theorem integral_monomialFock_mul_conj (j k : ℕ) :
    ∫ z, monomialFock j z * conj (monomialFock k z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) =
      if j = k then 1 else 0 := by
  have h : ∀ (i : ℕ) (z : ℂ), ofL2 (lp.single 2 i 1) z = monomialFock i z := fun i z ↦ by
    refine (hasSum_ofL2 _ z).unique ?_
    convert hasSum_single (f := fun k ↦ (lp.single 2 i (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) k *
      monomialFock k z) i fun k hk ↦ ?_ using 1
    · rw [lp.single_apply_self, one_mul]
    · rw [lp.single_apply_ne _ _ _ hk, zero_mul]
  simp only [← h]
  rw [integral_ofL2_mul_conj, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
    lp.coeFn_single, Pi.single_apply]
  simp only [eq_comm]

/-- `k(z, w) = e^{π z w̄}` is the reproducing kernel of the Fock space. -/
theorem integral_mul_conj_fockKernel {f : ℂ → ℂ} (hf : MemFock f) (w : ℂ) :
    ∫ z, f z * conj (fockKernel z w) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = f w := by
  obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hf
  have h : ∀ z, fockKernel z w = ofL2 (kernelVec w) z := fun z ↦ (inner_kernelVec z w).symm
  simp only [h]
  exact integral_ofL2_mul_conj c (kernelVec w)

/-- `k(z, z) = e^{π|z|²}`. -/
theorem fockKernel_self (z : ℂ) : fockKernel z z = (Real.exp (Real.pi * ‖z‖ ^ 2) : ℝ) := by
  rw [fockKernel, mul_assoc, Complex.mul_conj', Complex.ofReal_exp]
  push_cast
  rfl

/-- `‖k_w‖² = |k(w, w)|`. -/
theorem norm_sq_kernelVec (w : ℂ) : ‖kernelVec w‖ ^ 2 = ‖fockKernel w w‖ := by
  rw [← inner_kernelVec, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

/-- Cauchy–Schwarz for the square of the extended norm. -/
private theorem enorm_inner_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖inner ℂ x y‖ₑ ^ 2 ≤ ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ofReal_norm, ← mul_pow, mul_comm ‖y‖ₑ]
  exact pow_left_mono 2 (eNorm_inner_le_eNorm x y)

/-- `|f(λ)|² ≤ ‖f‖² k(λ, λ)` in the Fock space. -/
theorem enorm_sq_le {f : ℂ → ℂ} (hf : MemFock f) (w : ℂ) :
    ‖f w‖ₑ ^ 2 ≤ fockSq f * ‖fockKernel w w‖ₑ := by
  obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hf
  rw [fockSq_ofL2, ← ofReal_norm (fockKernel w w), ← norm_sq_kernelVec]
  exact enorm_inner_sq_le _ _

end MZFock
