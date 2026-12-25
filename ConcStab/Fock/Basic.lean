/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs
import ConcStab.Fock.MZFockHilbert

/-!
# The Bargmann-Fock space

Norms, pointwise bounds, kernels and density of the polynomials in `ℱ²`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {f g : ℂ → ℂ}

/-! ### Translation to the norm with values in `[0, ∞]` -/

/-- The density `|f(z)|² e^{-π|z|²}` is nonnegative. -/
lemma fockDensity_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ fockDensity f z := by
  unfold fockDensity; positivity

/-- The density of a continuous function is continuous. -/
lemma continuous_fockDensity (hf : Continuous f) : Continuous (fockDensity f) := by
  unfold fockDensity; fun_prop

/-- The norm of `MZFock` is the integral of `fockDensity`. -/
private lemma fockSq_eq_lintegral (f : ℂ → ℂ) :
    MZFock.fockSq f = ∫⁻ z, ENNReal.ofReal (fockDensity f z) := by
  refine lintegral_congr fun z ↦ ?_
  rw [fockDensity, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, neg_mul]

/-- The same, as a Bochner integral. -/
private lemma fockSq_eq_ofReal (hf : MemFock f) :
    MZFock.fockSq f = ENNReal.ofReal (∫ z, fockDensity f z) := by
  rw [fockSq_eq_lintegral, ofReal_integral_eq_lintegral_ofReal hf.integrable
    (ae_of_all _ (fockDensity_nonneg f))]

/-- `‖f‖² = ∫ |f|² e^{-π|z|²}`. -/
private lemma fockNorm_sq (f : ℂ → ℂ) : fockNorm f ^ 2 = ∫ z, fockDensity f z :=
  Real.sq_sqrt (integral_nonneg (fockDensity_nonneg f))

/-- The norm is nonnegative. -/
private lemma fockNorm_nonneg (f : ℂ → ℂ) : 0 ≤ fockNorm f := Real.sqrt_nonneg _

/-- `MemFock` implies the predicate of `MZFock`. -/
private lemma MemFock.toMZ (hf : MemFock f) : MZFock.MemFock f :=
  ⟨hf.differentiable, (fockSq_eq_ofReal hf).trans_lt ENNReal.ofReal_lt_top⟩

/-- The predicate of `MZFock` implies `MemFock`. -/
private lemma MemFock.of_MZ (hf : MZFock.MemFock f) : MemFock f := by
  have hc := continuous_fockDensity hf.differentiable.continuous
  refine ⟨hf.differentiable, hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fockDensity_nonneg f)),
    ← fockSq_eq_lintegral]
  exact hf.fockSq_lt_top

/-! ### The weighted functions in `L²` -/

/-- The function `f(z) e^{-π|z|²/2}`. -/
private noncomputable def weighted (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ)

/-- `|f e^{-π|z|²/2}|²` is the density. -/
private lemma norm_sq_weighted (f : ℂ → ℂ) (z : ℂ) : ‖weighted f z‖ ^ 2 = fockDensity f z := by
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    fockDensity, ← Real.exp_natCast_mul]
  ring_nf

/-- `f e^{-π|z|²/2}` is in `L²`. -/
private lemma memLp_weighted (hf : MemFock f) : MemLp (weighted f) 2 volume := by
  have hm : AEStronglyMeasurable (weighted f) volume := by
    have := hf.differentiable.continuous
    unfold weighted
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [norm_sq_weighted] using hf.integrable

/-- `f e^{-π|z|²/2}` as an element of `L²(ℂ)`. -/
private noncomputable def toL2 (hf : MemFock f) : Lp ℂ 2 (volume : Measure ℂ) :=
  (memLp_weighted hf).toLp _

/-- The inner product of `ℱ²`. -/
private lemma inner_toL2 (hf : MemFock f) (hg : MemFock g) :
    inner ℂ (toL2 hg) (toL2 hf) =
      ∫ z, f z * conj (g z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_weighted hf).coeFn_toLp, (memLp_weighted hg).coeFn_toLp] with z h1 h2
  rw [toL2, toL2, h1, h2, RCLike.inner_apply, weighted, weighted, map_mul, Complex.conj_ofReal]
  have he : Real.exp (-(Real.pi * ‖z‖ ^ 2)) = Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) *
      Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, Complex.ofReal_mul]
  ring

/-- The norm of `ℱ²` is the norm of `L²`. -/
private lemma norm_toL2 (hf : MemFock f) : ‖toL2 hf‖ = fockNorm f := by
  refine (sq_eq_sq₀ (norm_nonneg _) (fockNorm_nonneg f)).1 ?_
  have h : inner ℂ (toL2 hf) (toL2 hf) = ((∫ z, fockDensity f z : ℝ) : ℂ) := by
    rw [inner_toL2, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [Complex.mul_conj', fockDensity, neg_mul]
    push_cast
    rfl
  rw [fockNorm_sq, ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact Complex.ofReal_re _

/-- `toL2` commutes with subtraction. -/
private lemma toL2_sub (hf : MemFock f) (hg : MemFock g) (h : MemFock fun z ↦ f z - g z) :
    toL2 h = toL2 hf - toL2 hg := by
  rw [toL2, toL2, toL2, ← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun z ↦ ?_)
  simp only [weighted, Pi.sub_apply, sub_mul]

/-- Polynomials belong to the Fock space. -/
theorem memFock_polynomial (P : ℂ[X]) : MemFock fun z ↦ P.eval z := by
  exact .of_MZ (MZFock.memFock_eval P)

/-- The constant `1` has norm `1`. -/
theorem fockNorm_one : fockNorm (fun _ ↦ 1) = 1 := by
  have h : MemFock fun _ : ℂ ↦ (1 : ℂ) := .of_MZ (by simpa using MZFock.memFock_eval 1)
  have h1 := MZFock.fockSq_eval_one
  simp only [eval_one] at h1
  rw [fockSq_eq_ofReal h, ENNReal.ofReal_eq_one] at h1
  rw [fockNorm, h1, Real.sqrt_one]

/-- The Fock space is closed under subtraction. -/
theorem MemFock.sub (hf : MemFock f) (hg : MemFock g) : MemFock fun z ↦ f z - g z := by
  refine ⟨hf.differentiable.sub hg.differentiable, ?_⟩
  refine ((hf.integrable.const_mul 2).add (hg.integrable.const_mul 2)).mono'
    (continuous_fockDensity (hf.differentiable.continuous.sub
      hg.differentiable.continuous)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (fockDensity_nonneg _ z)]
  simp only [Pi.add_apply, fockDensity, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f z) (g z)) 2
  nlinarith [sq_nonneg (‖f z‖ - ‖g z‖)]

/-- The Fock space is closed under multiplication by constants. -/
theorem MemFock.const_mul (hf : MemFock f) (c : ℂ) : MemFock fun z ↦ c * f z := by
  refine ⟨hf.differentiable.const_mul c, ?_⟩
  refine (hf.integrable.const_mul (‖c‖ ^ 2)).congr (ae_of_all _ fun z ↦ ?_)
  simp only [fockDensity, norm_mul]
  ring

/-- The triangle inequality, in the form of a Lipschitz estimate. -/
theorem abs_fockNorm_sub_le (hf : MemFock f) (hg : MemFock g) :
    |fockNorm f - fockNorm g| ≤ fockNorm fun z ↦ f z - g z := by
  rw [← norm_toL2 hf, ← norm_toL2 hg, ← norm_toL2 (hf.sub hg), toL2_sub hf hg]
  exact abs_norm_sub_norm_le _ _

/-- The pointwise bound `|f(z)|² e^{-π|z|²} ≤ ‖f‖²`. -/
theorem MemFock.fockDensity_le (hf : MemFock f) (z : ℂ) : fockDensity f z ≤ fockNorm f ^ 2 := by
  have h := MZFock.enorm_sq_le hf.toMZ z
  rw [fockSq_eq_ofReal hf, MZFock.fockKernel_self, ← ofReal_norm (f z),
    ← ofReal_norm (Complex.ofReal _), Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul
      (integral_nonneg (fockDensity_nonneg f)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg (fockDensity_nonneg f))
      (Real.exp_pos _).le)] at h
  rw [fockNorm_sq, fockDensity, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  exact h

/-- The density of `κ_a` is the translate by `a` of the density of `1`. -/
private lemma fockDensity_fockKernel (a z : ℂ) :
    fockDensity (fockKernel a) z = fockDensity (fun _ ↦ 1) (z - a) := by
  have h : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 + ‖a‖ ^ 2 - 2 * (conj a * z).re := by
    simp only [Complex.sq_norm]
    rw [Complex.normSq_sub, mul_comm (conj a)]
  simp only [fockDensity, fockKernel, norm_mul, Complex.norm_exp, norm_one, one_pow, one_mul,
    ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 1
  rw [h, mul_assoc (Real.pi : ℂ), Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  push_cast
  ring

/-- The normalized kernels belong to the Fock space and have norm `1`. -/
theorem memFock_fockKernel (a : ℂ) : MemFock (fockKernel a) ∧ fockNorm (fockKernel a) = 1 := by
  have h1 : MemFock fun _ : ℂ ↦ (1 : ℂ) := by simpa using memFock_polynomial 1
  have he : fockDensity (fockKernel a) = fun z ↦ fockDensity (fun _ ↦ 1) (z - a) :=
    funext (fockDensity_fockKernel a)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold fockKernel; fun_prop
  · rw [he]; exact h1.integrable.comp_sub_right a
  · rw [fockNorm, he, integral_sub_right_eq_self (fockDensity fun _ ↦ 1) a]
    exact fockNorm_one

/-- Polynomials are dense in the Fock space. -/
theorem MemFock.exists_polynomial (hf : MemFock f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], fockNorm (fun z ↦ f z - P.eval z) < ε := by
  obtain ⟨P, hP⟩ := MZFock.exists_polynomial_fockSq_sub_lt hf.toMZ (pow_pos hε 2)
  have h := hf.sub (memFock_polynomial P)
  rw [fockSq_eq_ofReal h, ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 2)] at hP
  exact ⟨P, (Real.sqrt_lt' hε).2 hP⟩

/-- `e^{iθ} κ_a` belongs to `ℱ²`. -/
private lemma memFock_unimodular (a : ℂ) (θ : ℝ) :
    MemFock fun z ↦ Complex.exp (θ * Complex.I) * fockKernel a z :=
  (memFock_fockKernel a).1.const_mul _

/-- The reproducing formula for `κ_a`. -/
private lemma inner_fockKernel (hf : MemFock f) (a : ℂ) :
    inner ℂ (toL2 (memFock_fockKernel a).1) (toL2 hf) =
      f a * (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ) := by
  have hc : ∀ z, conj (fockKernel a z) =
      (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ) * conj (MZFock.fockKernel z a) := by
    intro z
    have : fockKernel a z =
        (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ) * MZFock.fockKernel z a := by
      rw [fockKernel, MZFock.fockKernel, Complex.ofReal_exp, mul_right_comm (Real.pi : ℂ)]
      push_cast
      rfl
    rw [this, map_mul, Complex.conj_ofReal]
  rw [inner_toL2, mul_comm (f a), ← MZFock.integral_mul_conj_fockKernel hf.toMZ a,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [hc]
  ring

/-- `|f(a)| e^{-π|a|²/2}` is the square root of the density. -/
private lemma norm_mul_exp_eq_sqrt (f : ℂ → ℂ) (a : ℂ) :
    ‖f a * (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ)‖ = √(fockDensity f a) := by
  rw [← norm_sq_weighted, Real.sqrt_sq (norm_nonneg _), weighted]

/-- `‖f - e^{iθ} κ_a‖² = 2 - 2 Re (e^{-iθ} f(a) e^{-π|a|²/2})`. -/
private lemma fockNorm_sub_kernel_sq (hf : MemFock f) (h1 : fockNorm f = 1) (a : ℂ) (θ : ℝ) :
    fockNorm (fun z ↦ f z - Complex.exp (θ * Complex.I) * fockKernel a z) ^ 2 =
      2 - 2 * (conj (Complex.exp (θ * Complex.I)) *
        (f a * (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ))).re := by
  have hk := (memFock_fockKernel a).1
  have hg := memFock_unimodular a θ
  have hc : toL2 hg = Complex.exp (θ * Complex.I) • toL2 hk := by
    rw [toL2, toL2, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z ↦ ?_)
    simp only [weighted, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← norm_toL2 (hf.sub hg), toL2_sub hf hg, @norm_sub_sq ℂ, hc, norm_smul,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_toL2, norm_toL2, (memFock_fockKernel a).2, h1,
    inner_smul_right]
  have h := inner_fockKernel hf a
  have h' : inner ℂ (toL2 hf) (toL2 hk) =
      conj (f a * (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ)) := by
    rw [← inner_conj_symm, h]
  rw [h']
  have : (Complex.exp (θ * Complex.I) * conj (f a * (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ))) =
      conj (conj (Complex.exp (θ * Complex.I)) *
        (f a * (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ))) := by
    simp only [map_mul, Complex.conj_conj]
  rw [this, RCLike.re_to_complex, Complex.conj_re]
  ring

/-- The best rotation at the point `a`. -/
private lemma exists_fockNorm_sub_kernel_sq (hf : MemFock f) (h1 : fockNorm f = 1) (a : ℂ) :
    ∃ θ : ℝ, fockNorm (fun z ↦ f z - Complex.exp (θ * Complex.I) * fockKernel a z) ^ 2 =
      2 - 2 * √(fockDensity f a) := by
  set w := f a * (Real.exp (-(Real.pi * ‖a‖ ^ 2 / 2)) : ℂ) with hw
  refine ⟨w.arg, ?_⟩
  rw [fockNorm_sub_kernel_sq hf h1, ← hw, ← norm_mul_exp_eq_sqrt, ← hw]
  congr 2
  conv_lhs => arg 1; arg 2; rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [mul_left_comm, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

/-- The distances to the kernels are bounded below. -/
private lemma bddBelow_dist (f : ℂ → ℂ) : BddBelow (range fun p : ℂ × ℝ ↦
    fockNorm fun z ↦ f z - Complex.exp (p.2 * Complex.I) * fockKernel p.1 z) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact fockNorm_nonneg _⟩

/-- The analogue of Lemma 3.1: `D(f)² = 2 (1 - sup |f(z)| e^{-π|z|²/2})`. -/
theorem MemFock.fockKernelDist_sq (hf : MemFock f) (h1 : fockNorm f = 1) :
    fockKernelDist f ^ 2 = 2 * (1 - √(⨆ z, fockDensity f z)) := by
  have hbdd := bddBelow_dist f
  have hle1 : ∀ z, fockDensity f z ≤ 1 := fun z ↦ by simpa [h1] using hf.fockDensity_le z
  have hbdd' : BddAbove (range (fockDensity f)) := ⟨1, by rintro _ ⟨z, rfl⟩; exact hle1 z⟩
  set S := ⨆ z, fockDensity f z
  have : √S ≤ 1 := Real.sqrt_le_one.2 (ciSup_le hle1)
  set D := fockKernelDist f
  have hD0 : 0 ≤ D := le_ciInf fun p ↦ fockNorm_nonneg _
  have hlow : √(2 - 2 * √S) ≤ D := by
    refine le_ciInf fun p ↦ ?_
    rw [Real.sqrt_le_left (fockNorm_nonneg _), fockNorm_sub_kernel_sq hf h1]
    have h := Complex.re_le_norm (conj (Complex.exp (p.2 * Complex.I)) *
      (f p.1 * (Real.exp (-(Real.pi * ‖p.1‖ ^ 2 / 2)) : ℂ)))
    rw [norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul_exp_eq_sqrt] at h
    have := Real.sqrt_le_sqrt (le_ciSup hbdd' p.1)
    linarith
  have hup : ∀ a, D ^ 2 ≤ 2 - 2 * √(fockDensity f a) := fun a ↦ by
    obtain ⟨θ, hθ⟩ := exists_fockNorm_sub_kernel_sq hf h1 a
    rw [← hθ]
    exact pow_le_pow_left₀ hD0 (ciInf_le hbdd (a, θ)) 2
  have hS2 : √S ≤ 1 - D ^ 2 / 2 := by
    have h0 : 0 ≤ 1 - D ^ 2 / 2 := by
      linarith [hup 0, Real.sqrt_nonneg (fockDensity f 0)]
    rw [Real.sqrt_le_left h0]
    refine ciSup_le fun a ↦ ?_
    rw [← Real.sqrt_le_left h0]
    linarith [hup a]
  rw [Real.sqrt_le_left hD0] at hlow
  linarith

/-- `|z|^k e^{-π|z|²/2} → 0` at infinity. -/
private lemma tendsto_pow_mul_exp_cocompact (k : ℕ) :
    Tendsto (fun z : ℂ ↦ ‖z‖ ^ k * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2))) (cocompact ℂ)
      (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-(Real.pi * r ^ 2 / 2))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      nlinarith [Real.two_le_pi, mul_nonneg (sub_nonneg.2 Real.two_le_pi) (sq_nonneg r)]
  exact h.comp tendsto_norm_cocompact_atTop

/-- `P e^{-π|z|²/2} → 0` at infinity. -/
private lemma tendsto_weighted_polynomial (P : ℂ[X]) :
    Tendsto (weighted fun z ↦ P.eval z) (cocompact ℂ) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
      ‖P.coeff k‖ * (‖z‖ ^ k * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)))) (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (P.natDegree + 1))
      fun k _ ↦ (tendsto_pow_mul_exp_cocompact k).const_mul ‖P.coeff k‖
  refine squeeze_zero_norm (fun z ↦ ?_) h
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    P.eval_eq_sum_range]
  simp only [← mul_assoc, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans_eq ?_) (Real.exp_pos _).le
  simp only [norm_mul, norm_pow]

/-- `|f| e^{-π|z|²/2} → 0` at infinity for `f ∈ ℱ²`, by the density of the polynomials. -/
private lemma tendsto_sqrt_fockDensity (hf : MemFock f) :
    Tendsto (fun z ↦ √(fockDensity f z)) (cocompact ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := hf.exists_polynomial (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_weighted_polynomial P) _ (half_pos hε)] with z hz
  rw [dist_zero_right] at hz ⊢
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← norm_mul_exp_eq_sqrt]
  change ‖weighted f z‖ < ε
  have h1 : ‖weighted (fun w ↦ f w - P.eval w) z‖ < ε / 2 := by
    refine lt_of_le_of_lt ?_ hP
    have h := (hf.sub (memFock_polynomial P)).fockDensity_le z
    rw [← norm_sq_weighted] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero (fockNorm_nonneg _) h
  have h2 : weighted f z =
      weighted (fun w ↦ f w - P.eval w) z + weighted (fun w ↦ P.eval w) z := by
    simp only [weighted]; ring
  rw [h2]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The density of `f ∈ ℱ²` attains its maximum. -/
private lemma exists_forall_fockDensity_le (hf : MemFock f) :
    ∃ a, ∀ z, fockDensity f z ≤ fockDensity f a := by
  have hc := continuous_fockDensity hf.differentiable.continuous
  have ht : Tendsto (fockDensity f) (cocompact ℂ) (𝓝 0) := by
    have := (tendsto_sqrt_fockDensity hf).pow 2
    simpa only [Real.sq_sqrt (fockDensity_nonneg f _), zero_pow two_ne_zero] using this
  by_cases h : ∀ z, fockDensity f z = 0
  · exact ⟨0, fun z ↦ by rw [h, h]⟩
  push Not at h
  obtain ⟨b, hb⟩ := h
  have hb0 : 0 < fockDensity f b := (fockDensity_nonneg f b).lt_of_ne' hb
  exact hc.exists_forall_ge' b ((ht.eventually_lt_const hb0).mono fun _ ↦ le_of_lt)

/-- The infimum in the definition of `D(f)` is a minimum. -/
theorem MemFock.exists_fockKernelDist_eq (hf : MemFock f) (h1 : fockNorm f = 1) :
    ∃ (a : ℂ) (θ : ℝ), fockKernelDist f =
      fockNorm fun z ↦ f z - Complex.exp (θ * Complex.I) * fockKernel a z := by
  obtain ⟨a, ha⟩ := exists_forall_fockDensity_le hf
  obtain ⟨θ, hθ⟩ := exists_fockNorm_sub_kernel_sq hf h1 a
  have hsup : ⨆ z, fockDensity f z = fockDensity f a :=
    le_antisymm (ciSup_le ha) (le_ciSup ⟨_, by rintro _ ⟨z, rfl⟩; exact ha z⟩ a)
  refine ⟨a, θ, (sq_eq_sq₀ (le_ciInf fun p ↦ fockNorm_nonneg _) (fockNorm_nonneg _)).1 ?_⟩
  rw [hθ, ← hsup]
  change fockKernelDist f ^ 2 = _
  rw [hf.fockKernelDist_sq h1]
  ring

/-- `D` is Lipschitz with constant `1`. -/
theorem abs_fockKernelDist_sub_le (hf : MemFock f) (hg : MemFock g) :
    |fockKernelDist f - fockKernelDist g| ≤ fockNorm fun z ↦ f z - g z := by
  have key : ∀ {u v : ℂ → ℂ}, MemFock u → MemFock v →
      fockKernelDist u - fockKernelDist v ≤ fockNorm fun z ↦ u z - v z := by
    intro u v hu hv
    rw [sub_le_comm]
    refine le_ciInf fun p ↦ ?_
    rw [sub_le_iff_le_add]
    refine (ciInf_le (bddBelow_dist u) p).trans ?_
    have hk := memFock_unimodular p.1 p.2
    have h := (le_abs_self _).trans (abs_fockNorm_sub_le (hu.sub hk) (hv.sub hk))
    simp only [sub_sub_sub_cancel_right] at h
    linarith
  have h := key hg hf
  have hs : (fockNorm fun z ↦ g z - f z) = fockNorm fun z ↦ f z - g z := by
    refine congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    simp only [fockDensity, norm_sub_rev]
  rw [hs] at h
  exact abs_sub_le_iff.2 ⟨key hf hg, h⟩

/-- `C_{Ω*}(1) = 1 - e^{-ℓ}`. -/
theorem fockConcentration_planeDisc_one {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    fockConcentration (planeDisc ℓ) (fun _ ↦ 1) = 1 - Real.exp (-ℓ) := by
  have hf (z : ℂ) : HasSum (fun j ↦ (Pi.single 0 1 : ℕ → ℂ) j * z ^ j) 1 := by
    have h := hasSum_single (f := fun j ↦ (Pi.single 0 1 : ℕ → ℂ) j * z ^ j) 0
      fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul]
    rwa [Pi.single_eq_same, pow_zero, mul_one] at h
  have h := MZFock.setLIntegral_fockDisc_of_hasSum hf hℓ
  have hγ : MZFock.lowerGamma 0 ℓ = 1 - Real.exp (-ℓ) := by
    simp only [MZFock.lowerGamma, pow_zero, one_mul]
    rw [intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp, neg_zero, Real.exp_zero]
  rw [tsum_eq_single 0 fun j hj ↦ by simp [Pi.single_eq_of_ne hj], Pi.single_eq_same, eNorm_one,
    one_pow, one_mul, pow_zero, div_one, hγ] at h
  have hint : ∫ z in planeDisc ℓ, fockDensity (fun _ ↦ 1) z = 1 - Real.exp (-ℓ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fockDensity_nonneg _))
      (continuous_fockDensity continuous_const).aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (show 0 ≤ 1 - Real.exp (-ℓ) by
        simpa using hℓ), ← h]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    simp [fockDensity]
  rw [fockConcentration, fockNorm_one, one_pow, div_one, hint]

end ConcStab
