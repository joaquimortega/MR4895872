/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Basic
public import ConcStab.Isoperimetry.Sphere
public import ConcStab.Rigidity.Sard

/-!
# Equality in the Cauchy–Schwarz inequality on the level sets

If `μ = μ₀` on `(t₁, t₂)` and `deg P < N`, then `|∇v|² = g(v)²` in `{t₁ < u < t₂}`, where
`v = (log u) / 2`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold Polynomial AnalysisToolkit
  Monotonicity
open scoped ContDiff ComplexConjugate ENNReal Topology Manifold

namespace ConcStab

variable {N : ℕ} {P : ℂ[X]}

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### The density -/

/-- `u ≤ C / (1 + |z|²)` if `deg P < N`. -/
theorem exists_density_le_div (hP : P.natDegree < N) :
    ∃ C : ℝ, ∀ z, density N P z ≤ C / (1 + ‖z‖ ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨(∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖) ^ 2, fun z ↦ ?_⟩
  have hA1 : 1 ≤ √(1 + ‖z‖ ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hzA : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have h1 : ‖P.eval z‖ ≤ (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖) * √(1 + ‖z‖ ^ 2) ^ n := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Nat.lt_succ_iff.1 hP)),
      Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k hk ↦ ?_
    rw [norm_mul, norm_pow]
    gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) hzA k).trans
      (pow_le_pow_right₀ hA1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have h2 : ‖P.eval z‖ ^ 2 ≤
      (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖) ^ 2 * (1 + ‖z‖ ^ 2) ^ n := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt (by positivity)]
  rw [density, div_le_div_iff₀ (by positivity) (by positivity), pow_succ (1 + ‖z‖ ^ 2) n,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- If `deg P < N`, then `u` tends to `0` at infinity. -/
theorem tendsto_density_cocompact (hP : P.natDegree < N) :
    Tendsto (density N P) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_density_le_div hP
  have h : Tendsto (fun z : ℂ ↦ C / (1 + ‖z‖ ^ 2)) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop))
  exact squeeze_zero (fun z ↦ by unfold density; positivity) hC h

/-- The function `v = (log u) / 2` on the sphere. -/
noncomputable def halfLogSphere (N : ℕ) (P : ℂ[X]) : S² → ℝ :=
  liftAmbient (halfLogSq ![P]) ((N : ℝ) / 2) ∘ (↑)

/-- The function `v = (log u) / 2` in the plane. -/
noncomputable def halfLog (N : ℕ) (P : ℂ[X]) (z : ℂ) : ℝ :=
  halfLogSq ![P] z - (N : ℝ) / 2 * Real.log (1 + ‖z‖ ^ 2)

/-- The domain of `v` on the sphere: off the pole and the zeros. -/
def domainSphere (P : ℂ[X]) : Set S² := {x | x.val 2 ≠ 1 ∧ P.eval (stereoSphere x) ≠ 0}

/-- `|∇v|`, as a function on `{v ∈ I}`, if `μ = μ₀`. -/
noncomputable def modelGrad (N : ℕ) (τ : ℝ) : ℝ :=
  (N : ℝ) / 2 * √(Real.exp (-(2 * τ / N)) - 1)

private lemma famSq_single (P : ℂ[X]) (z : ℂ) : famSq ![P] z = ‖P.eval z‖ ^ 2 := by
  simp [famSq]

private lemma famSq_single_ne_zero {z : ℂ} (hz : P.eval z ≠ 0) : famSq ![P] z ≠ 0 := by
  rw [famSq_single]
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hz)

/-- `u = e^(2v)` where `P ≠ 0`. -/
theorem density_eq_exp_halfLog {z : ℂ} (hz : P.eval z ≠ 0) :
    density N P z = Real.exp (2 * halfLog N P z) := by
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : 0 < ‖P.eval z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz) 2
  rw [halfLog, halfLogSq, famSq_single, show 2 * (Real.log (‖eval z P‖ ^ 2) / 2 -
      (N : ℝ) / 2 * Real.log (1 + ‖z‖ ^ 2)) =
      Real.log (‖eval z P‖ ^ 2) - N * Real.log (1 + ‖z‖ ^ 2) by ring,
    Real.exp_sub, Real.exp_log h2, Real.exp_natCast_mul, Real.exp_log h1, density]

private lemma halfLogSphere_eq {x : S²} (hx : x.val 2 ≠ 1) :
    halfLogSphere N P x = halfLog N P (stereoSphere x) :=
  liftAmbient_coe _ _ _ (sub_ne_zero.2 (Ne.symm hx))

/-- `v` is of class `C^∞` where `P ≠ 0`. -/
theorem contDiffAt_halfLog {z : ℂ} (hz : P.eval z ≠ 0) {n : ℕ∞} :
    ContDiffAt ℝ n (halfLog N P) z := by
  refine (contDiffAt_halfLogSq _ (famSq_single_ne_zero hz)).sub (contDiffAt_const.mul ?_)
  exact ((contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).log (by positivity))

/-! ### `v` on the sphere -/

private lemma continuous_densitySphere (hP : P.natDegree < N) :
    Continuous fun x : S² ↦ if x.val 2 = 1 then 0 else density N P (stereoSphere x) := by
  have hc : Continuous fun x : S² ↦ x.val 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtypeVal
  have hd : Continuous (density N P) := continuous_density N P
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.val 2 = 1
  swap
  · have hne : ∀ᶠ y : S² in 𝓝 x, y.val 2 ≠ 1 := hc.continuousAt.eventually_ne hx
    refine (hd.continuousAt.comp (continuousAt_stereoSphere hx)).congr
      (hne.mono fun y hy ↦ ?_)
    simp only [hy, ite_false, Function.comp_apply]
  obtain ⟨C, hC⟩ := exists_density_le_div hP
  have h0 : Tendsto (fun y : S² ↦ C * ((1 - y.val 2) / 2)) (𝓝 x) (𝓝 0) := by
    have := ((((continuous_const (y := (1 : ℝ))).sub hc).div_const 2).const_mul C).tendsto x
    simpa [hx] using this
  rw [ContinuousAt, ite_eq_left hx]
  refine squeeze_zero (fun y ↦ ?_) (fun y ↦ ?_) h0
  · split_ifs
    · exact le_rfl
    · unfold density
      positivity
  · split_ifs with hy
    · rw [hy]
      simp
    · have hy' : 1 - y.val 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
      refine (hC _).trans_eq ?_
      rw [one_add_norm_sq_stereoSphere y hy', div_div_eq_mul_div, mul_div_assoc]

/-- The superlevel sets of `v` are those of `u`. -/
private lemma setOf_le_halfLogSphere (t : ℝ) :
    {x ∈ domainSphere P | t ≤ halfLogSphere N P x} =
      {x | Real.exp (2 * t) ≤ if x.val 2 = 1 then 0 else density N P (stereoSphere x)} := by
  ext x
  simp only [mem_ofPred_eq, domainSphere]
  constructor
  · rintro ⟨⟨hx, hz⟩, ht⟩
    rw [ite_eq_right hx, density_eq_exp_halfLog hz, Real.exp_le_exp, ← halfLogSphere_eq hx]
    linarith
  · intro h
    have hx : x.val 2 ≠ 1 := fun hx ↦ by
      rw [ite_eq_left hx] at h
      exact (Real.exp_pos _).not_ge h
    rw [ite_eq_right hx] at h
    have hz : P.eval (stereoSphere x) ≠ 0 := fun hz ↦ by
      rw [density, hz, norm_zero, zero_pow two_ne_zero, zero_div] at h
      exact (Real.exp_pos _).not_ge h
    rw [density_eq_exp_halfLog hz, Real.exp_le_exp, ← halfLogSphere_eq hx] at h
    exact ⟨⟨hx, hz⟩, by linarith⟩

/-- The domain of `v` is open. -/
private lemma isOpen_domainSphere (hP : P.natDegree < N) : IsOpen (domainSphere P) := by
  have : domainSphere P =
      {x : S² | 0 < if x.val 2 = 1 then 0 else density N P (stereoSphere x)} := by
    ext x
    simp only [domainSphere, mem_ofPred_eq]
    split_ifs with hx
    · simp [hx]
    · refine ⟨fun h ↦ ?_, fun h ↦ ⟨hx, fun hz ↦ ?_⟩⟩
      · rw [density_eq_exp_halfLog h.2]
        exact Real.exp_pos _
      · rw [density, hz, norm_zero, zero_pow two_ne_zero, zero_div] at h
        exact h.false
  rw [this]
  exact isOpen_lt continuous_const (continuous_densitySphere hP)

/-- `v` is smooth on its domain. -/
private lemma contMDiffOn_halfLogSphere :
    ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (halfLogSphere N P) (domainSphere P) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro x hx
  have hG : ContDiffAt ℝ ∞ (halfLogSq ![P]) (stereoCoord x) := by
    rw [stereoCoord_eq_stereoSphere]
    exact contDiffAt_halfLogSq _ (famSq_single_ne_zero hx.2)
  have h1 : ContDiffAt ℝ ∞ (liftAmbient (halfLogSq ![P]) ((N : ℝ) / 2)) x := by
    have hD : ‖(x : ℝ³)‖ - (x : ℝ³) 2 ≠ 0 := by
      rw [norm_eq_of_mem_sphere x]
      exact sub_ne_zero.2 (Ne.symm hx.1)
    have hx0 : (x : ℝ³) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : ℝ³ ↦ y i) x := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    have hn : ContDiffAt ℝ ∞ (fun y : ℝ³ ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
    have hDc : ContDiffAt ℝ ∞ (fun y : ℝ³ ↦ ‖y‖ - y 2) x := hn.sub (hc 2)
    have hofReal : ∀ g : ℝ³ → ℝ, ContDiffAt ℝ ∞ g x →
        ContDiffAt ℝ ∞ (fun y ↦ (g y : ℂ)) x :=
      fun g hg ↦ Complex.ofRealCLM.contDiff.contDiffAt.comp _ hg
    have hw : ContDiffAt ℝ ∞ stereoCoord x := by
      unfold stereoCoord
      simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
      exact ((hofReal _ (hc 0)).add ((hofReal _ (hc 1)).mul contDiffAt_const)).mul
        (hofReal _ (hDc.inv hD))
    unfold liftAmbient
    exact (hG.comp _ hw).add
      (contDiffAt_const.mul (((hDc.log hD).sub (hn.log (norm_ne_zero_iff.2 hx0))).sub
        contDiffAt_const))
  exact (h1.contMDiffAt.comp x (contMDiff_coe_sphere (m := ∞) x)).contMDiffWithinAt

/-- `Δv = -N/2`. -/
private lemma laplacian_halfLogSphere {x : S²} (hx : x ∈ domainSphere P) :
    laplacian (𝓡 2) (halfLogSphere N P) x = -((N : ℝ) / 2) := by
  have hz : famSq ![P] (stereoCoord x) ≠ 0 := by
    rw [stereoCoord_eq_stereoSphere]
    exact famSq_single_ne_zero hx.2
  obtain ⟨κ, -, h⟩ := laplaceBeltrami_liftAmbient ((N : ℝ) / 2) x
    (sub_ne_zero.2 (Ne.symm hx.1)) (contDiffAt_halfLogSq ![P] (n := 2) hz)
  have h0 : fderiv ℝ (fderiv ℝ (halfLogSq ![P])) (stereoCoord x) 1 1 +
      fderiv ℝ (fderiv ℝ (halfLogSq ![P])) (stereoCoord x) Complex.I Complex.I = 0 := by
    rw [laplacian_halfLogSq _ hz, famSq_single]
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one]
    rw [norm_mul, RCLike.norm_conj]
    ring
  rw [laplacian_eq_laplaceBeltrami]
  exact h.trans (by rw [h0, mul_zero, zero_sub])

/-- The assumptions of the comparison theorem for `v`. -/
private lemma isSuperlevelAdmissible_halfLogSphere (hP : P.natDegree < N) :
    IsSuperlevelAdmissible (𝓡 2) (halfLogSphere N P) (domainSphere P) ⊥ ((N : ℝ) / 2) := by
  refine ⟨isOpen_domainSphere hP,
    contMDiffOn_halfLogSphere.of_le (WithTop.coe_le_coe.2 le_top), fun t _ ↦ ?_,
    fun x hx _ ↦ (laplacian_halfLogSphere hx).ge⟩
  rw [setOf_le_halfLogSphere]
  exact (isClosed_le continuous_const (continuous_densitySphere hP)).isCompact

private lemma measurable_halfLog (N : ℕ) (P : ℂ[X]) : Measurable (halfLog N P) := by
  have h : Measurable (famSq ![P]) := (contDiff_famSq ![P] (n := 0)).continuous.measurable
  exact ((Real.measurable_log.comp h).div_const 2).sub (by fun_prop)

private lemma measurable_halfLogSphere (N : ℕ) (P : ℂ[X]) :
    Measurable (halfLogSphere N P) := by
  have h : Measurable (famSq ![P]) := (contDiff_famSq ![P] (n := 0)).continuous.measurable
  have hG : Measurable (halfLogSq ![P]) := (Real.measurable_log.comp h).div_const 2
  have hx : Measurable fun x : S² ↦ (x : ℝ³) := measurable_subtypeVal
  have h2 : Measurable fun x : S² ↦ (x : ℝ³) 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable.comp hx
  have hw : Measurable fun x : S² ↦ stereoCoord x := by
    simp only [stereoCoord_eq_stereoSphere]
    exact measurable_stereoSphere
  exact (hG.comp hw).add (measurable_const.mul
    (((Real.measurable_log.comp (hx.norm.sub h2)).sub
      (Real.measurable_log.comp hx.norm)).sub measurable_const))

/-- The gradient of `v`. -/
private lemma norm_mgradient_halfLogSphere_sq {x : S²} (hx : x ∈ domainSphere P) :
    ‖mgradient (𝓡 2) (halfLogSphere N P) x‖ ^ 2 =
      (1 + ‖stereoSphere x‖ ^ 2) ^ 2 / 4 *
        (fderiv ℝ (halfLog N P) (stereoSphere x) 1 ^ 2 +
          fderiv ℝ (halfLog N P) (stereoSphere x) Complex.I ^ 2) :=
  norm_mgradient_liftAmbient_sq _ x (sub_ne_zero.2 (Ne.symm hx.1))
    (contDiffAt_halfLogSq _ (famSq_single_ne_zero hx.2))

/-! ### The Laplacian in the plane -/

private lemma fderiv_halfLogSq {k : ℕ} (R : Fin k → ℂ[X]) {z : ℂ} (hz : famSq R z ≠ 0)
    (a : ℂ) : fderiv ℝ (halfLogSq R) z a =
      (∑ j, (conj ((R j).eval z) * ((R j).derivative.eval z * a)).re) / famSq R z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ halfLogSq R (z + t • a))
      (fderiv ℝ (halfLogSq R) z a) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := halfLogSq R) (0 : ℝ) ?_
      (hasDerivAt_add_smul_line z a 0)
    simpa using ((contDiffAt_halfLogSq R (n := 1) hz).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((hasDerivAt_famSq_line R z a 0).log (by simpa using hz)).div_const 2
  refine (h1.unique h2).trans ?_
  simp only [zero_smul, add_zero]
  ring

private lemma famSq_one_X (z : ℂ) : famSq ![1, X] z = 1 + ‖z‖ ^ 2 := by
  simp [famSq, Fin.sum_univ_two]

private lemma halfLog_eq_sub :
    halfLog N P = halfLogSq ![P] - (N : ℝ) • halfLogSq ![1, X] := by
  funext z
  simp only [halfLog, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, halfLogSq, famSq_one_X]
  ring

private lemma famSq_one_X_ne_zero (z : ℂ) : famSq ![1, X] z ≠ 0 := by
  rw [famSq_one_X]
  positivity

/-- `Δ V = -2N / (1 + |z|²)²`, in particular it does not vanish if `N ≠ 0`. -/
private lemma laplacian_halfLog_ne_zero (hN : N ≠ 0) {z : ℂ} (hz : P.eval z ≠ 0) :
    fderiv ℝ (fderiv ℝ (halfLog N P)) z 1 1 +
      fderiv ℝ (fderiv ℝ (halfLog N P)) z Complex.I Complex.I ≠ 0 := by
  set f := halfLogSq ![P] with hf
  set g := halfLogSq ![1, X] with hg
  have hf2 : ContDiffAt ℝ 2 f z := contDiffAt_halfLogSq _ (famSq_single_ne_zero hz)
  have hg2 : ContDiffAt ℝ 2 g z := contDiffAt_halfLogSq _ (famSq_one_X_ne_zero z)
  have he : fderiv ℝ (halfLog N P) =ᶠ[𝓝 z] fderiv ℝ f - (N : ℝ) • fderiv ℝ g := by
    filter_upwards [hf2.eventually (by simp), hg2.eventually (by simp)] with w h1 h2
    have d1 := (h1.differentiableAt (by simp)).hasFDerivAt
    have d2 := (h2.differentiableAt (by simp)).hasFDerivAt
    rw [halfLog_eq_sub]
    exact (d1.sub (d2.const_smul (N : ℝ))).fderiv
  have d1 := ((hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have d2 := ((hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [he.fderiv_eq, (d1.sub (d2.const_smul (N : ℝ))).fderiv]
  have h1 : fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I = 0 := by
    rw [hf, laplacian_halfLogSq _ (famSq_single_ne_zero hz), famSq_single]
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one]
    rw [norm_mul, RCLike.norm_conj]
    ring
  have h2 : fderiv ℝ (fderiv ℝ g) z 1 1 + fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I =
      2 / (1 + ‖z‖ ^ 2) ^ 2 := by
    rw [hg, laplacian_halfLogSq _ (famSq_one_X_ne_zero z), famSq_one_X]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, derivative_one, derivative_X, eval_zero, eval_one, eval_X,
      norm_zero, norm_one, mul_zero, zero_add, mul_one, one_pow, RCLike.norm_conj, ne_eq,
      two_ne_zero, not_false_eq_true, zero_pow, one_mul]
    congr 1
    ring
  simp only [sub_apply, smul_apply, smul_eq_mul]
  have h3 : (0 : ℝ) < N * (2 / (1 + ‖z‖ ^ 2) ^ 2) := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    positivity
  intro h
  have : (N : ℝ) * (2 / (1 + ‖z‖ ^ 2) ^ 2) = 0 := by
    linear_combination h1 - (N : ℝ) * h2 - h
  exact h3.ne' this

/-- `|∇V| = |P'/P - N z̄ / (1 + |z|²)|`. -/
private lemma sq_fderiv_halfLog {z : ℂ} (hz : P.eval z ≠ 0) :
    (1 + ‖z‖ ^ 2) ^ 2 / 4 * (fderiv ℝ (halfLog N P) z 1 ^ 2 +
        fderiv ℝ (halfLog N P) z Complex.I ^ 2) =
      ‖(1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z‖ ^ 2 / 4 := by
  have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  set Q : ℂ := (1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z with hQ
  have key : ∀ a, fderiv ℝ (halfLog N P) z a = (Q * a).re / (1 + ‖z‖ ^ 2) := by
    intro a
    have d1 := ((contDiffAt_halfLogSq ![P] (n := 1)
      (famSq_single_ne_zero hz)).differentiableAt one_ne_zero).hasFDerivAt
    have d2 := ((contDiffAt_halfLogSq ![1, X] (n := 1)
      (famSq_one_X_ne_zero z)).differentiableAt one_ne_zero).hasFDerivAt
    rw [halfLog_eq_sub, (d1.sub (d2.const_smul (N : ℝ))).fderiv, sub_apply, smul_apply,
      fderiv_halfLogSq _ (famSq_single_ne_zero hz),
      fderiv_halfLogSq _ (famSq_one_X_ne_zero z), famSq_single, famSq_one_X]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, derivative_one, derivative_X, eval_zero, eval_one, eval_X,
      zero_mul, mul_zero, Complex.zero_re, zero_add, one_mul, smul_eq_mul]
    have e : (conj (P.eval z) * (P.derivative.eval z * a)).re / ‖P.eval z‖ ^ 2 =
        (P.derivative.eval z / P.eval z * a).re := by
      rw [← Complex.normSq_eq_norm_sq, div_eq_mul_inv (P.derivative.eval z), Complex.inv_def,
        show P.derivative.eval z * (conj (P.eval z) * ((Complex.normSq (P.eval z))⁻¹ : ℝ)) * a =
          conj (P.eval z) * (P.derivative.eval z * a) *
            ((Complex.normSq (P.eval z))⁻¹ : ℝ) by ring,
        Complex.re_mul_ofReal, ← div_eq_mul_inv]
    rw [e, hQ, sub_mul, Complex.sub_re, mul_assoc, Complex.re_ofReal_mul,
      mul_assoc (N : ℂ), ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    field_simp
  rw [key, key, mul_one, Complex.mul_I_re, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-! ### The distribution function of `v` -/

/-- The area of `{v ≥ τ}`, if `μ = μ₀`. -/
private noncomputable def modelVolume (N : ℕ) (τ : ℝ) : ℝ :=
  4 * Real.pi * (1 - Real.exp (2 * τ / N))

/-- The interval `((log t₁) / 2, (log t₂) / 2)` of the values of `v`. -/
private noncomputable def logInterval (t₁ t₂ : ℝ) : Set ℝ :=
  Ioo (Real.log t₁ / 2) (Real.log t₂ / 2)

variable {t₁ t₂ : ℝ}

private lemma exp_mem_Ioo (h0 : 0 < t₁) (h12 : t₁ < t₂) {τ : ℝ} (hτ : τ ∈ logInterval t₁ t₂) :
    Real.exp (2 * τ) ∈ Ioo t₁ t₂ := by
  obtain ⟨h1, h2⟩ := hτ
  exact ⟨(Real.log_lt_iff_lt_exp h0).1 (by linarith),
    (Real.lt_log_iff_exp_lt (h0.trans h12)).1 (by linarith)⟩

variable (h0 : 0 < t₁) (h12 : t₁ < t₂)
  (heq : ∀ t ∈ Ioo t₁ t₂, superlevel N P t = modelSuperlevel N t)

include h0 h12 heq

omit h0 in
private lemma le_one_of_superlevel_eq (hN : N ≠ 0) : t₂ ≤ 1 := by
  by_contra h
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt h12 (not_le.1 h))
  have ht : t ∈ Ioo t₁ t₂ := ⟨(le_max_left _ _).trans_lt ht1, ht2⟩
  have h1 : (1 : ℝ) < t := (le_max_right _ _).trans_lt ht1
  have h2 : 0 ≤ superlevel N P t := measureReal_nonneg
  rw [heq t ht, modelSuperlevel] at h2
  have : (1 : ℝ) < t ^ (1 / (N : ℝ)) := Real.one_lt_rpow h1
    (one_div_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN))
  linarith

omit h12 in
/-- `m{u ≥ t} = μ₀(t)`: the limit of `μ` from the left. -/
private lemma measureReal_le_density {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    chordalMeasure.real {z | t ≤ density N P z} = modelSuperlevel N t := by
  set s : ℕ → ℝ := fun n ↦ t - (t - t₁) / (n + 2) with hs
  have hd : ∀ n : ℕ, 0 < (t - t₁) / (n + 2) := fun n ↦ div_pos (sub_pos.2 ht.1) (by positivity)
  have hsI : ∀ n, s n ∈ Ioo t₁ t₂ := fun n ↦ by
    have : (t - t₁) / (n + 2) < t - t₁ := div_lt_self (sub_pos.2 ht.1)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact ⟨by simp only [hs]; linarith, by simp only [hs]; linarith [hd n, ht.2]⟩
  have hst : Tendsto s atTop (𝓝 t) := by
    have : Tendsto (fun n : ℕ ↦ (t - t₁) / (n + 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using this.const_sub t
  have hsm : Monotone s := fun m n h ↦ by
    simp only [hs]
    gcongr
    exact (sub_pos.2 ht.1).le
  have hI : ⋂ n, {z | s n < density N P z} = {z | t ≤ density N P z} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_tendsto' hst fun n ↦ (h n).le, fun h n ↦ ?_⟩
    have := hd n
    simp only [hs]
    linarith
  have ha : Antitone fun n ↦ {z | s n < density N P z} := fun m n h z (hz : s n < _) ↦
    (hsm h).trans_lt hz
  have hμ := tendsto_measure_iInter_atTop (μ := chordalMeasure)
    (fun n ↦ (measurableSet_lt measurable_const
      (continuous_density N P).measurable).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [hI] at hμ
  have h1 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hμ
  have h2 : Tendsto (fun n ↦ modelSuperlevel N (s n)) atTop (𝓝 (modelSuperlevel N t)) :=
    (hst.rpow_const (Or.inl (h0.trans ht.1).ne')).const_sub 1
  exact tendsto_nhds_unique (h1.congr fun n ↦ heq _ (hsI n)) h2

/-- The distribution function of `v` is `4π (1 - e^(2τ/N))`. -/
private lemma superlevelVolume_halfLogSphere {τ : ℝ} (hτ : τ ∈ logInterval t₁ t₂) :
    superlevelVolume (𝓡 2) (halfLogSphere N P) (domainSphere P) τ = modelVolume N τ := by
  have ht := exp_mem_Ioo h0 h12 hτ
  have hA : MeasurableSet {z | Real.exp (2 * τ) ≤ density N P z} :=
    measurableSet_le measurable_const (continuous_density N P).measurable
  have hn : NullSingletonClass chordalMeasure := by
    unfold chordalMeasure
    exact nullSingletonClass_withDensity _
  have h00 : volumeMeasure (𝓡 2) S² (stereoSphere ⁻¹' {0}) = 0 := by
    rw [volumeMeasure_preimage_stereoSphere (measurableSet_singleton _), measure_singleton,
      mul_zero]
  have e : volumeMeasure (𝓡 2) S² {x ∈ domainSphere P | τ ≤ halfLogSphere N P x} =
      volumeMeasure (𝓡 2) S² (stereoSphere ⁻¹' {z | Real.exp (2 * τ) ≤ density N P z}) := by
    rw [setOf_le_halfLogSphere]
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h00] with x hx
    have h2 : x.val 2 ≠ 1 := fun h ↦ hx (by simp [stereoSphere, h])
    change (Real.exp (2 * τ) ≤ if x.val 2 = 1 then 0 else density N P (stereoSphere x)) ↔
      Real.exp (2 * τ) ≤ density N P (stereoSphere x)
    rw [ite_eq_right h2]
  rw [superlevelVolume, e, volumeMeasure_preimage_stereoSphere hA, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, measureReal_le_density h0 heq ht,
    modelSuperlevel, modelVolume, ← Real.exp_mul, mul_one_div]

/-! ### The level sets of `v` -/

omit h0 h12 heq in
/-- The critical values of `v` are a null set. -/
private lemma volume_criticalValues (hN : N ≠ 0) :
    volume (halfLogSphere N P '' {x ∈ domainSphere P |
      mgradient (𝓡 2) (halfLogSphere N P) x = 0}) = 0 := by
  have hW : IsOpen {z : ℂ | P.eval z ≠ 0} := isOpen_ne_fun P.continuous continuous_const
  have hV : ContDiffOn ℝ 2 (halfLog N P) {z : ℂ | P.eval z ≠ 0} := fun z hz ↦
    (contDiffAt_halfLog hz (n := 2)).contDiffWithinAt
  refine measure_mono_null ?_ (volume_image_critical_eq_zero hW hV
    fun z hz _ ↦ laplacian_halfLog_ne_zero hN hz)
  rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
  refine ⟨stereoSphere x, ⟨hx.2, ?_⟩, (halfLogSphere_eq hx.1).symm⟩
  have h1 := norm_mgradient_halfLogSphere_sq (N := N) hx
  have h2 : ‖mgradient (𝓡 2) (halfLogSphere N P) x‖ = 0 := by rw [h, norm_zero]
  rw [h2, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h1
  have h3 := h1.resolve_left (by positivity)
  obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h3
  rw [sq_eq_zero_iff] at h4 h5
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have e : a = a.re • (1 : ℂ) + a.im • Complex.I := by simp [Complex.real_smul]
  rw [e, map_add, map_smul, map_smul, h4, h5]
  simp

private lemma modelVolume_mem (hN : N ≠ 0) {τ : ℝ} (hτ : τ ∈ logInterval t₁ t₂) :
    0 < Real.exp (2 * τ / N) ∧ Real.exp (2 * τ / N) < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos ?_
    (by exact_mod_cast Nat.pos_of_ne_zero hN))⟩
  have h1 := le_one_of_superlevel_eq h12 heq hN
  have h2 : Real.log t₂ ≤ 0 := Real.log_nonpos (h0.trans h12).le h1
  linarith [hτ.2]

/-- **Step (i), Green**: `∫_{v = r} |∇v| ≤ (N/2) V(r)`. -/
private lemma ae_levelGrad_halfLogSphere (hP : P.natDegree < N) :
    ∀ᵐ r : ℝ, r ∈ logInterval t₁ t₂ →
      levelGrad (𝓡 2) (halfLogSphere N P) (domainSphere P) r ≤
        ENNReal.ofReal ((N : ℝ) / 2 * modelVolume N r) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hP).ne'
  have hc : (0 : ℝ) < N / 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    positivity
  have hu := isSuperlevelAdmissible_halfLogSphere hP
  have key : ∀ q : ℚ, ∀ᵐ r : ℝ, (q : ℝ) ∈ logInterval t₁ t₂ → (q : ℝ) < r →
      levelGrad (𝓡 2) (halfLogSphere N P) (domainSphere P) r ≤
        ENNReal.ofReal ((N : ℝ) / 2 * modelVolume N q) := by
    intro q
    by_cases hq : (q : ℝ) ∈ logInterval t₁ t₂
    swap
    · exact Eventually.of_forall fun r h ↦ (hq h).elim
    filter_upwards [ae_levelGrad_le_of_lt hu hc (EReal.bot_lt_coe (q : ℝ))] with r hr _ h
    refine (hr h).trans_eq ?_
    rw [ENNReal.ofReal_mul hc.le, ← superlevelVolume_halfLogSphere h0 h12 heq hq,
      superlevelVolume,
      ENNReal.ofReal_toReal (hu.isCompact _ (EReal.bot_lt_coe _)).measure_lt_top.ne,
      volumeMeasure_eq_riemannianVolume]
  filter_upwards [ae_all_iff.2 key] with r hr hrI
  have hex : ∀ n : ℕ, ∃ q : ℚ, max (Real.log t₁ / 2) (r - 1 / (n + 1)) < q ∧ (q : ℝ) < r := by
    intro n
    refine exists_rat_btwn (max_lt hrI.1 (sub_lt_self _ (by positivity)))
  choose q hq1 hq2 using hex
  have hlim : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n ↦ ((le_max_right _ _).trans_lt (hq1 n)).le) fun n ↦ (hq2 n).le
  have hcont : Continuous fun τ ↦ ENNReal.ofReal ((N : ℝ) / 2 * modelVolume N τ) :=
    ENNReal.continuous_ofReal.comp (by unfold modelVolume; fun_prop)
  refine ge_of_tendsto' ((hcont.tendsto r).comp hlim) fun n ↦ ?_
  exact hr (q n) ⟨(le_max_left _ _).trans_lt (hq1 n), (hq2 n).trans hrI.2⟩ (hq2 n)

/-- **Step (ii), isoperimetry**: `ℋ¹({v = τ})² ≥ H(V(τ))` at a regular value `τ`. -/
private lemma sqrt_le_measure_level (hP : P.natDegree < N) {τ : ℝ} (hτ : τ ∈ logInterval t₁ t₂)
    (hreg : ∀ x ∈ domainSphere P, halfLogSphere N P x = τ →
      mgradient (𝓡 2) (halfLogSphere N P) x ≠ 0) :
    ENNReal.ofReal (√(4 * Real.pi * modelVolume N τ - modelVolume N τ ^ 2)) ≤
      hypersurfaceMeasure (𝓡 2) S²
        (regularSet (𝓡 2) (halfLogSphere N P) (domainSphere P) ∩ halfLogSphere N P ⁻¹' {τ}) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hP).ne'
  have hu := isSuperlevelAdmissible_halfLogSphere hP
  set v := halfLogSphere N P
  set U := domainSphere P
  have hcpt := hu.isCompact τ (EReal.bot_lt_coe _)
  obtain ⟨hA, hAc, hAs, hAf⟩ := hasSmoothBoundary_superlevel hu.isOpen
    contMDiffOn_halfLogSphere hcpt fun x hx hxτ h ↦
      hreg x hx hxτ (mgradient_eq_zero_iff.2 h)
  set A := {x ∈ U | τ < v x}
  have hAle : volumeMeasure (𝓡 2) S² A ≤ volumeMeasure (𝓡 2) S² {x ∈ U | τ ≤ v x} :=
    measure_mono fun x hx ↦ ⟨hx.1, hx.2.le⟩
  have hAt := ne_top_of_le_ne_top hcpt.measure_lt_top.ne hAle
  have hvol : (volumeMeasure (𝓡 2) S² A).toReal = modelVolume N τ := by
    refine le_antisymm ?_ ?_
    · rw [← superlevelVolume_halfLogSphere h0 h12 heq hτ]
      exact ENNReal.toReal_mono hcpt.measure_lt_top.ne hAle
    have hc : Continuous (modelVolume N) := by unfold modelVolume; fun_prop
    refine le_of_tendsto (hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi τ))) ?_
    filter_upwards [Ioo_mem_nhdsGT hτ.2] with s hs
    rw [← superlevelVolume_halfLogSphere h0 h12 heq ⟨hτ.1.trans hs.1, hs.2⟩]
    exact ENNReal.toReal_mono hAt (measure_mono fun x hx ↦ ⟨hx.1, hs.1.trans_le hx.2⟩)
  have hm := modelVolume_mem h0 h12 heq hN hτ
  have hmass : (volumeMeasure (𝓡 2) S² A).toReal ∈
      massInterval (volumeMeasure (𝓡 2) S² univ) := by
    have h4 : 0 < 4 * Real.pi := by positivity
    rw [hvol, volumeMeasure_sphere_univ]
    refine ⟨mul_pos h4 (sub_pos.2 hm.2), ?_⟩
    rw [ENNReal.ofReal_lt_ofReal_iff h4]
    exact mul_lt_of_lt_one_right h4 (by linarith [hm.1])
  have h1 := isoperimetricInequality_sphere_roundMetric.le_sq A hA hAc hAs hmass
  rw [hvol] at h1
  have hsub : frontier A ⊆ regularSet (𝓡 2) v U ∩ v ⁻¹' {τ} := fun x hx ↦
    ⟨⟨(hAf hx).1, hreg x (hAf hx).1 (hAf hx).2⟩, (hAf hx).2⟩
  have h2 := h1.trans (pow_le_pow_left (measure_mono (μ := hypersurfaceMeasure (𝓡 2) S²) hsub) 2)
  have h3 : 0 ≤ 4 * Real.pi * modelVolume N τ - modelVolume N τ ^ 2 := by
    have h5 := hmass.1
    have h6 := hmass.2
    rw [hvol] at h5 h6
    rw [volumeMeasure_sphere_univ, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h6
    nlinarith
  rw [← Real.sq_sqrt h3, ENNReal.ofReal_pow (Real.sqrt_nonneg _)] at h2
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

/-- **Step (iii)**: the law of `v` on `{v ∈ [a, b)}`. -/
private lemma setLIntegral_comp_halfLogSphere (hP : P.natDegree < N) {a b : ℝ}
    (ha : a ∈ logInterval t₁ t₂) (hb : b ∈ logInterval t₁ t₂) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x in domainSphere P ∩ halfLogSphere N P ⁻¹' Ico a b, F (halfLogSphere N P x)
        ∂volumeMeasure (𝓡 2) S² =
      ∫⁻ τ in Ico a b, F τ *
        ENNReal.ofReal (8 * Real.pi / N * Real.exp (2 * τ / N)) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.zero_lt_of_lt hP).ne'
  have hu := isSuperlevelAdmissible_halfLogSphere hP
  set v := halfLogSphere N P
  set U := domainSphere P
  set ρ : ℝ → ℝ := fun τ ↦ 8 * Real.pi / N * Real.exp (2 * τ / N) with hρ
  have hvm : Measurable v := measurable_halfLogSphere N P
  have hUm : MeasurableSet U := hu.isOpen.measurableSet
  have hfin : IsFiniteMeasure (volumeMeasure (𝓡 2) S²) :=
    ⟨by rw [volumeMeasure_sphere_univ]; exact ENNReal.ofReal_lt_top⟩
  have hslice : ∀ p q : ℝ, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      volumeMeasure (𝓡 2) S² (U ∩ v ⁻¹' Ico p q) =
        ENNReal.ofReal (modelVolume N p - modelVolume N q) := by
    intro p q hp hq hpq
    have hI : ∀ r ∈ Icc a b, r ∈ logInterval t₁ t₂ := fun r hr ↦
      ⟨ha.1.trans_le hr.1, hr.2.trans_lt hb.2⟩
    have hV : ∀ r ∈ Icc a b, volumeMeasure (𝓡 2) S² {x ∈ U | r ≤ v x} =
        ENNReal.ofReal (modelVolume N r) := fun r hr ↦ by
      rw [← superlevelVolume_halfLogSphere h0 h12 heq (hI r hr), superlevelVolume,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have e : U ∩ v ⁻¹' Ico p q = {x ∈ U | p ≤ v x} \ {x ∈ U | q ≤ v x} := by
      ext x
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, fun h ↦ (show v x < q from h3).not_ge h.2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, show v x < q from not_le.1 fun h ↦ h3 ⟨h1, h⟩⟩
    have hq0 : 0 ≤ modelVolume N q := by
      have := (modelVolume_mem h0 h12 heq (Nat.cast_ne_zero.1 hN) (hI q hq)).2
      exact mul_nonneg (by positivity) (by linarith)
    have hsub : {x ∈ U | q ≤ v x} ⊆ {x ∈ U | p ≤ v x} := fun x hx ↦ ⟨hx.1, hpq.trans hx.2⟩
    rw [e, measure_sdiff hsub (hUm.inter (hvm measurableSet_Ici)).nullMeasurableSet
      (measure_ne_top _ _), hV p hp, hV q hq, ENNReal.ofReal_sub _ hq0]
  have hρm : Measurable fun τ ↦ ENNReal.ofReal (ρ τ) := by fun_prop
  have hρi : ∀ p q : ℝ, p ≤ q → ∫⁻ τ in Ico p q, ENNReal.ofReal (ρ τ) =
      ENNReal.ofReal (modelVolume N p - modelVolume N q) := by
    intro p q hpq
    have hc : Continuous ρ := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      (Eventually.of_forall fun τ ↦ by simp only [hρ, Pi.zero_apply]; positivity),
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
    congr 1
    have hd : ∀ τ ∈ uIcc p q, HasDerivAt (fun s ↦ -modelVolume N s) (ρ τ) τ := by
      intro τ _
      have := ((((hasDerivAt_id τ).const_mul 2).div_const (N : ℝ)).exp.const_sub 1).const_mul
        (4 * Real.pi) |>.neg
      refine this.congr_deriv ?_
      simp only [hρ, id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  set μ := Measure.map v ((volumeMeasure (𝓡 2) S²).restrict (U ∩ v ⁻¹' Ico a b)) with hμ
  set ν := (volume.restrict (Ico a b)).withDensity fun τ ↦ ENNReal.ofReal (ρ τ) with hν
  have hμν : μ = ν := by
    refine Measure.ext_of_Ico μ ν fun c d _ ↦ ?_
    rw [hμ, hν, Measure.map_apply hvm measurableSet_Ico,
      Measure.restrict_apply (hvm measurableSet_Ico), withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico, Ico_inter_Ico]
    have e : v ⁻¹' Ico c d ∩ (U ∩ v ⁻¹' Ico a b) = U ∩ v ⁻¹' Ico (max c a) (min d b) := by
      rw [← Ico_inter_Ico, preimage_inter, inter_left_comm]
    rw [e]
    rcases le_or_gt (max c a) (min d b) with h | h
    · rw [hslice _ _ ⟨le_max_right _ _, h.trans (min_le_right _ _)⟩
        ⟨(le_max_right _ _).trans h, min_le_right _ _⟩ h, hρi _ _ h]
    · rw [Ico_eq_empty (not_lt.2 h.le), preimage_empty, inter_empty, measure_empty,
        Measure.restrict_empty, lintegral_zero_measure]
  have h1 : ∫⁻ τ, F τ ∂μ = ∫⁻ x in U ∩ v ⁻¹' Ico a b, F (v x) ∂volumeMeasure (𝓡 2) S² :=
    lintegral_map hF hvm
  rw [← h1, hμν, hν, lintegral_withDensity_eq_lintegral_mul _ hρm hF]
  exact lintegral_congr fun τ ↦ mul_comm _ _

/-! ### Equality in the Cauchy–Schwarz inequality -/

omit h0 h12 heq in
private lemma modelGrad_mul_sqrt {τ : ℝ} (N : ℕ) (hm : 0 < Real.exp (2 * τ / N))
    (hm' : Real.exp (2 * τ / N) < 1) :
    modelGrad N τ * √(4 * Real.pi * modelVolume N τ - modelVolume N τ ^ 2) =
        (N : ℝ) / 2 * modelVolume N τ ∧
      modelGrad N τ ^ 2 * (8 * Real.pi / N * Real.exp (2 * τ / N)) =
        (N : ℝ) / 2 * modelVolume N τ := by
  set e := Real.exp (2 * τ / N) with he
  have h1 : Real.exp (-(2 * τ / N)) - 1 = (1 - e) / e := by
    rw [Real.exp_neg, ← he]
    field_simp
  have h2 : 0 ≤ (1 - e) / e := div_nonneg (by linarith) hm.le
  constructor
  · have h3 : √(4 * Real.pi * modelVolume N τ - modelVolume N τ ^ 2) =
        4 * Real.pi * √(e * (1 - e)) := by
      rw [modelVolume, ← he, show 4 * Real.pi * (4 * Real.pi * (1 - e)) -
        (4 * Real.pi * (1 - e)) ^ 2 = (4 * Real.pi) ^ 2 * (e * (1 - e)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h4 : √((1 - e) / e) * √(e * (1 - e)) = 1 - e := by
      rw [← Real.sqrt_mul h2, show (1 - e) / e * (e * (1 - e)) = (1 - e) ^ 2 by
        field_simp, Real.sqrt_sq (by linarith)]
    rw [h3, modelGrad, h1, modelVolume, ← he]
    linear_combination (N : ℝ) / 2 * (4 * Real.pi) * h4
  · rw [modelGrad, h1, mul_pow, Real.sq_sqrt h2, modelVolume, ← he]
    rcases eq_or_ne (N : ℝ) 0 with h | h
    · simp [h]
    field_simp
    ring

omit h0 h12 heq in
private lemma lintegral_sq_sub_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h1 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ K)
    (h2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ ≤ K)
    (h3 : K ≤ ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) : ∀ᵐ x ∂μ, f x = g x := by
  have hd : AEMeasurable (fun x ↦ ENNReal.ofReal ((f x - g x) ^ 2)) μ :=
    ((hf.sub hg).pow_const 2).ennreal_ofReal
  have hfg : AEMeasurable (fun x ↦ ENNReal.ofReal (f x * g x)) μ := (hf.mul hg).ennreal_ofReal
  have e : ∀ x, ENNReal.ofReal ((f x - g x) ^ 2) +
      (ENNReal.ofReal (f x * g x) + ENNReal.ofReal (f x * g x)) =
      ENNReal.ofReal (f x ^ 2) + ENNReal.ofReal (g x ^ 2) := fun x ↦ by
    have := mul_nonneg (hf0 x) (hg0 x)
    rw [← ENNReal.ofReal_add this this, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    ring
  have h4 := lintegral_congr (μ := μ) e
  rw [lintegral_add_left' hd, lintegral_add_left' hfg,
    lintegral_add_left' (f := fun x ↦ ENNReal.ofReal (f x ^ 2))
      (hf.pow_const 2).ennreal_ofReal] at h4
  have h5 : ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ∂μ + (K + K) ≤ 0 + (K + K) := by
    rw [zero_add]
    exact (add_le_add le_rfl (add_le_add h3 h3)).trans (h4.le.trans (add_le_add h1 h2))
  have h6 := (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨hK, hK⟩)).1 h5
  filter_upwards [(lintegral_eq_zero_iff' hd).1 (le_antisymm h6 zero_le)] with x hx
  have h7 : (f x - g x) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  have h8 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _))
  linarith

/-- **Step (ii)**, integrated: `∫ (N/2) V ≤ ∫ g(v) |∇v|` on the regular set of
`{a ≤ v < b}`. -/
private lemma le_setLIntegral_mgradient_mul (hP : P.natDegree < N) {a b : ℝ}
    (ha : a ∈ logInterval t₁ t₂) (hb : b ∈ logInterval t₁ t₂) :
    ∫⁻ τ in Ico a b, ENNReal.ofReal ((N : ℝ) / 2 * modelVolume N τ) ≤
      ∫⁻ x in regularSet (𝓡 2) (halfLogSphere N P) (domainSphere P) ∩
          halfLogSphere N P ⁻¹' Ico a b,
        ENNReal.ofReal (‖mgradient (𝓡 2) (halfLogSphere N P) x‖ *
          modelGrad N (halfLogSphere N P x)) ∂volumeMeasure (𝓡 2) S² := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hP).ne'
  have hu := isSuperlevelAdmissible_halfLogSphere hP
  have hcrit := volume_criticalValues (P := P) hN
  have hsqrt := @sqrt_le_measure_level N P _ _ h0 h12 heq hP
  have hvm : Measurable (halfLogSphere N P) := measurable_halfLogSphere N P
  have hsm : ContMDiffOn (𝓡 2) 𝓘(ℝ) 2 (halfLogSphere N P) (domainSphere P) := hu.contMDiffOn
  have hRo : IsOpen (regularSet (𝓡 2) (halfLogSphere N P) (domainSphere P)) :=
    isOpen_regularSet hu.isOpen hsm
  have hco := fun f hf ↦ lintegral_mul_enorm_mgradient_eq (I := 𝓡 2)
    (u := halfLogSphere N P) (f := f) hRo
    ((hsm.mono regularSet_subset).of_le one_le_two) (fun x hx ↦ hx.2) hf
  simp only [← volumeMeasure_eq_riemannianVolume] at hco
  have hgm : Measurable (modelGrad N) := by unfold modelGrad; fun_prop
  have hg0 : ∀ τ, 0 ≤ modelGrad N τ := fun τ ↦ by unfold modelGrad; positivity
  have hI : ∀ τ ∈ Ico a b, τ ∈ logInterval t₁ t₂ := fun τ hτ ↦
    ⟨ha.1.trans_le hτ.1, hτ.2.trans hb.2⟩
  set v := halfLogSphere N P
  set U := domainSphere P
  set R := regularSet (𝓡 2) v U
  set S := Ico a b
  have h1 := hco ((v ⁻¹' S).indicator fun x ↦ ENNReal.ofReal (modelGrad N (v x)))
    ((hgm.comp hvm).ennreal_ofReal.indicator (hvm measurableSet_Ico))
  have e : ∫⁻ x in R ∩ v ⁻¹' S,
      ENNReal.ofReal (‖mgradient (𝓡 2) v x‖ * modelGrad N (v x)) ∂volumeMeasure (𝓡 2) S² =
      ∫⁻ x in R, (v ⁻¹' S).indicator (fun x ↦ ENNReal.ofReal (modelGrad N (v x))) x *
        ‖mgradient (𝓡 2) v x‖ₑ ∂volumeMeasure (𝓡 2) S² := by
    rw [inter_comm, ← Measure.restrict_restrict (hvm measurableSet_Ico),
      ← lintegral_indicator (hvm measurableSet_Ico)]
    refine lintegral_congr fun x ↦ ?_
    by_cases h : x ∈ v ⁻¹' S
    · rw [indicator_of_mem h, indicator_of_mem h, mul_comm,
        ENNReal.ofReal_mul (hg0 _), ofReal_norm]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [e, h1, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcrit] with r hr
  by_cases h : r ∈ S
  swap
  · rw [indicator_of_notMem h]
    exact zero_le
  rw [indicator_of_mem h]
  have hreg : ∀ x ∈ U, v x = r → mgradient (𝓡 2) v x ≠ 0 := fun x hx hxr hz ↦
    hr ⟨x, ⟨hx, hz⟩, hxr⟩
  have hm := modelVolume_mem h0 h12 heq hN (hI r h)
  rw [setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (modelGrad N r))
    (measurableSet_regularSet_inter_preimage hu.isOpen hsm (measurableSet_singleton r))
    (fun x hx ↦ by
      have hxr : v x = r := hx.2
      rw [indicator_of_mem (show x ∈ v ⁻¹' S by rw [mem_preimage, hxr]; exact h), hxr]),
    setLIntegral_const, ← (modelGrad_mul_sqrt N hm.1 hm.2).1,
    ENNReal.ofReal_mul (hg0 _)]
  exact mul_le_mul_right (hsqrt (hI r h) hreg) _

/-- `|∇v| = g(v)` a.e. on the regular set of `{a ≤ v < b}`. -/
private lemma ae_norm_mgradient_eq (hP : P.natDegree < N) {a b : ℝ}
    (ha : a ∈ logInterval t₁ t₂) (hb : b ∈ logInterval t₁ t₂) :
    ∀ᵐ x ∂(volumeMeasure (𝓡 2) S²).restrict
        (regularSet (𝓡 2) (halfLogSphere N P) (domainSphere P) ∩ halfLogSphere N P ⁻¹' Ico a b),
      ‖mgradient (𝓡 2) (halfLogSphere N P) x‖ = modelGrad N (halfLogSphere N P x) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hP).ne'
  have hu := isSuperlevelAdmissible_halfLogSphere hP
  have hDle := ae_levelGrad_halfLogSphere h0 h12 heq hP
  have hlaw := @setLIntegral_comp_halfLogSphere N P _ _ h0 h12 heq hP _ _ ha hb
  have hvm : Measurable (halfLogSphere N P) := measurable_halfLogSphere N P
  have hsm : ContMDiffOn (𝓡 2) 𝓘(ℝ) 2 (halfLogSphere N P) (domainSphere P) := hu.contMDiffOn
  have hRo : IsOpen (regularSet (𝓡 2) (halfLogSphere N P) (domainSphere P)) :=
    isOpen_regularSet hu.isOpen hsm
  have hsq := fun ψ hψ ↦ lintegral_comp_mul_sq_enorm_mgradient (I := 𝓡 2)
    (u := halfLogSphere N P) (ψ := ψ) hu.isOpen hsm hψ
  simp only [← volumeMeasure_eq_riemannianVolume] at hsq
  have hgm : Measurable (modelGrad N) := by unfold modelGrad; fun_prop
  have hg0 : ∀ τ, 0 ≤ modelGrad N τ := fun τ ↦ by unfold modelGrad; positivity
  have hI : ∀ τ ∈ Ico a b, τ ∈ logInterval t₁ t₂ := fun τ hτ ↦
    ⟨ha.1.trans_le hτ.1, hτ.2.trans hb.2⟩
  set v := halfLogSphere N P
  set U := domainSphere P
  set R := regularSet (𝓡 2) v U
  set S := Ico a b
  have hRm : MeasurableSet (R ∩ v ⁻¹' S) := hRo.measurableSet.inter (hvm measurableSet_Ico)
  set K := ∫⁻ τ in S, ENNReal.ofReal ((N : ℝ) / 2 * modelVolume N τ) with hK
  have hKtop : K ≠ ⊤ := by
    have hc : Continuous fun τ ↦ (N : ℝ) / 2 * modelVolume N τ := by unfold modelVolume; fun_prop
    exact ((hc.integrableOn_Icc (a := a) (b := b)).mono_set
      Ico_subset_Icc_self).lintegral_lt_top.ne
  refine lintegral_sq_sub_eq_zero (K := K) ?_ (hgm.comp hvm).aemeasurable
    (fun _ ↦ norm_nonneg _) (fun _ ↦ hg0 _) hKtop ?_ ?_ ?_
  · exact ((continuousOn_norm_mgradient hu.isOpen hsm).mono
      (inter_subset_left.trans regularSet_subset)).aemeasurable hRm
  · -- Green
    have h1 := hsq (S.indicator 1) (measurable_one.indicator measurableSet_Ico)
    calc ∫⁻ x in R ∩ v ⁻¹' S, ENNReal.ofReal (‖mgradient (𝓡 2) v x‖ ^ 2)
          ∂volumeMeasure (𝓡 2) S²
        = ∫⁻ x in R ∩ v ⁻¹' S, ENNReal.ofReal (S.indicator 1 (v x)) *
            ‖mgradient (𝓡 2) v x‖ₑ ^ 2 ∂volumeMeasure (𝓡 2) S² := by
          refine setLIntegral_congr_fun hRm fun x hx ↦ ?_
          rw [indicator_of_mem (show v x ∈ S from hx.2), Pi.one_apply, ENNReal.ofReal_one,
            one_mul, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ ∫⁻ x in U, ENNReal.ofReal (S.indicator 1 (v x)) *
            ‖mgradient (𝓡 2) v x‖ₑ ^ 2 ∂volumeMeasure (𝓡 2) S² :=
          lintegral_mono_set (inter_subset_left.trans regularSet_subset)
      _ = _ := h1
      _ ≤ K := by
          rw [hK, ← lintegral_indicator measurableSet_Ico]
          refine lintegral_mono_ae ?_
          filter_upwards [hDle] with r hr
          by_cases h : r ∈ S
          · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, ENNReal.ofReal_one,
              one_mul]
            exact hr (hI r h)
          · simp [h]
  · -- the law of `v`
    calc ∫⁻ x in R ∩ v ⁻¹' S, ENNReal.ofReal (modelGrad N (v x) ^ 2) ∂volumeMeasure (𝓡 2) S²
        ≤ ∫⁻ x in U ∩ v ⁻¹' S, ENNReal.ofReal (modelGrad N (v x) ^ 2)
            ∂volumeMeasure (𝓡 2) S² :=
          lintegral_mono_set (inter_subset_inter_left _ regularSet_subset)
      _ = ∫⁻ τ in S, ENNReal.ofReal (modelGrad N τ ^ 2) *
            ENNReal.ofReal (8 * Real.pi / N * Real.exp (2 * τ / N)) :=
          hlaw (hgm.pow_const 2).ennreal_ofReal
      _ = K := by
          refine setLIntegral_congr_fun measurableSet_Ico fun τ hτ ↦ ?_
          have hm := modelVolume_mem h0 h12 heq hN (hI τ hτ)
          rw [← ENNReal.ofReal_mul (sq_nonneg _), (modelGrad_mul_sqrt N hm.1 hm.2).2]
  · exact le_setLIntegral_mgradient_mul h0 h12 heq hP ha hb

omit h0 h12 heq in
/-- A set of the plane whose preimage on the sphere is null is null. -/
private lemma chordalMeasure_eq_zero_of_ae {B : Set ℂ} (hB : MeasurableSet B)
    (h : ∀ᵐ x ∂volumeMeasure (𝓡 2) S², x.val 2 ≠ 1 → stereoSphere x ∉ B) :
    chordalMeasure B = 0 := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn : NullSingletonClass chordalMeasure := by
    unfold chordalMeasure
    exact nullSingletonClass_withDensity _
  have h00 : volumeMeasure (𝓡 2) S² (stereoSphere ⁻¹' {0}) = 0 := by
    rw [volumeMeasure_preimage_stereoSphere (measurableSet_singleton _), measure_singleton,
      mul_zero]
  have h1 : volumeMeasure (𝓡 2) S² (stereoSphere ⁻¹' B) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 h00] with x hx hx0 hxB
    exact hx (fun h2 ↦ hx0 (by simp [stereoSphere, h2])) hxB
  rw [volumeMeasure_preimage_stereoSphere hB, mul_eq_zero] at h1
  exact h1.resolve_left (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- `|∇V| = g(V)` in the set `{a < V < b}` of the plane. -/
private lemma sq_fderiv_eq_of_mem (hP : P.natDegree < N) {a b : ℝ}
    (ha : a ∈ logInterval t₁ t₂) (hb : b ∈ logInterval t₁ t₂) {z : ℂ} (hz : P.eval z ≠ 0)
    (hz' : halfLog N P z ∈ Ioo a b) :
    (1 + ‖z‖ ^ 2) ^ 2 / 4 * (fderiv ℝ (halfLog N P) z 1 ^ 2 +
      fderiv ℝ (halfLog N P) z Complex.I ^ 2) = modelGrad N (halfLog N P z) ^ 2 := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hP).ne'
  set V := halfLog N P with hV
  set Φ : ℂ → ℝ := fun w ↦ (1 + ‖w‖ ^ 2) ^ 2 / 4 * (fderiv ℝ V w 1 ^ 2 +
    fderiv ℝ V w Complex.I ^ 2) - modelGrad N (V w) ^ 2
  set W : Set ℂ := {w | P.eval w ≠ 0}
  have hWo : IsOpen W := isOpen_ne_fun P.continuous continuous_const
  have hVc : ContDiffOn ℝ 2 V W := fun w hw ↦ (contDiffAt_halfLog hw (n := 2)).contDiffWithinAt
  set O : Set ℂ := W ∩ V ⁻¹' Ioo a b
  have hOo : IsOpen O := hVc.continuousOn.isOpen_inter_preimage hWo isOpen_Ioo
  have hd : ContinuousOn (fderiv ℝ V) W := hVc.continuousOn_fderiv_of_isOpen hWo one_le_two
  have hΦc : ContinuousOn Φ O := by
    have h1 : ∀ e : ℂ, ContinuousOn (fun w ↦ fderiv ℝ V w e) O := fun e ↦
      (hd.mono inter_subset_left).clm_apply continuousOn_const
    have h2 : Continuous (modelGrad N) := by unfold modelGrad; fun_prop
    refine ContinuousOn.sub ?_ ((h2.comp_continuousOn
      (hVc.continuousOn.mono inter_subset_left)).pow 2)
    exact (Continuous.continuousOn (by fun_prop)).mul (((h1 1).pow 2).add ((h1 _).pow 2))
  set B : Set ℂ := O ∩ {w | fderiv ℝ V w ≠ 0 ∧ Φ w ≠ 0} with hB
  have hBo : IsOpen B := by
    have h1 : IsOpen (O ∩ fderiv ℝ V ⁻¹' {0}ᶜ) :=
      (hd.mono inter_subset_left).isOpen_inter_preimage hOo isOpen_compl_singleton
    have h2 := (hΦc.mono inter_subset_left).isOpen_inter_preimage h1
      (isOpen_compl_singleton (x := (0 : ℝ)))
    have e : B = O ∩ fderiv ℝ V ⁻¹' {0}ᶜ ∩ Φ ⁻¹' {0}ᶜ := by
      ext w
      simp only [hB, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_compl_iff,
        mem_singleton_iff, and_assoc]
    rwa [e]
  have hBm : chordalMeasure B = 0 := by
    have hae := (ae_restrict_iff' ((isOpen_regularSet
      (isSuperlevelAdmissible_halfLogSphere hP).isOpen
      (isSuperlevelAdmissible_halfLogSphere hP).contMDiffOn).measurableSet.inter
        (measurable_halfLogSphere N P measurableSet_Ico))).1
      (ae_norm_mgradient_eq h0 h12 heq hP ha hb)
    refine chordalMeasure_eq_zero_of_ae hBo.measurableSet (hae.mono fun x hx h2 hxB ↦ ?_)
    obtain ⟨⟨hxW, hxI⟩, hxd, hxΦ⟩ := hxB
    have hxU : x ∈ domainSphere P := ⟨h2, hxW⟩
    have hvx : halfLogSphere N P x = V (stereoSphere x) := halfLogSphere_eq h2
    have hn2 := norm_mgradient_halfLogSphere_sq (N := N) hxU
    rw [← hV] at hn2
    have hreg : mgradient (𝓡 2) (halfLogSphere N P) x ≠ 0 := by
      intro h
      rw [h, norm_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at hn2
      obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
        (hn2.resolve_left (by positivity))
      rw [sq_eq_zero_iff] at h4 h5
      refine hxd (ContinuousLinearMap.ext fun c ↦ ?_)
      have e : c = c.re • (1 : ℂ) + c.im • Complex.I := by simp [Complex.real_smul]
      rw [e, map_add, map_smul, map_smul, h4, h5]
      simp
    have h3 := hx ⟨⟨hxU, hreg⟩, show halfLogSphere N P x ∈ Ico a b by
      rw [hvx]; exact Ioo_subset_Ico_self hxI⟩
    rw [h3, hvx] at hn2
    exact hxΦ (sub_eq_zero.2 hn2.symm)
  have hBe : B = ∅ := by
    have hopen : chordalMeasure.IsOpenPosMeasure :=
      Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume)
        (withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun w ↦ by
          rw [Ne, ENNReal.ofReal_eq_zero, not_le]
          positivity))
    exact (hBo.measure_eq_zero_iff chordalMeasure).1 hBm
  -- the regular points are dense
  have hzO : z ∈ O := ⟨hz, hz'⟩
  have hcl : z ∈ closure (O ∩ {w | fderiv ℝ V w ≠ 0}) := by
    by_contra h
    have h1 : ∀ᶠ w in 𝓝 z, fderiv ℝ V w = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h, hOo.mem_nhds hzO] with w h2 h3
      by_contra h4
      exact h2 (subset_closure ⟨h3, h4⟩)
    have h2 : fderiv ℝ (fderiv ℝ V) z = 0 := by
      have h3 : fderiv ℝ V =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ →L[ℝ] ℝ) := h1
      rw [h3.fderiv_eq, fderiv_const_apply]
    exact laplacian_halfLog_ne_zero hN hz (by rw [← hV, h2]; simp)
  have h0' : Φ z = 0 := by
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h1 : Tendsto Φ (𝓝[O ∩ {w | fderiv ℝ V w ≠ 0}] z) (𝓝 (Φ z)) :=
      (hΦc z hzO).mono inter_subset_left
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    by_contra h
    have : w ∈ B := ⟨hw.1, hw.2, Ne.symm h⟩
    rw [hBe] at this
    exact this
  exact sub_eq_zero.1 h0'

/-- **The equality case**: if `μ = μ₀` on `(t₁, t₂)` and `deg P < N`, then in `{t₁ < u < t₂}`
`|(1 + |z|²) P'/P - N z̄|² = N² (u^(-1/N) - 1)`. -/
theorem norm_sq_eq_of_superlevel_eq_aux (hP : P.natDegree < N) {z : ℂ}
    (hz : density N P z ∈ Ioo t₁ t₂) :
    ‖(1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z‖ ^ 2 =
      N ^ 2 * (density N P z ^ (-(1 / (N : ℝ))) - 1) := by
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hP).ne'
  have hPz : P.eval z ≠ 0 := fun h ↦ by
    have := h0.trans hz.1
    rw [density, h, norm_zero, zero_pow two_ne_zero, zero_div] at this
    exact this.false
  set τ := halfLog N P z with hτ
  have hu : density N P z = Real.exp (2 * τ) := density_eq_exp_halfLog hPz
  have hτI : τ ∈ logInterval t₁ t₂ := by
    rw [hu] at hz
    have h1 := Real.log_lt_log h0 hz.1
    have h2 := Real.log_lt_log (Real.exp_pos _) hz.2
    rw [Real.log_exp] at h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨a, ha1, ha2⟩ := exists_between hτI.1
  obtain ⟨b, hb1, hb2⟩ := exists_between hτI.2
  have h := sq_fderiv_eq_of_mem h0 h12 heq hP ⟨ha1, ha2.trans hτI.2⟩
    ⟨hτI.1.trans hb1, hb2⟩ hPz ⟨ha2, hb1⟩
  have hm := modelVolume_mem h0 h12 heq hN hτI
  have h1 : 0 ≤ Real.exp (-(2 * τ / N)) - 1 := by
    rw [sub_nonneg, Real.exp_neg]
    exact (one_le_inv₀ hm.1).2 hm.2.le
  rw [sq_fderiv_halfLog hPz, ← hτ, modelGrad, mul_pow, Real.sq_sqrt h1] at h
  have h2 : density N P z ^ (-(1 / (N : ℝ))) = Real.exp (-(2 * τ / N)) := by
    rw [hu, ← Real.exp_mul]
    congr 1
    ring
  rw [h2]
  linear_combination 4 * h

end ConcStab
