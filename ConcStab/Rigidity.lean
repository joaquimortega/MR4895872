/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Isoperimetry
public import ConcStab.Asymmetry
import ConcStab.Rigidity.LevelSets

/-!
# Uniqueness of the crossing point (Lemma 2.3)

If `μ = μ₀` on an interval, then `P` is a normalized reproducing kernel, up to a constant.

The last step is in `ConcStab.Rigidity.LevelSets`.

Deviation from the paper: the paper quotes the case of equality of the isoperimetric inequality.
Here equality in the Cauchy-Schwarz inequality on the level sets gives `|∇v|² = g(v)`, for
`v = (log u) / 2`, on an open set. With `S = P^(1/N)` this is `|S - z S'|² + |S'|² = 1`, and hence
`S'' = 0`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ} {P : ℂ[X]}

private lemma famSup_single (N : ℕ) (P : ℂ[X]) : famSup N ![P] = supDensity N P := by
  rw [famSup, supDensity, famDensity_single]

private lemma famSuperlevel_single (N : ℕ) (P : ℂ[X]) : famSuperlevel N ![P] = superlevel N P := by
  funext t
  rw [famSuperlevel, superlevel, famDensity_single]

/-- For one polynomial, `N ≥ 1`, the function `u` is not constant: `T > 1 / (N + 1)`. -/
theorem inv_lt_supDensity (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    1 / (N + 1 : ℝ) < supDensity N P := by
  by_contra hle
  push Not at hle
  have hR := isNormalizedFamily_single hP h1
  have hu : ∀ z, density N P z ≤ 1 / (N + 1 : ℝ) := fun z ↦ by
    have := hR.density_le_famSup z
    rw [famDensity_single, famSup_single] at this
    exact this.trans hle
  have hint := hR.integral_density
  rw [famDensity_single] at hint
  have hopen : chordalMeasure.IsOpenPosMeasure :=
    Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume)
      (withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun w ↦ by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        positivity))
  have hc : Continuous fun z ↦ 1 / (N + 1 : ℝ) - density N P z :=
    continuous_const.sub (continuous_density N P)
  have hi : Integrable (fun z ↦ 1 / (N + 1 : ℝ) - density N P z) chordalMeasure :=
    (integrable_const _).sub (integrable_density hP)
  have h0 : ∫ z, (1 / (N + 1 : ℝ) - density N P z) ∂chordalMeasure = 0 := by
    rw [integral_sub (integrable_const _) (integrable_density hP), hint, integral_const,
      probReal_univ, one_smul, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun z ↦ sub_nonneg.2 (hu z)) hi).1 h0
  have heq := (hc.ae_eq_iff_eq chordalMeasure continuous_zero).1 hae
  have hval : ∀ z, density N P z = 1 / (N + 1 : ℝ) := fun z ↦
    (sub_eq_zero.1 (congrFun heq z)).symm
  have hdeg : P.degree = 0 := by
    by_contra hd
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root P hd
    have := hval w
    rw [density, hw.eq_zero, norm_zero, zero_pow two_ne_zero, zero_div] at this
    exact absurd this (ne_of_lt (by positivity))
  have hC := eq_C_of_degree_eq_zero hdeg
  have ha := hval 0
  have hb := hval 1
  rw [density, hC, eval_C] at ha hb
  simp only [norm_zero, norm_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, one_pow, div_one] at ha hb
  rw [ha, div_eq_iff (by positivity), one_add_one_eq_two] at hb
  have h2 : (1 : ℝ) < 2 ^ N := one_lt_pow₀ one_lt_two hN
  have h3 : (0 : ℝ) < 1 / (N + 1) := by positivity
  exact (lt_mul_of_one_lt_right h3 h2).ne hb

/-- The distribution function of one polynomial is continuous. -/
theorem continuous_superlevel (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    Continuous (superlevel N P) := by
  have hR := isNormalizedFamily_single hP h1
  have hT := inv_lt_supDensity hN hP h1
  rw [← famSup_single] at hT
  set F : ℝ → ℂ → ℝ := fun t ↦ {z | t < density N P z}.indicator 1 with hF
  have hm : ∀ t, MeasurableSet {z | t < density N P z} := fun t ↦
    measurableSet_lt measurable_const (continuous_density N P).measurable
  have e : superlevel N P = fun t ↦ ∫ z, F t z ∂chordalMeasure := by
    funext t
    rw [superlevel, hF, integral_indicator_one (hm t)]
  rw [e, continuous_iff_continuousAt]
  intro t
  refine continuousAt_of_dominated (bound := fun _ ↦ 1)
    (Eventually.of_forall fun s ↦ (measurable_one.indicator (hm s)).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun z ↦ ?_) (integrable_const _) ?_
  · exact (norm_indicator_le_norm_self _ _).trans_eq norm_one
  have h0 := hR.measure_level_eq_zero hT t
  rw [famDensity_single] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z (hz : density N P z ≠ t)
  rcases hz.lt_or_gt with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact (indicator_of_notMem (show z ∉ {w | s < density N P w} from not_lt.2 (le_of_lt hs))
      (1 : ℂ → ℝ)).symm
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact (indicator_of_mem (show z ∈ {w | s < density N P w} from hs) (1 : ℂ → ℝ)).symm

/-- A holomorphic solution of `|S - z S'|² + |S'|² = 1` on a disc is affine. -/
private lemma eq_affine_of_norm_sq {S S' : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : ∀ z ∈ Metric.ball z₀ r, HasDerivAt S (S' z) z)
    (hS' : DifferentiableOn ℂ S' (Metric.ball z₀ r))
    (h : ∀ z ∈ Metric.ball z₀ r, ‖S z - z * S' z‖ ^ 2 + ‖S' z‖ ^ 2 = 1) :
    ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ ∀ z ∈ Metric.ball z₀ r, S z = α + β * z := by
  have h0 : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  set F : ℂ → ℂ := fun z ↦ S z - z * S' z
  set α := F z₀
  set β := S' z₀
  have hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := h z₀ h0
  have hSd : DifferentiableOn ℂ S (Metric.ball z₀ r) := fun z hz ↦
    (hS z hz).differentiableAt.differentiableWithinAt
  have hFd : DifferentiableOn ℂ F (Metric.ball z₀ r) := hSd.sub (differentiableOn_id.mul hS')
  set H : ℂ → ℂ := fun z ↦ F z * conj α + S' z * conj β
  have hHd : DifferentiableOn ℂ H (Metric.ball z₀ r) :=
    (hFd.mul_const _).add (hS'.mul_const _)
  have hsq : ∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 →
      ‖a - α‖ ^ 2 + ‖b - β‖ ^ 2 = 2 - 2 * (a * conj α + b * conj β).re := by
    intro a b hab
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.add_re] at hab hαβ ⊢
    linear_combination hab + hαβ
  have hH1 : ∀ z ∈ Metric.ball z₀ r, ‖H z‖ ≤ 1 := by
    intro z hz
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have h1 := h z hz
    change ‖F z‖ ^ 2 + ‖S' z‖ ^ 2 = 1 at h1
    nlinarith [sq_nonneg (‖F z‖ - ‖α‖), sq_nonneg (‖S' z‖ - ‖β‖)]
  have hH0 : H z₀ = 1 := by
    change α * conj α + β * conj β = 1
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast hαβ
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball z₀ r).isPreconnected Metric.isOpen_ball hHd h0
    (fun z hz ↦ show ‖H z‖ ≤ ‖H z₀‖ by rw [hH0, norm_one]; exact hH1 z hz)
  have hFG : ∀ z ∈ Metric.ball z₀ r, F z = α ∧ S' z = β := by
    intro z hz
    have h1 := hsq (F z) (S' z) (h z hz)
    have h2 : F z * conj α + S' z * conj β = 1 := (hconst hz).trans hH0
    rw [h2, Complex.one_re, mul_one, sub_self] at h1
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h1
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h3 h4
    exact ⟨h3, h4⟩
  refine ⟨α, β, hαβ, fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hFG z hz
  have h3 : S z - z * S' z = α := h1
  rw [h2] at h3
  linear_combination h3

/-- A holomorphic `N`-th root of a polynomial without zeros in a disc. -/
private lemma exists_holomorphic_root (hN : N ≠ 0) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball z₀ r, P.eval z ≠ 0) :
    ∃ S : ℂ → ℂ, (∀ z ∈ Metric.ball z₀ r, S z ^ N = P.eval z) ∧
      (∀ z ∈ Metric.ball z₀ r,
        HasDerivAt S (S z * (P.derivative.eval z / P.eval z) / N) z) := by
  have h0 : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  have hQ : DifferentiableOn ℂ (fun z ↦ P.derivative.eval z / P.eval z) (Metric.ball z₀ r) :=
    P.derivative.differentiable.differentiableOn.div P.differentiable.differentiableOn h
  obtain ⟨L, hL⟩ := hQ.isExactOn_ball
  have hc : ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w ↦ P.eval w * Complex.exp (-L w)) 0 z := by
    intro z hz
    refine ((P.hasDerivAt z).mul (hL z hz).neg.cexp).congr_deriv ?_
    have := h z hz
    field_simp
    ring
  set c := P.eval z₀ * Complex.exp (-L z₀)
  have hcon : ∀ z ∈ Metric.ball z₀ r, P.eval z * Complex.exp (-L z) = c := fun z hz ↦
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      (fun w hw ↦ (hc w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hc w hw).deriv) hz h0
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hN)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  refine ⟨fun z ↦ d * Complex.exp (L z / N), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mul_pow, hd, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hNC, ← hcon z hz, mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · refine (((hL z hz).div_const (N : ℂ)).cexp.const_mul d).congr_deriv ?_
    ring

/-- The equation of the level sets gives `P = (α + β z)^N`. -/
private lemma exists_eq_pow_of_norm_sq_eq (hN : N ≠ 0) {V : Set ℂ} (hV : IsOpen V)
    (hne : V.Nonempty) (h : ∀ z ∈ V, P.eval z ≠ 0 ∧
      ‖(1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z‖ ^ 2 =
        N ^ 2 * (density N P z ^ (-(1 / (N : ℝ))) - 1)) :
    ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ P = (C α + C β * X) ^ N := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV z₀ hz₀
  obtain ⟨S, hSN, hSd⟩ := exists_holomorphic_root (P := P) hN hr fun z hz ↦ (h z (hball hz)).1
  set S' : ℂ → ℂ := fun z ↦ S z * (P.derivative.eval z / P.eval z) / N with hS'
  have hSdiff : DifferentiableOn ℂ S (Metric.ball z₀ r) := fun z hz ↦
    (hSd z hz).differentiableAt.differentiableWithinAt
  have hS'd : DifferentiableOn ℂ S' (Metric.ball z₀ r) := by
    refine (hSdiff.mul ?_).div_const _
    exact P.derivative.differentiable.differentiableOn.div P.differentiable.differentiableOn
      fun z hz ↦ (h z (hball hz)).1
  have heq : ∀ z ∈ Metric.ball z₀ r, ‖S z - z * S' z‖ ^ 2 + ‖S' z‖ ^ 2 = 1 := by
    intro z hz
    obtain ⟨hPz, he⟩ := h z (hball hz)
    have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have hS0 : S z ≠ 0 := fun h0 ↦ hPz (by rw [← hSN z hz, h0, zero_pow hN])
    have hSn : 0 < ‖S z‖ ^ 2 := pow_pos (norm_pos_iff.2 hS0) 2
    have hu : density N P z ^ (-(1 / (N : ℝ))) = (1 + ‖z‖ ^ 2) / ‖S z‖ ^ 2 := by
      have e : density N P z = (‖S z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ N := by
        rw [density, ← hSN z hz, norm_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm N]
      rw [e, one_div, Real.rpow_neg (by positivity),
        Real.pow_rpow_inv_natCast (by positivity) hN, inv_div]
    have hQ : P.derivative.eval z / P.eval z = N * S' z / S z := by
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
      simp only [hS']
      field_simp
    rw [hu, hQ] at he
    have e : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * (N * S' z / S z) - N * conj z =
        N * (((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * S' z - conj z * S z) / S z := by
      field_simp
    rw [e, norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow] at he
    have he' : ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * S' z - conj z * S z‖ ^ 2 =
        (1 + ‖z‖ ^ 2) - ‖S z‖ ^ 2 := by
      have : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hN)
      field_simp at he
      linear_combination he
    have key : ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * S' z - conj z * S z‖ ^ 2 =
        (1 + ‖z‖ ^ 2) * (‖S z - z * S' z‖ ^ 2 + ‖S' z‖ ^ 2 - 1) +
          ((1 + ‖z‖ ^ 2) - ‖S z‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [key, add_eq_right, mul_eq_zero, sub_eq_zero] at he'
    exact he'.resolve_left h1.ne'
  obtain ⟨α, β, hαβ, hS⟩ := eq_affine_of_norm_sq hr hSd hS'd heq
  refine ⟨α, β, hαβ, eq_of_infinite_eval_eq _ _ ?_⟩
  refine (infinite_of_mem_nhds z₀ (Metric.ball_mem_nhds z₀ hr)).mono fun z hz ↦ ?_
  simp only [mem_ofPred_eq, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  rw [← hSN z hz, hS z hz]

/-- The supremum of `|α + β z|^(2N) / (1 + |z|²)^N` is `1`. -/
private lemma supDensity_pow (N : ℕ) {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    supDensity N ((C α + C β * X) ^ N) = 1 := by
  set Q := (C α + C β * X) ^ N with hQ
  have hu : ∀ z, density N Q z = (‖α + β * z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ N := fun z ↦ by
    rw [density, hQ, eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_X, norm_pow, div_pow,
      ← pow_mul, ← pow_mul, mul_comm N]
  have hle : ∀ z, density N Q z ≤ 1 := by
    intro z
    rw [hu]
    refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 ?_)
    have h1 : ‖α + β * z‖ ≤ ‖α‖ + ‖β‖ * ‖z‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖α‖ * ‖z‖ - ‖β‖)]
  have hbdd : BddAbove (range (density N Q)) := ⟨1, forall_mem_range.2 hle⟩
  refine le_antisymm (ciSup_le hle) ?_
  by_cases hα : α = 0
  · have hβ : ‖β‖ ^ 2 = 1 := by simpa [hα] using h
    have hlim : Tendsto (fun x : ℝ ↦ (1 - (1 + x ^ 2)⁻¹) ^ N) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa using (h1.const_sub 1).pow N
    refine le_of_tendsto' hlim fun x ↦ ?_
    refine le_of_eq_of_le ?_ (le_ciSup hbdd (x : ℂ))
    rw [hu, hα, zero_add, norm_mul, mul_pow, hβ, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    congr 1
    field_simp
    ring
  · refine le_of_eq_of_le ?_ (le_ciSup hbdd (conj β / conj α))
    have hca : conj α ≠ 0 := (_root_.map_ne_zero _).2 hα
    have : 0 < ‖α‖ := norm_pos_iff.2 hα
    have h1 : α + β * (conj β / conj α) = (conj α)⁻¹ := by
      have h2 : α * conj α + β * conj β = 1 := by
        rw [Complex.mul_conj', Complex.mul_conj']
        exact_mod_cast h
      field_simp
      linear_combination h2
    have h3 : 1 + ‖conj β / conj α‖ ^ 2 = (‖α‖ ^ 2)⁻¹ := by
      rw [norm_div, RCLike.norm_conj, RCLike.norm_conj, div_pow]
      field_simp
      linear_combination h
    rw [hu, h1, h3, norm_inv, RCLike.norm_conj, inv_pow, div_self (by positivity), one_pow]

/-- The complex analytic step: if `|(1 + |z|²) P'(z) / P(z) - N z̄|² = N² (u(z)^(-1/N) - 1)` on a
non-empty open set where `P ≠ 0`, then the supremum of `u` is `1`. -/
theorem supDensity_eq_one_of_norm_sq_eq (hN : N ≠ 0) {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty)
    (h : ∀ z ∈ V, P.eval z ≠ 0 ∧
      ‖(1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z‖ ^ 2 =
        N ^ 2 * (density N P z ^ (-(1 / (N : ℝ))) - 1)) :
    supDensity N P = 1 := by
  obtain ⟨α, β, hαβ, rfl⟩ := exists_eq_pow_of_norm_sq_eq hN hV hne h
  exact supDensity_pow N hαβ

/-- The geometric step: if `μ = μ₀` on `(t₁, t₂)`, then the gradient of `log u` is a function of `u`
in the set `{t₁ < u < t₂}`. Since the degree is less than `N`, `u` tends to `0` at infinity. -/
theorem norm_sq_eq_of_superlevel_eq (hP : P.natDegree < N) {t₁ t₂ : ℝ} (h0 : 0 < t₁)
    (heq : ∀ t ∈ Ioo t₁ t₂, superlevel N P t = modelSuperlevel N t) :
    ∀ z, density N P z ∈ Ioo t₁ t₂ →
      ‖(1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z‖ ^ 2 =
        N ^ 2 * (density N P z ^ (-(1 / (N : ℝ))) - 1) :=
  fun _ hz ↦ norm_sq_eq_of_superlevel_eq_aux h0 (hz.1.trans hz.2) heq hP hz

/-- The coefficient of `z^N` of a rotated polynomial. -/
private lemma coeff_rotatePolynomial_top {a b w : ℂ} (ha : a = w * -conj b) (hP : P.natDegree ≤ N) :
    (rotatePolynomial a b N P).coeff N = (-conj b) ^ N * P.eval w := by
  rw [rotatePolynomial, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (C a * X + C b).natDegree ≤ 1 := by compute_degree
  have h2 : (C (-conj b) * X + C (conj a)).natDegree ≤ 1 := by compute_degree
  have h3 := natDegree_pow_le_of_le k h1
  have h4 := natDegree_pow_le_of_le (N - k) h2
  have h5 := coeff_mul_add_eq_of_natDegree_le h3 h4
  rw [mul_one, mul_one, Nat.add_sub_cancel' hk'] at h5
  have h6 := coeff_pow_of_natDegree_le (m := k) h1
  have h7 := coeff_pow_of_natDegree_le (m := N - k) h2
  rw [mul_one] at h6 h7
  rw [mul_assoc, coeff_C_mul, h5, h6, h7]
  have e : (-conj b) ^ N = (-conj b) ^ k * (-conj b) ^ (N - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  simp only [coeff_add, coeff_C_mul_X, coeff_C_succ, ite_true, add_zero]
  rw [ha, mul_pow, e]
  ring

/-- A rotation lowers the degree below `N`, without changing `T` and `μ`. -/
private lemma exists_natDegree_lt (hN : N ≠ 0) (hP : P.natDegree ≤ N) :
    ∃ Q : ℂ[X], Q.natDegree < N ∧ supDensity N Q = supDensity N P ∧
      superlevel N Q = superlevel N P := by
  rcases hP.lt_or_eq with hlt | heq
  · exact ⟨P, hlt, rfl, rfl⟩
  have hdeg : P.degree ≠ 0 := by
    intro h
    exact hN (by rw [← heq, natDegree_eq_zero_iff_degree_le_zero.2 h.le])
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root P hdeg
  set c : ℝ := √(1 + ‖w‖ ^ 2)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  set b : ℂ := (c : ℂ)⁻¹ with hb
  have hbn : ‖b‖ = c⁻¹ := by rw [hb, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  set a : ℂ := w * -conj b with ha
  have hunit : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have e : c ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [ha, norm_mul, norm_neg, RCLike.norm_conj, hbn]
    field_simp
    linear_combination -e
  set Q := rotatePolynomial a b N P with hQ
  have hR : ∀ j, (![P] j).natDegree ≤ N := fun j ↦ by simpa using hP
  have e : (fun j ↦ rotatePolynomial a b N (![P] j)) = ![Q] := by
    funext j
    fin_cases j
    rfl
  refine ⟨Q, lt_of_le_of_ne (natDegree_rotatePolynomial_le _ _ _ _) fun h ↦ ?_, ?_, ?_⟩
  · have h0 : Q.coeff N = 0 := by
      rw [hQ, coeff_rotatePolynomial_top ha hP, hw.eq_zero, mul_zero]
    rw [← h, coeff_natDegree, leadingCoeff_eq_zero] at h0
    exact hN (by rw [← h, h0, natDegree_zero])
  · have := famSup_rotate hunit hR
    rwa [e, famSup_single, famSup_single] at this
  · have h1 := famDensity_rotate hunit hR
    rw [e] at h1
    have := famSuperlevel_congr hunit h1
    rwa [famSuperlevel_single, famSuperlevel_single] at this

/-- If `T < 1`, then `μ` and `μ₀` are not equal on any interval of `(0, ∞)`. -/
theorem exists_superlevel_ne (hN : N ≠ 0) (hP : P.natDegree ≤ N) (hT : supDensity N P < 1)
    {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂) :
    ∃ t ∈ Ioo t₁ t₂, superlevel N P t ≠ modelSuperlevel N t := by
  by_contra! heq
  obtain ⟨Q, hQ, hQT, hQμ⟩ := exists_natDegree_lt hN hP
  rw [← hQT] at hT
  rw [← hQμ] at heq
  -- `t₂ ≤ T`
  have h2T : t₂ ≤ supDensity N Q := by
    by_contra hlt
    obtain ⟨t, ht, ht1⟩ := (Ioo_infinite (max_lt h12 (not_le.1 hlt))).exists_notMem_finset {1}
    have htI : t ∈ Ioo t₁ t₂ := ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
    have ht0 : 0 < t := h0.trans htI.1
    have hμ : superlevel N Q t = 0 := by
      have : {z | t < density N Q z} = ∅ := by
        refine eq_empty_of_forall_notMem fun z (hz : t < _) ↦ ?_
        have hb : BddAbove (range (density N Q)) := by
          obtain ⟨C', hC⟩ := exists_density_le_div hQ
          have h0C : 0 ≤ C' := by
            have h1 := (density_nonneg N Q 0).trans (hC 0)
            simpa using h1
          exact ⟨C', forall_mem_range.2 fun w ↦ (hC w).trans
            (div_le_self h0C (le_add_of_nonneg_right (sq_nonneg _)))⟩
        exact (hz.trans_le ((le_ciSup hb z).trans ((le_max_right _ _).trans_lt ht.1).le)).false
      rw [superlevel, this, measureReal_empty]
    have h3 := heq t htI
    rw [hμ, modelSuperlevel, eq_comm, sub_eq_zero] at h3
    refine ht1 (Finset.mem_singleton.2 ?_)
    have h4 := congrArg (· ^ N) h3
    simp only [one_pow, one_div, Real.rpow_inv_natCast_pow ht0.le hN] at h4
    exact h4.symm
  -- a point of `{t₁ < u < t₂}`
  obtain ⟨m, hm1, hm2⟩ := exists_between h12
  obtain ⟨z₁, hz₁⟩ := exists_lt_of_lt_ciSup (show m < ⨆ z, density N Q z from
    hm2.trans_le h2T)
  obtain ⟨z₂, hz₂⟩ := ((tendsto_density_cocompact hQ).eventually
    (Iio_mem_nhds (h0.trans hm1))).exists
  obtain ⟨z, hz⟩ := intermediate_value_univ z₂ z₁ (continuous_density N Q) ⟨hz₂.le, hz₁.le⟩
  have hV : IsOpen {z | density N Q z ∈ Ioo t₁ t₂} :=
    isOpen_Ioo.preimage (continuous_density N Q)
  have h1 := supDensity_eq_one_of_norm_sq_eq (P := Q) hN hV
    ⟨z, show density N Q z ∈ Ioo t₁ t₂ by rw [hz]; exact ⟨hm1, hm2⟩⟩ fun w hw ↦ by
      refine ⟨fun h ↦ ?_, norm_sq_eq_of_superlevel_eq hQ h0 heq w hw⟩
      have := h0.trans hw.1
      rw [density, h, norm_zero, zero_pow two_ne_zero, zero_div] at this
      exact this.false
  exact hT.ne h1

end ConcStab
