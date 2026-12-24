/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Basic
public import ConcStab.Profile
import ConcStab.Isoperimetry.Sphere

/-!
# The isoperimetric inequality and the distribution function

The first part of Lemma 2.2, for families: `(1 - μ(t)) / t^(1/N)` does not decrease. The proof uses
the isoperimetric inequality of the sphere, through the comparison theorem of the formalization of
MR4929479 (folder `Monotonicity/`), applied to `∑ |P_j|² / (1 + |z|²)^s` with `s > N` real; then
`s → N`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold Polynomial AnalysisToolkit
  Monotonicity
open scoped ContDiff ComplexConjugate ENNReal Topology Manifold

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]}

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### The function `u_s` on the sphere -/

/-- The function `u_s = u (1 + |z|²)^(N - s) = ∑ |P_j|² / (1 + |z|²)^s`, for a real `s`. -/
private noncomputable def powDensity (N : ℕ) (R : Fin k → ℂ[X]) (s : ℝ) (z : ℂ) : ℝ :=
  famDensity N R z * (1 + ‖z‖ ^ 2) ^ (-(s - N))

private lemma powDensity_nonneg (N : ℕ) (R : Fin k → ℂ[X]) (s : ℝ) (z : ℂ) :
    0 ≤ powDensity N R s z :=
  mul_nonneg (famDensity_nonneg N R z) (by positivity)

private lemma continuous_powDensity (N : ℕ) (R : Fin k → ℂ[X]) (s : ℝ) :
    Continuous (powDensity N R s) :=
  (continuous_famDensity N R).mul
    (Continuous.rpow_const (by fun_prop) fun z ↦ Or.inl (by positivity))

private lemma powDensity_le (hR : IsNormalizedFamily N R) (s : ℝ) (z : ℂ) :
    powDensity N R s z ≤ (1 + ‖z‖ ^ 2) ^ (-(s - N)) :=
  mul_le_of_le_one_left (by positivity) (hR.density_le_one z)

private lemma powDensity_le_famDensity {s : ℝ} (hs : (N : ℝ) ≤ s) (z : ℂ) :
    powDensity N R s z ≤ famDensity N R z :=
  mul_le_of_le_one_right (famDensity_nonneg N R z)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))

/-- `u_s` on the sphere, `0` at the pole. -/
private noncomputable def powSphere (N : ℕ) (R : Fin k → ℂ[X]) (s : ℝ)
    (x : Metric.sphere (0 : ℝ³) 1) : ℝ :=
  if x.val 2 = 1 then 0 else powDensity N R s (stereoSphere x)

private lemma continuous_powSphere (hR : IsNormalizedFamily N R) {s : ℝ} (hs : (N : ℝ) < s) :
    Continuous (powSphere N R s) := by
  have hc : Continuous fun x : Metric.sphere (0 : ℝ³) 1 ↦ x.val 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtypeVal
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.val 2 = 1
  swap
  · have hne : ∀ᶠ y : Metric.sphere (0 : ℝ³) 1 in 𝓝 x, y.val 2 ≠ 1 :=
      hc.continuousAt.eventually_ne hx
    refine ((continuous_powDensity N R s).continuousAt.comp (continuousAt_stereoSphere hx)).congr
      (hne.mono fun y hy ↦ ?_)
    simp only [powSphere, hy, ite_false, Function.comp_apply]
  · have h0 : Tendsto (fun y : Metric.sphere (0 : ℝ³) 1 ↦ ((1 - y.val 2) / 2) ^ (s - N))
        (𝓝 x) (𝓝 0) := by
      have := (((continuous_const (y := (1 : ℝ))).sub hc).div_const 2).rpow_const
        (p := s - N) fun _ ↦ Or.inr (by linarith)
      have := this.tendsto x
      simpa [hx, Real.zero_rpow (sub_pos.2 hs).ne'] using this
    rw [ContinuousAt, show powSphere N R s x = 0 by simp [powSphere, hx]]
    refine squeeze_zero (fun y ↦ ?_) (fun y ↦ ?_) h0
    · unfold powSphere
      split_ifs
      exacts [le_rfl, powDensity_nonneg _ _ _ _]
    · unfold powSphere
      split_ifs with hy
      · exact Real.rpow_nonneg (by linarith [sphere_apply_two_le y]) _
      · have hy' : 1 - y.val 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
        refine (powDensity_le hR s _).trans_eq ?_
        rw [one_add_norm_sq_stereoSphere y hy', Real.rpow_neg_eq_inv_rpow, inv_div]

/-- The area of `{u_s ≥ t}` on the sphere. -/
private lemma volume_le_powSphere (N : ℕ) (R : Fin k → ℂ[X]) (s t : ℝ) :
    volumeMeasure (𝓡 2) (Metric.sphere (0 : ℝ³) 1) {x | t ≤ powSphere N R s x} =
      ENNReal.ofReal (4 * Real.pi) * chordalMeasure {z | t ≤ powDensity N R s z} := by
  have hA : MeasurableSet {z | t ≤ powDensity N R s z} :=
    measurableSet_le measurable_const (continuous_powDensity N R s).measurable
  have h0 : volumeMeasure (𝓡 2) (Metric.sphere (0 : ℝ³) 1) (stereoSphere ⁻¹' {0}) = 0 := by
    have hn : NullSingletonClass chordalMeasure := by
      unfold chordalMeasure
      exact nullSingletonClass_withDensity _
    rw [volumeMeasure_preimage_stereoSphere (measurableSet_singleton _), measure_singleton,
      mul_zero]
  rw [← volumeMeasure_preimage_stereoSphere hA]
  refine measure_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  have h2 : x.val 2 ≠ 1 := fun h ↦ hx (by simp [stereoSphere, h])
  change t ≤ powSphere N R s x ↔ t ≤ powDensity N R s (stereoSphere x)
  rw [powSphere, ite_eq_right h2]

/-- Off the pole and the common zeros, `u_s = e^(2 v_s)`. -/
private lemma powSphere_eq_exp (s : ℝ) {x : Metric.sphere (0 : ℝ³) 1} (hx : x.val 2 ≠ 1)
    (hfx : famSq R (stereoSphere x) ≠ 0) :
    powSphere N R s x = Real.exp (2 * liftAmbient (halfLogSq R) (s / 2) x) := by
  have h1 : (0 : ℝ) < 1 + ‖stereoSphere x‖ ^ 2 := by positivity
  have hF : 0 < famSq R (stereoSphere x) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfx.symm
  rw [powSphere, ite_eq_right hx, powDensity, famDensity_eq_famSq_div,
    liftAmbient_coe _ _ _ (sub_ne_zero.2 (Ne.symm hx)), halfLogSq, Real.rpow_def_of_pos h1,
    show 2 * (Real.log (famSq R (stereoSphere x)) / 2 -
      s / 2 * Real.log (1 + ‖stereoSphere x‖ ^ 2)) =
      Real.log (famSq R (stereoSphere x)) - N * Real.log (1 + ‖stereoSphere x‖ ^ 2) +
      Real.log (1 + ‖stereoSphere x‖ ^ 2) * -(s - N) by ring,
    Real.exp_add, Real.exp_sub, Real.exp_log hF, Real.exp_natCast_mul, Real.exp_log h1]

private lemma of_powSphere_pos (s : ℝ) {x : Metric.sphere (0 : ℝ³) 1}
    (h0 : 0 < powSphere N R s x) : x.val 2 ≠ 1 ∧ famSq R (stereoSphere x) ≠ 0 := by
  have hx : x.val 2 ≠ 1 := fun h ↦ by simp [powSphere, h] at h0
  refine ⟨hx, fun h ↦ ?_⟩
  simp [powSphere, hx, powDensity, famDensity_eq_famSq_div, h] at h0

/-- The superlevel sets of `v_s` are those of `u_s`. -/
private lemma setOf_le_liftAmbient (s t : ℝ) :
    {x ∈ {x : Metric.sphere (0 : ℝ³) 1 | x.val 2 ≠ 1 ∧ famSq R (stereoSphere x) ≠ 0} |
        t ≤ (liftAmbient (halfLogSq R) (s / 2) ∘ (↑)) x} =
      {x | Real.exp (2 * t) ≤ powSphere N R s x} := by
  ext x
  simp only [mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨⟨hx, hfx⟩, ht⟩
    rw [powSphere_eq_exp s hx hfx, Real.exp_le_exp]
    linarith
  · intro ht
    obtain ⟨hx, hfx⟩ := of_powSphere_pos s ((Real.exp_pos _).trans_le ht)
    rw [powSphere_eq_exp s hx hfx, Real.exp_le_exp] at ht
    exact ⟨⟨hx, hfx⟩, by linarith⟩

/-- The assumptions of the comparison theorem for `v_s = (log u_s) / 2`. -/
private lemma isSuperlevelAdmissible_powSphere (hR : IsNormalizedFamily N R) {s : ℝ}
    (hs : (N : ℝ) < s) :
    IsSuperlevelAdmissible (𝓡 2)
      (liftAmbient (halfLogSq R) (s / 2) ∘ (↑) : Metric.sphere (0 : ℝ³) 1 → ℝ)
      {x | x.val 2 ≠ 1 ∧ famSq R (stereoSphere x) ≠ 0} ⊥ (s / 2) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hgc := continuous_powSphere hR hs
  have hD : ∀ x : Metric.sphere (0 : ℝ³) 1, x.val 2 ≠ 1 → 1 - x.val 2 ≠ 0 :=
    fun x hx ↦ sub_ne_zero.2 (Ne.symm hx)
  have hopen : IsOpen {x : Metric.sphere (0 : ℝ³) 1 |
      x.val 2 ≠ 1 ∧ famSq R (stereoSphere x) ≠ 0} := by
    have : {x : Metric.sphere (0 : ℝ³) 1 | x.val 2 ≠ 1 ∧ famSq R (stereoSphere x) ≠ 0} =
        {x | 0 < powSphere N R s x} := by
      ext x
      refine ⟨fun h ↦ ?_, of_powSphere_pos s⟩
      change 0 < powSphere N R s x
      rw [powSphere_eq_exp s h.1 h.2]
      exact Real.exp_pos _
    rw [this]
    exact isOpen_lt continuous_const hgc
  have hG : ∀ x : Metric.sphere (0 : ℝ³) 1, famSq R (stereoSphere x) ≠ 0 →
      ContDiffAt ℝ 2 (halfLogSq R) (stereoCoord x) := fun x hx ↦
    contDiffAt_halfLogSq R (n := 2) (by rwa [stereoCoord_eq_stereoSphere])
  refine ⟨hopen, fun x hx ↦ ?_, fun t _ ↦ ?_, fun x hx _ ↦ ?_⟩
  · have h1 : ContDiffAt ℝ 2 (liftAmbient (halfLogSq R) (s / 2)) x :=
      contDiffAt_liftAmbient _ (ne_zero_of_mem_unit_sphere x)
        (by rw [norm_eq_of_mem_sphere x]; exact hD x hx.1) (hG x hx.2)
    exact (h1.contMDiffAt.comp x (contMDiff_coe_sphere (m := 2) x)).contMDiffWithinAt
  · rw [setOf_le_liftAmbient]
    exact (isClosed_le continuous_const hgc).isCompact
  · obtain ⟨κ, hκ, h⟩ := laplaceBeltrami_liftAmbient (s / 2) x (hD x hx.1) (hG x hx.2)
    rw [laplacian_eq_laplaceBeltrami, h]
    have := mul_nonneg hκ (laplacian_halfLogSq_nonneg R
      (z := stereoCoord x) (by rw [stereoCoord_eq_stereoSphere]; exact hx.2))
    linarith

/-! ### The comparison, for `s > N` -/

/-- The distribution function of `u_s`. -/
private noncomputable def powSuperlevel (N : ℕ) (R : Fin k → ℂ[X]) (s t : ℝ) : ℝ :=
  chordalMeasure.real {z | t < powDensity N R s z}

/-- If `0 < t < sup u_s`, then `0 < m{u_s ≥ t} < 1`. -/
private lemma powMass_mem (hR : IsNormalizedFamily N R) {s : ℝ} (hs : (N : ℝ) < s) {t : ℝ}
    (ht : 0 < t) (h2 : ∃ z, t < powDensity N R s z) :
    0 < chordalMeasure.real {z | t ≤ powDensity N R s z} ∧
      chordalMeasure.real {z | t ≤ powDensity N R s z} < 1 := by
  have hopen : chordalMeasure.IsOpenPosMeasure :=
    Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume)
      (withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun z ↦ by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        positivity))
  constructor
  · obtain ⟨z, hz⟩ := h2
    have hpos : 0 < chordalMeasure {z | t < powDensity N R s z} :=
      (isOpen_lt continuous_const (continuous_powDensity N R s)).measure_pos _ ⟨z, hz⟩
    exact ENNReal.toReal_pos (hpos.trans_le
      (measure_mono fun w (hw : t < _) ↦ hw.le)).ne' (measure_ne_top _ _)
  have hne : {z | powDensity N R s z < t}.Nonempty := by
    have h : Tendsto (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(s - N))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.2 hs)).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
    obtain ⟨r, hr⟩ := (h.eventually (Iio_mem_nhds ht)).exists
    refine ⟨(r : ℂ), (powDensity_le hR s _).trans_lt ?_⟩
    simpa using hr
  have hpos : 0 < chordalMeasure.real {z | powDensity N R s z < t} :=
    ENNReal.toReal_pos ((isOpen_lt (continuous_powDensity N R s) continuous_const).measure_pos
      chordalMeasure hne).ne' (measure_ne_top _ _)
  have hc : {z | powDensity N R s z < t} = {z | t ≤ powDensity N R s z}ᶜ := by
    ext z
    simp
  rw [hc, probReal_compl_eq_one_sub
    (measurableSet_le measurable_const (continuous_powDensity N R s).measurable)] at hpos
  linarith

/-- The distribution function of `v_s`. -/
private lemma superlevelVolume_liftAmbient (N : ℕ) (R : Fin k → ℂ[X]) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    superlevelVolume (𝓡 2)
      (liftAmbient (halfLogSq R) (s / 2) ∘ (↑) : Metric.sphere (0 : ℝ³) 1 → ℝ)
      {x | x.val 2 ≠ 1 ∧ famSq R (stereoSphere x) ≠ 0} (Real.log t / 2) =
      4 * Real.pi * chordalMeasure.real {z | t ≤ powDensity N R s z} := by
  rw [superlevelVolume, setOf_le_liftAmbient (N := N), mul_div_cancel₀ _ two_ne_zero,
    Real.exp_log ht, volume_le_powSphere N R s t, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- The comparison theorem for the sets `{u_s ≥ t}`. -/
private lemma one_sub_le_div_of_lt (hR : IsNormalizedFamily N R) {s : ℝ} (hs : (N : ℝ) < s)
    {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ < t₂) (h2 : ∃ z, t₂ < powDensity N R s z) :
    (1 - chordalMeasure.real {z | t₁ ≤ powDensity N R s z}) / t₁ ^ (1 / s) ≤
      (1 - chordalMeasure.real {z | t₂ ≤ powDensity N R s z}) / t₂ ^ (1 / s) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs0 : 0 < s := (Nat.cast_nonneg N).trans_lt hs
  have h02 : 0 < t₂ := h1.trans h12
  set M : ℝ → ℝ := fun t ↦ chordalMeasure.real {z | t ≤ powDensity N R s z} with hM
  obtain ⟨hM2, hM2'⟩ : 0 < M t₂ ∧ M t₂ < 1 := powMass_mem hR hs h02 h2
  set τ₁ : ℝ := Real.log t₁ / 2 with hτ₁
  set τ₂ : ℝ := Real.log t₂ / 2 with hτ₂
  have hτ : τ₁ < τ₂ := by
    have := Real.log_lt_log h1 h12
    simp only [hτ₁, hτ₂]
    linarith
  have hexp : ∀ t : ℝ, 0 < t → Real.exp (2 * (Real.log t / 2) / s) = t ^ (1 / s) := by
    intro t ht
    rw [Real.rpow_def_of_pos ht]
    congr 1
    ring
  set κ : ℝ := (1 - M t₂) / t₂ ^ (1 / s) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (Real.rpow_pos_of_pos h02 _)
  have hκ2 : κ * Real.exp (2 * τ₂ / s) = 1 - M t₂ := by
    rw [hτ₂, hexp t₂ h02, hκ, div_mul_cancel₀ _ (Real.rpow_pos_of_pos h02 _).ne']
  set g : ℝ → ℝ := fun τ ↦ 4 * Real.pi * (1 - κ * Real.exp (2 * τ / s)) with hg
  have h4 : 0 < 4 * Real.pi := by positivity
  have hgmem : ∀ τ ∈ Icc τ₁ τ₂, 0 < 1 - κ * Real.exp (2 * τ / s) ∧
      1 - κ * Real.exp (2 * τ / s) < 1 := by
    intro τ hτ'
    have hle : κ * Real.exp (2 * τ / s) ≤ 1 - M t₂ := by
      rw [← hκ2]
      gcongr
      exact hτ'.2
    exact ⟨by linarith, by linarith [mul_pos hκ0 (Real.exp_pos (2 * τ / s))]⟩
  have hode : IsODESolution (fun x ↦ 4 * Real.pi * x - x ^ 2) (s / 2) g (Icc τ₁ τ₂) := by
    intro τ hτ'
    have hd := ((((((hasDerivAt_id τ).const_mul 2).div_const s).exp).const_mul κ).const_sub
      1).const_mul (4 * Real.pi)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp only [hg, id_eq]
    have := (hgmem τ hτ').1.ne'
    have := Real.pi_ne_zero
    have := hs0.ne'
    field_simp
    ring
  have hcmp := IsSuperlevelAdmissible.isODESolution_le isoperimetricInequality_sphere_roundMetric
    (half_pos hs0) (isSuperlevelAdmissible_powSphere hR hs) (EReal.bot_lt_coe _) hτ hode
    (fun τ hτ' ↦ ⟨mul_pos h4 (hgmem τ hτ').1, by
      rw [volumeMeasure_sphere_univ, ENNReal.ofReal_lt_ofReal_iff h4]
      exact mul_lt_of_lt_one_right h4 (hgmem τ hτ').2⟩) (by
      rw [hτ₂, superlevelVolume_liftAmbient N R s h02, ← hτ₂]
      simp only [hg, hM, hκ2, sub_sub_cancel, le_refl])
  rw [hτ₁, superlevelVolume_liftAmbient N R s h1, ← hτ₁] at hcmp
  have h5 : 1 - M t₁ ≤ κ * Real.exp (2 * τ₁ / s) := by
    have := le_of_mul_le_mul_left hcmp h4
    linarith
  rw [hτ₁, hexp t₁ h1] at h5
  exact (div_le_iff₀ (Real.rpow_pos_of_pos h1 _)).2 h5

/-- The comparison for the distribution function of `u_s`. -/
private lemma one_sub_powSuperlevel_div_le (hR : IsNormalizedFamily N R) {s : ℝ}
    (hs : (N : ℝ) < s) {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ < t₂)
    (h2 : ∃ z, t₂ < powDensity N R s z) :
    (1 - powSuperlevel N R s t₁) / t₁ ^ (1 / s) ≤
      (1 - powSuperlevel N R s t₂) / t₂ ^ (1 / s) := by
  obtain ⟨z, hz⟩ := h2
  set δ : ℕ → ℝ := fun n ↦ (powDensity N R s z - t₂) / (n + 2)
  have hδ0 : ∀ n, 0 < δ n := fun n ↦ div_pos (sub_pos.2 hz) (by positivity)
  have hδt : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hδa : Antitone δ := fun m n h ↦
    div_le_div_of_nonneg_left (sub_pos.2 hz).le (by positivity) (by gcongr)
  have hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦
      (1 - chordalMeasure.real {z | t + δ n ≤ powDensity N R s z}) / (t + δ n) ^ (1 / s)) atTop
      (𝓝 ((1 - powSuperlevel N R s t) / t ^ (1 / s))) := by
    intro t ht
    have hU : ⋃ n, {z | t + δ n ≤ powDensity N R s z} = {z | t < powDensity N R s z} := by
      ext w
      simp only [mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ by linarith [hδ0 n], fun hw ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hδt.eventually (Iio_mem_nhds (sub_pos.2 hw))).exists
      exact ⟨n, by linarith [mem_Iio.1 hn]⟩
    have hm : Monotone fun n ↦ {z | t + δ n ≤ powDensity N R s z} := fun m n h w hw ↦
      le_trans (by gcongr; exact hδa h) (show t + δ m ≤ _ from hw)
    have hμ := tendsto_measure_iUnion_atTop (μ := chordalMeasure) hm
    rw [hU] at hμ
    have hμ' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hμ
    have htδ : Tendsto (fun n ↦ t + δ n) atTop (𝓝 t) := by
      simpa using hδt.const_add t
    exact (hμ'.const_sub 1).div (htδ.rpow_const (Or.inl ht.ne'))
      (Real.rpow_pos_of_pos ht _).ne'
  refine le_of_tendsto_of_tendsto' (hlim t₁ h1) (hlim t₂ (h1.trans h12)) fun n ↦ ?_
  refine one_sub_le_div_of_lt hR hs (add_pos h1 (hδ0 n)) (by linarith) ⟨z, ?_⟩
  have : δ n < powDensity N R s z - t₂ :=
    div_lt_self (sub_pos.2 hz) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

/-! ### The limit `s → N` -/

/-- The integrated form of (26): `(1 - μ(t)) / t^(1/N)` does not decrease on `(0, T)`. -/
theorem IsNormalizedFamily.monotoneOn_one_sub_div (hN : N ≠ 0) (hR : IsNormalizedFamily N R) :
    MonotoneOn (fun t ↦ (1 - famSuperlevel N R t) / t ^ (1 / (N : ℝ))) (Ioo 0 (famSup N R)) := by
  intro t₁ h1 t₂ h2 h12
  rcases h12.eq_or_lt with rfl | h12
  · exact le_rfl
  set σ : ℕ → ℝ := fun n ↦ N + 1 / (n + 1) with hσ
  have hσN : ∀ n, (N : ℝ) < σ n := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    simp only [hσ]
    linarith
  have hσt : Tendsto σ atTop (𝓝 (N : ℝ)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (N : ℝ)
    rwa [add_zero] at this
  have hσa : Antitone σ := fun m n h ↦ by
    simp only [hσ]
    gcongr
  have hmono : ∀ z, Monotone fun n ↦ powDensity N R (σ n) z := fun z m n h ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (famDensity_nonneg N R z)
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
      (by linarith [hσa h])
  have hpt : ∀ z, Tendsto (fun n ↦ powDensity N R (σ n) z) atTop (𝓝 (famDensity N R z)) := by
    intro z
    have h0 : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have := ((Real.continuousAt_const_rpow (b := 0) h0).tendsto.comp
      (show Tendsto (fun n ↦ -(σ n - N)) atTop (𝓝 0) by
        simpa using (hσt.sub_const (N : ℝ)).neg)).const_mul (famDensity N R z)
    simpa [powDensity, Function.comp_def] using this
  have hex : ∀ t, ∀ z, t < famDensity N R z → ∀ᶠ n in atTop, t < powDensity N R (σ n) z :=
    fun t z h ↦ (hpt z).eventually (Ioi_mem_nhds h)
  have hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦
      (1 - powSuperlevel N R (σ n) t) / t ^ (1 / σ n)) atTop
      (𝓝 ((1 - famSuperlevel N R t) / t ^ (1 / (N : ℝ)))) := by
    intro t ht
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hU : ⋃ n, {z | t < powDensity N R (σ n) z} = {z | t < famDensity N R z} := by
      ext z
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ hn.trans_le (powDensity_le_famDensity (hσN n).le z),
        fun hz ↦ (hex t z hz).exists⟩
    have hm : Monotone fun n ↦ {z | t < powDensity N R (σ n) z} := fun m n h z hz ↦
      lt_of_lt_of_le (show t < _ from hz) (hmono z h)
    have hμ := tendsto_measure_iUnion_atTop (μ := chordalMeasure) hm
    rw [hU] at hμ
    have hμ' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hμ
    have hpow : Tendsto (fun n ↦ t ^ (1 / σ n)) atTop (𝓝 (t ^ (1 / (N : ℝ)))) :=
      (Real.continuousAt_const_rpow ht.ne').tendsto.comp (tendsto_const_nhds.div hσt hN')
    exact (hμ'.const_sub 1).div hpow (Real.rpow_pos_of_pos ht _).ne'
  obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup (show t₂ < ⨆ z, famDensity N R z from h2.2)
  refine le_of_tendsto_of_tendsto (hlim t₁ h1.1) (hlim t₂ h2.1) ?_
  filter_upwards [hex t₂ z hz] with n hn
  exact one_sub_powSuperlevel_div_le hR (hσN n) h1.1 h12 ⟨z, hn⟩

/-- The distribution function of a normalized family is a profile. -/
theorem IsNormalizedFamily.isProfile (hN : N ≠ 0) (hR : IsNormalizedFamily N R) :
    IsProfile N (famSuperlevel N R) (famSup N R) where
  ne_zero := hN
  mem_Ioc := hR.famSup_mem
  antitone _ _ h := measureReal_mono fun _ (hz : _ < _) ↦ h.trans_lt hz
  nonneg _ := measureReal_nonneg
  le_one _ := measureReal_le_one
  eq_zero t ht := by
    have : {z | t < famDensity N R z} = ∅ :=
      eq_empty_of_forall_notMem fun z (hz : t < _) ↦
        (hz.trans_le ((hR.density_le_famSup z).trans ht)).false
    rw [famSuperlevel, this, measureReal_empty]
  monotoneOn := hR.monotoneOn_one_sub_div hN
  integral_eq := by
    have h := hR.setIntegral_density univ
    rw [setIntegral_univ, hR.integral_density] at h
    simp only [inter_univ] at h
    exact h.symm

end ConcStab
