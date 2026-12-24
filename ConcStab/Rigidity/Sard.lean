/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# An elementary Sard lemma

The critical values of a function `V : ℂ → ℝ` of class `C²` whose Laplacian does not vanish at the
critical points are a null set: near a critical point the critical set lies on a curve `V_e = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Module
open scoped ContDiff ENNReal Topology ComplexConjugate

namespace ConcStab

/-- Near a point where `∂²V/∂e²` does not vanish, `|e| = 1`, the critical values are a
null set. -/
private lemma exists_nhds_volume_image_critical {V : ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hV : ContDiffOn ℝ 2 V W) {z₀ e : ℂ} (hz₀ : z₀ ∈ W)
    (he : e * conj e = 1) (hB : fderiv ℝ (fderiv ℝ V) z₀ e e ≠ 0) :
    ∃ t ∈ 𝓝 z₀, volume (V '' ({z ∈ W | fderiv ℝ V z = 0} ∩ t)) = 0 := by
  have hV0 : ContDiffAt ℝ 2 V z₀ := hV.contDiffAt (hW.mem_nhds hz₀)
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ V) z₀ := hV0.fderiv_right (m := 1) (by norm_num)
  set f : ℂ → ℝ := fun z ↦ fderiv ℝ V z e with hf
  have hf1 : ContDiffAt ℝ 1 f z₀ := hfd.clm_apply contDiffAt_const
  have hfD : HasFDerivAt f ((fderiv ℝ (fderiv ℝ V) z₀).flip e) z₀ := by
    have := (hfd.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const e z₀)
    simpa using this
  -- the coordinate `y` along `i e`, and the map `Φ = f + i y`
  set π : ℂ →L[ℝ] ℝ := Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (conj e))
  have hπa : ∀ z, π z = (z * conj e).im := fun z ↦ rfl
  set Φ : ℂ → ℂ := fun z ↦ (f z : ℂ) + (π z : ℂ) * Complex.I with hΦ
  have hΦ1 : ContDiffAt ℝ 1 Φ z₀ :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ hf1).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ π.contDiff.contDiffAt).mul
        contDiffAt_const)
  have hΦD : HasFDerivAt Φ
      (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ V) z₀).flip e) +
        ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp (Complex.ofRealCLM.comp π)) z₀ := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp z₀ hfD).add ?_
    exact ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).hasFDerivAt.comp z₀
      (Complex.ofRealCLM.comp π).hasFDerivAt
  set D := Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ V) z₀).flip e) +
    ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp (Complex.ofRealCLM.comp π)
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun h hh ↦ ?_
    have hDa : D h = ((fderiv ℝ (fderiv ℝ V) z₀ h e : ℝ) : ℂ) + (π h : ℂ) * Complex.I := rfl
    rw [hDa] at hh
    have h1 := congrArg Complex.re hh
    have h2 := congrArg Complex.im hh
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.zero_re, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_add, Complex.zero_im] at h1 h2
    have hh' : h = ((h * conj e).re : ℝ) • e := by
      have h3 : h * conj e = ((h * conj e).re : ℂ) :=
        Complex.ext (by simp) (by rw [Complex.ofReal_im, ← hπa, h2])
      rw [Complex.real_smul, ← h3, mul_assoc, mul_comm (conj e), he, mul_one]
    rw [hh', map_smul, smul_apply, smul_eq_mul, mul_eq_zero] at h1
    rw [hh', h1.resolve_right hB, zero_smul]
  set E : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hDinj).toContinuousLinearEquiv
  have hΦE : HasFDerivAt Φ (E : ℂ →L[ℝ] ℂ) z₀ := by
    have : (E : ℂ →L[ℝ] ℂ) = D := by
      ext x
      rfl
    rw [this]
    exact hΦD
  set h := hΦ1.toOpenPartialHomeomorph Φ hΦE one_ne_zero
  have hhc : (h : ℂ → ℂ) = Φ := hΦ1.toOpenPartialHomeomorph_coe hΦE one_ne_zero
  have hz₀s : z₀ ∈ h.source := hΦ1.mem_toOpenPartialHomeomorph_source hΦE one_ne_zero
  set Ψ := h.symm with hΨ
  have hΨ1 : ContDiffAt ℝ 1 Ψ (Φ z₀) := hΦ1.to_localInverse hΦE one_ne_zero
  obtain ⟨T, hTs, hTo, hzT⟩ := _root_.mem_nhds_iff.1 (hΨ1.eventually (by simp))
  set t : Set ℂ := h.source ∩ h ⁻¹' (T ∩ h.target)
  have hto : IsOpen t := h.isOpen_inter_preimage (hTo.inter h.open_target)
  have hz₀t : z₀ ∈ t := by
    refine ⟨hz₀s, ?_, h.map_source hz₀s⟩
    rw [hhc]
    exact hzT
  refine ⟨t, hto.mem_nhds hz₀t, ?_⟩
  set γ : ℝ → ℂ := fun y ↦ Ψ ((y : ℂ) * Complex.I) with hγ
  set Y : Set ℝ := {y | (y : ℂ) * Complex.I ∈ T ∩ h.target ∧
    γ y ∈ {z ∈ W | fderiv ℝ V z = 0}}
  have hsub : V '' ({z ∈ W | fderiv ℝ V z = 0} ∩ t) ⊆ (V ∘ γ) '' Y := by
    rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩
    have hΦz : Φ z = (π z : ℂ) * Complex.I := by
      simp [hΦ, hf, hz.2]
    have hγz : γ (π z) = z := by
      simp only [hγ, hΨ, ← hΦz, ← hhc]
      exact h.left_inv hzt.1
    refine ⟨π z, ⟨?_, ?_⟩, ?_⟩
    · rw [← hΦz, ← hhc]
      exact hzt.2
    · rw [hγz]
      exact hz
    · rw [Function.comp_apply, hγz]
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun y hy ↦ ?_) (fun y _ ↦ ?_)
  · have hΨd : DifferentiableAt ℝ Ψ ((y : ℂ) * Complex.I) :=
      (hTs hy.1.1 : ContDiffAt ℝ 1 Ψ _).differentiableAt one_ne_zero
    have hγd : DifferentiableAt ℝ γ y :=
      hΨd.comp y (Complex.ofRealCLM.differentiableAt.mul_const _)
    have hVd : HasFDerivAt V (0 : ℂ →L[ℝ] ℝ) (γ y) := by
      have := ((hV.contDiffAt (hW.mem_nhds hy.2.1)).differentiableAt (by simp)).hasFDerivAt
      rwa [hy.2.2] at this
    have := hVd.comp y hγd.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at this
    exact this.hasFDerivWithinAt
  · simp [ContinuousLinearMap.det]

/-- **Sard**, for a function of class `C²` on an open set of `ℂ` with `ΔV ≠ 0` at the critical
points: the critical values are a null set. -/
theorem volume_image_critical_eq_zero {V : ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hV : ContDiffOn ℝ 2 V W) (hΔ : ∀ z ∈ W, fderiv ℝ V z = 0 →
      fderiv ℝ (fderiv ℝ V) z 1 1 + fderiv ℝ (fderiv ℝ V) z Complex.I Complex.I ≠ 0) :
    volume (V '' {z ∈ W | fderiv ℝ V z = 0}) = 0 := by
  set C := {z ∈ W | fderiv ℝ V z = 0}
  have hloc : ∀ z ∈ C, ∃ t ∈ 𝓝 z, volume (V '' (C ∩ t)) = 0 := by
    intro z hz
    have h := hΔ z hz.1 hz.2
    by_cases h1 : fderiv ℝ (fderiv ℝ V) z 1 1 = 0
    · rw [h1, zero_add] at h
      exact exists_nhds_volume_image_critical hW hV hz.1 (by simp) h
    · exact exists_nhds_volume_image_critical hW hV hz.1 (by simp) h1
  choose! t ht h0 using hloc
  obtain ⟨S, hSC, hS, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := C)
    (f := fun z ↦ C ∩ t z) fun z hz ↦ inter_mem_nhdsWithin C (ht z hz)
  refine measure_mono_null (t := ⋃ z ∈ S, V '' (C ∩ t z)) ?_
    ((measure_biUnion_null_iff hS).2 fun z hz ↦ h0 z (hSC hz))
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hcov hw)
  exact mem_iUnion₂.2 ⟨z, hz, mem_image_of_mem V hwz⟩

end ConcStab
