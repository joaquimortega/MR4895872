/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Fock.Limits
public import ConcStab.Main

/-!
# Quantitative estimates in the Bargmann-Fock space (Corollaries 4.1 and 4.2, Lemma 4.4)

Deviations from the paper. `S_Φ` can be `+∞`: in Lemma 4.4 the entropy of the constant `1` must be
finite, and in Corollary 4.2 the entropy of `f` (if it is `+∞` there is nothing to prove).
Corollary 4.2 follows from the limits of the distribution functions, since `S_Φ` is not continuous.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-! ### Approximation by polynomials -/

/-- `‖c f‖ = |c| ‖f‖`. -/
private lemma fockNorm_const_mul (c : ℂ) (f : ℂ → ℂ) :
    fockNorm (fun z ↦ c * f z) = ‖c‖ * fockNorm f := by
  have h (z : ℂ) : fockDensity (fun z ↦ c * f z) z = ‖c‖ ^ 2 * fockDensity f z := by
    simp only [fockDensity, norm_mul]; ring
  simp only [fockNorm, h, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- If `‖f‖ = 1`, the density has integral `1`. -/
private lemma integral_fockDensity {f : ℂ → ℂ} (h1 : fockNorm f = 1) :
    ∫ z, fockDensity f z = 1 := by
  rwa [fockNorm, Real.sqrt_eq_one] at h1

/-- If `‖f‖ = 1`, the density is at most `1`. -/
private lemma fockDensity_le_one {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1) (z : ℂ) :
    fockDensity f z ≤ 1 := by
  simpa [h1] using hf.fockDensity_le z

/-- Polynomials of norm `1` are dense in the unit sphere of `ℱ²`. -/
private lemma exists_seq_polynomial {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1) :
    ∃ P : ℕ → ℂ[X], (∀ k, fockNorm (fun z ↦ (P k).eval z) = 1) ∧
      Tendsto (fun k ↦ fockNorm fun z ↦ f z - (P k).eval z) atTop (𝓝 0) := by
  have key (k : ℕ) : ∃ P : ℂ[X], fockNorm (fun z ↦ P.eval z) = 1 ∧
      fockNorm (fun z ↦ f z - P.eval z) ≤ 2 * (1 / (k + 2)) := by
    set ε : ℝ := 1 / (k + 2) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [hε, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    obtain ⟨g, hg⟩ := hf.exists_polynomial hε0
    have hgm := memFock_polynomial g
    set n := fockNorm fun z ↦ g.eval z with hn
    have hdist : |1 - n| ≤ ε := h1 ▸ (abs_fockNorm_sub_le hf hgm).trans hg.le
    have hn0 : 0 < n := by linarith [(abs_le.1 hdist).2]
    set P := C ((n : ℂ)⁻¹) * g
    have hP : (fun z ↦ P.eval z) = fun z ↦ (n : ℂ)⁻¹ * g.eval z := by
      funext z; simp only [P, eval_mul, eval_C]
    have hnP : fockNorm (fun z ↦ P.eval z) = 1 := by
      rw [hP, fockNorm_const_mul, ← hn, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hn0.le, inv_mul_cancel₀ hn0.ne']
    refine ⟨P, hnP, ?_⟩
    have hPm := memFock_polynomial P
    have htri : fockNorm (fun z ↦ f z - P.eval z) ≤
        fockNorm (fun z ↦ f z - g.eval z) + |n - 1| := by
      have h := abs_fockNorm_sub_le (hf.sub hPm) (hf.sub hgm)
      have e : (fockNorm fun z ↦ (f z - P.eval z) - (f z - g.eval z)) = |n - 1| := by
        have : (fun z ↦ (f z - P.eval z) - (f z - g.eval z)) =
            fun z ↦ (1 - (n : ℂ)⁻¹) * g.eval z := by
          funext z
          rw [congrFun hP z]
          ring
        have e1 : (1 - (n : ℂ)⁻¹) = (((n - 1) / n : ℝ) : ℂ) := by
          have : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn0.ne'
          push_cast
          field_simp
        rw [this, fockNorm_const_mul, ← hn, e1, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hn0, div_mul_cancel₀ _ hn0.ne']
      rw [e] at h
      linarith [(abs_le.1 h).2]
    rw [abs_sub_comm] at hdist
    linarith
  choose P hP hd using key
  refine ⟨P, hP, squeeze_zero (fun k ↦ Real.sqrt_nonneg _) hd ?_⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h2 := h.const_mul (2 : ℝ)
  rw [mul_zero] at h2
  refine h2.congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

/-- The densities are Lipschitz in `L¹` as functions of `f` in the unit sphere. -/
private lemma integral_abs_fockDensity_sub_le {f g : ℂ → ℂ} (hf : MemFock f) (hg : MemFock g)
    (h1 : fockNorm f = 1) (h2 : fockNorm g = 1) {η : ℝ} (hη : 0 < η)
    (h : fockNorm (fun z ↦ f z - g z) ≤ η) :
    ∫ z, |fockDensity f z - fockDensity g z| ≤ 3 * η := by
  set d := fockDensity fun z ↦ f z - g z
  have hd : Integrable d := (hf.sub hg).integrable
  have hpt (z : ℂ) : |fockDensity f z - fockDensity g z| ≤
      d z / (2 * η) + η * (fockDensity f z + fockDensity g z) := by
    set e := Real.exp (-Real.pi * ‖z‖ ^ 2)
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    set a := ‖f z‖
    set b := ‖g z‖
    set c := ‖f z - g z‖
    have hab : |a - b| ≤ c := abs_norm_sub_norm_le _ _
    have h3 : |a ^ 2 - b ^ 2| ≤ c ^ 2 / (2 * η) + η * (a ^ 2 + b ^ 2) := by
      have e1 : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
        rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (show 0 ≤ a + b by positivity)]
      have e2 : c * (a + b) ≤ c ^ 2 / (2 * η) + η * (a + b) ^ 2 / 2 := by
        rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (c - η * (a + b))]
      rw [e1]
      refine (mul_le_mul_of_nonneg_right hab (by positivity)).trans (e2.trans ?_)
      have := mul_nonneg hη.le (sq_nonneg (a - b))
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 he0
    change |a ^ 2 * e - b ^ 2 * e| ≤ c ^ 2 * e / (2 * η) + η * (a ^ 2 * e + b ^ 2 * e)
    rw [← sub_mul, abs_mul, abs_of_nonneg he0]
    refine h4.trans_eq ?_
    ring
  have hi : Integrable fun z ↦ d z / (2 * η) + η * (fockDensity f z + fockDensity g z) :=
    (hd.div_const _).add ((hf.integrable.add hg.integrable).const_mul _)
  refine (integral_mono (hf.integrable.sub hg.integrable).abs hi hpt).trans ?_
  have hdη : ∫ z, d z ≤ η ^ 2 := by
    have h3 := pow_le_pow_left₀ (show 0 ≤ fockNorm fun z ↦ f z - g z from Real.sqrt_nonneg _) h 2
    rwa [fockNorm, Real.sq_sqrt (integral_nonneg (fockDensity_nonneg _))] at h3
  have hs : ∫ z, fockDensity f z + fockDensity g z = 2 := by
    rw [integral_add hf.integrable hg.integrable, integral_fockDensity h1,
      integral_fockDensity h2, one_add_one_eq_two]
  rw [integral_add (hd.div_const _) ((hf.integrable.add hg.integrable).const_mul _ :
    Integrable fun z ↦ η * (fockDensity f z + fockDensity g z)), integral_div,
    integral_const_mul, hs]
  have : (∫ z, d z) / (2 * η) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `L¹` convergence of the densities of the approximating polynomials. -/
private lemma tendsto_integral_abs_sub {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1)
    {P : ℕ → ℂ[X]} (hP : ∀ k, fockNorm (fun z ↦ (P k).eval z) = 1)
    (hlim : Tendsto (fun k ↦ fockNorm fun z ↦ f z - (P k).eval z) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z, |fockDensity f z - fockDensity (fun z ↦ (P k).eval z) z|) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlim.eventually_le_const (show 0 < ε / 4 by positivity)] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun z ↦ abs_nonneg _)]
  have := integral_abs_fockDensity_sub_le hf (memFock_polynomial (P k)) h1 (hP k)
    (show 0 < ε / 4 by positivity) hk
  linarith

/-- `D` is continuous. -/
private lemma tendsto_fockKernelDist {f : ℂ → ℂ} (hf : MemFock f) {P : ℕ → ℂ[X]}
    (hlim : Tendsto (fun k ↦ fockNorm fun z ↦ f z - (P k).eval z) atTop (𝓝 0)) :
    Tendsto (fun k ↦ fockKernelDist fun z ↦ (P k).eval z) atTop (𝓝 (fockKernelDist f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_fockKernelDist_sub_le hf (memFock_polynomial (P k))

/-- The concentration is continuous on the unit sphere. -/
private lemma tendsto_fockConcentration {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1)
    {P : ℕ → ℂ[X]} (hP : ∀ k, fockNorm (fun z ↦ (P k).eval z) = 1)
    (hlim : Tendsto (fun k ↦ fockNorm fun z ↦ f z - (P k).eval z) atTop (𝓝 0)) (Ω : Set ℂ) :
    Tendsto (fun k ↦ fockConcentration Ω fun z ↦ (P k).eval z) atTop
      (𝓝 (fockConcentration Ω f)) := by
  simp only [fockConcentration, h1, hP, one_pow, div_one]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_integral_abs_sub hf h1 hP hlim)
  have hi := (memFock_polynomial (P k)).integrable
  rw [norm_sub_rev, ← integral_sub hf.integrable.integrableOn hi.integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_le_integral (hf.integrable.sub hi).abs (ae_of_all _ fun z ↦ abs_nonneg _)

/-! ### The rescaled sets and polynomials -/

/-- Eventually `0 < m(Ω^N) < 1`. -/
private lemma eventually_chordalMeasure_rescaleSet {Ω : Set ℂ} (h0 : 0 < volume Ω)
    (hfin : volume Ω ≠ ⊤) : ∀ᶠ N : ℕ in atTop, N ≠ 0 ∧
      0 < chordalMeasure (rescaleSet N Ω) ∧ chordalMeasure (rescaleSet N Ω) < 1 := by
  filter_upwards [eventually_chordalMeasure_rescaleSet_mem h0 hfin] with N ⟨hN, h1, h2⟩
  refine ⟨hN, pos_iff_ne_zero.2 fun h ↦ h1.ne' ?_, ?_⟩
  · rw [measureReal_def, h, ENNReal.toReal_zero]
  · rw [← ofReal_measureReal (μ := chordalMeasure) (s := rescaleSet N Ω), ENNReal.ofReal_lt_one]
    exact h2

/-- The concentration does not change under normalization. -/
private lemma concentration_normalized {N : ℕ} {Q : ℂ[X]} (h0 : 0 < polyNorm N Q)
    {Ω : Set ℂ} : concentration N Ω (C ((polyNorm N Q : ℝ) : ℂ)⁻¹ * Q) =
      concentration N Ω Q := by
  rw [concentration, concentration, polyNorm_inv_polyNorm_mul h0]
  simp only [density_C_mul, integral_const_mul]
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, one_pow, div_one, inv_pow]
  field_simp

/-! ### Corollary 4.1 -/

/-- The inequalities of Corollary 4.1 for a polynomial. -/
private lemma concentration_polynomial_le {c : ℝ}
    (hc : ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 → P.natDegree ≤ N → polyNorm N P = 1 →
      0 < chordalMeasure Ω →
        concentration N Ω P ≤
          (1 - c * (1 - chordalMeasure.real Ω) ^ (N + 1) * kernelDist N P ^ 2) *
            concentration N (centredDisc (chordalMeasure.real Ω)) 1)
    {P : ℂ[X]} (h1 : fockNorm (fun z ↦ P.eval z) = 1) {Ω : Set ℂ}
    (h0 : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    fockConcentration Ω (fun z ↦ P.eval z) ≤
      (1 - c * Real.exp (-volume.real Ω) * fockKernelDist (fun z ↦ P.eval z) ^ 2) *
        (1 - Real.exp (-volume.real Ω)) := by
  have hR := ((tendsto_const_nhds (x := (1 : ℝ))).sub (((lemma4_2 hfin).const_mul c).mul
    ((lemma4_3_kernelDist h1).pow 2))).mul ((lemma4_2 hfin).const_sub 1)
  refine le_of_tendsto_of_tendsto (lemma4_3 h1 Ω) hR ?_
  filter_upwards [eventually_normalized h1, eventually_chordalMeasure_rescaleSet h0 hfin]
    with N ⟨_, hc0, hdeg, hnorm⟩ ⟨hN, hpos, _⟩
  have h := hc N _ _ hN hdeg hnorm hpos
  have hm1 : chordalMeasure.real (rescaleSet N Ω) ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [concentration_normalized hc0, concentration_centredDisc_one N hm1] at h
  exact h

/-- The inequality on the asymmetry of Corollary 4.1 for a polynomial. -/
private lemma asymmetry_polynomial_le {c : ℝ}
    (hc : ∀ (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ), N ≠ 0 → P.natDegree ≤ N → polyNorm N P = 1 →
      MeasurableSet Ω → 0 < chordalMeasure Ω → chordalMeasure Ω < 1 →
        asymmetry Ω ≤ c * ((1 - chordalMeasure.real Ω) ^ (N + 1))⁻¹ *
          (1 + 1 / ((N + 1) * chordalMeasure.real Ω)) * √(deficit N P Ω))
    {P : ℂ[X]} (h1 : fockNorm (fun z ↦ P.eval z) = 1) {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (h0 : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    lebAsymmetry Ω ≤ c * (Real.exp (-volume.real Ω))⁻¹ * (1 + 1 / volume.real Ω) *
      √(fockDeficit (fun z ↦ P.eval z) Ω) := by
  set V := volume.real Ω with hVdef
  have hV : 0 < V := ENNReal.toReal_pos h0.ne' hfin
  have hstar : fockConcentration (planeDisc V) (fun _ ↦ 1) = 1 - Real.exp (-V) :=
    fockConcentration_planeDisc_one hV.le
  have hpos : 1 - Real.exp (-V) ≠ 0 :=
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hV))).ne'
  set m : ℕ → ℝ := fun N ↦ chordalMeasure.real (rescaleSet N Ω)
  have hm : Tendsto (fun N : ℕ ↦ N * m N) atTop (𝓝 V) :=
    tendsto_mul_chordalMeasure_rescaleSet hfin
  have hm0 : Tendsto m atTop (𝓝 0) := tendsto_chordalMeasure_rescaleSet hfin
  have hm1 : Tendsto (fun N : ℕ ↦ (N + 1) * m N) atTop (𝓝 V) := by
    have := hm.add hm0
    rw [add_zero] at this
    exact this.congr fun N ↦ by ring
  have hδ : Tendsto (fun N : ℕ ↦ 1 - concentration N (rescaleSet N Ω) (rescale N P) /
      (1 - (1 - m N) ^ (N + 1))) atTop (𝓝 (fockDeficit (fun z ↦ P.eval z) Ω)) := by
    rw [fockDeficit, ← hVdef, hstar]
    exact ((lemma4_3 h1 Ω).div ((lemma4_2 hfin).const_sub 1) hpos).const_sub 1
  have hR := ((((lemma4_2 hfin).inv₀ (Real.exp_pos _).ne').const_mul c).mul
    ((hm1.inv₀ hV.ne').const_add 1)).mul hδ.sqrt
  rw [← one_div V] at hR
  refine le_of_tendsto_of_tendsto (lemma4_2_asymmetry hΩ h0 hfin) hR ?_
  filter_upwards [eventually_normalized h1, eventually_chordalMeasure_rescaleSet h0 hfin]
    with N ⟨_, hc0, hdeg, hnorm⟩ ⟨hN, hmpos, hlt⟩
  have hms := measurableSet_rescaleSet hN hΩ
  have h := hc N _ _ hN hdeg hnorm hms hmpos hlt
  have hmem : chordalMeasure.real (rescaleSet N Ω) ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [deficit, concentration_normalized hc0, concentration_centredDisc_one N hmem, one_div] at h
  exact h

/-- **Corollary 4.1**, first part, in its two forms. -/
theorem corollary4_1 : ∃ c > 0, ∀ (f : ℂ → ℂ) (Ω : Set ℂ), MemFock f → fockNorm f = 1 →
    0 < volume Ω → volume Ω ≠ ⊤ →
      fockConcentration Ω f ≤
        (1 - c * Real.exp (-volume.real Ω) * fockKernelDist f ^ 2) *
          fockConcentration (planeDisc (volume.real Ω)) (fun _ ↦ 1) ∧
      fockKernelDist f ≤ √(c⁻¹ * Real.exp (volume.real Ω) * fockDeficit f Ω) := by
  obtain ⟨c, hc, h⟩ := theorem1_1
  refine ⟨c, hc, fun f Ω hf h1 h0 hfin ↦ ?_⟩
  set V := volume.real Ω
  have hV : 0 < V := ENNReal.toReal_pos h0.ne' hfin
  have hstar : fockConcentration (planeDisc V) (fun _ ↦ 1) = 1 - Real.exp (-V) :=
    fockConcentration_planeDisc_one hV.le
  have hpos : 0 < 1 - Real.exp (-V) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hV))
  obtain ⟨P, hP, hlim⟩ := exists_seq_polynomial hf h1
  have hmain : fockConcentration Ω f ≤
      (1 - c * Real.exp (-V) * fockKernelDist f ^ 2) * (1 - Real.exp (-V)) := by
    refine le_of_tendsto_of_tendsto' (tendsto_fockConcentration hf h1 hP hlim Ω)
      (((((tendsto_fockKernelDist hf hlim).pow 2).const_mul (c * Real.exp (-V))).const_sub 1
        ).mul_const (1 - Real.exp (-V))) fun k ↦ ?_
    exact concentration_polynomial_le
      (fun N Q s hN hQ hn hs0 ↦ (h N Q s hN hQ hn hs0).1) (hP k) h0 hfin
  rw [hstar]
  refine ⟨hmain, ?_⟩
  have hδ : c * Real.exp (-V) * fockKernelDist f ^ 2 ≤ fockDeficit f Ω := by
    rw [fockDeficit, hstar, le_sub_comm, div_le_iff₀ hpos]
    exact hmain
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := mul_le_mul_of_nonneg_left hδ
    (show 0 ≤ c⁻¹ * Real.exp V by positivity)
  refine le_of_eq_of_le ?_ h2
  rw [Real.exp_neg]
  field_simp

/-- **Corollary 4.1**, second part. -/
theorem corollary4_1_asymmetry : ∃ c > 0, ∀ (f : ℂ → ℂ) (Ω : Set ℂ), MemFock f → fockNorm f = 1 →
    MeasurableSet Ω → 0 < volume Ω → volume Ω ≠ ⊤ →
      lebAsymmetry Ω ≤ c * Real.exp (3 * volume.real Ω / 2) / volume.real Ω *
        √(fockDeficit f Ω) := by
  obtain ⟨c, hc, h⟩ := proposition1_1_refined
  refine ⟨2 * c, by positivity, fun f Ω hf h1 hΩ h0 hfin ↦ ?_⟩
  set V := volume.real Ω
  have hV : 0 < V := ENNReal.toReal_pos h0.ne' hfin
  obtain ⟨P, hP, hlim⟩ := exists_seq_polynomial hf h1
  have hpoly (k : ℕ) : lebAsymmetry Ω ≤ c * (Real.exp (-V))⁻¹ * (1 + 1 / V) *
      √(fockDeficit (fun z ↦ (P k).eval z) Ω) :=
    asymmetry_polynomial_le h (hP k) hΩ h0 hfin
  have hdef : Tendsto (fun k ↦ fockDeficit (fun z ↦ (P k).eval z) Ω) atTop
      (𝓝 (fockDeficit f Ω)) :=
    ((tendsto_fockConcentration hf h1 hP hlim Ω).div_const _).const_sub 1
  have hmain : lebAsymmetry Ω ≤
      c * (Real.exp (-V))⁻¹ * (1 + 1 / V) * √(fockDeficit f Ω) :=
    ge_of_tendsto' (hdef.sqrt.const_mul _) hpoly
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h2 : V + 1 ≤ 2 * Real.exp (V / 2) := by
    have := Real.add_one_le_exp (V / 2)
    linarith
  have h3 : Real.exp (3 * V / 2) = Real.exp V * Real.exp (V / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : c * (Real.exp (-V))⁻¹ * (1 + 1 / V) = c * Real.exp V / V * (V + 1) := by
    rw [Real.exp_neg, inv_inv]; field_simp
  rw [h4, h3]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

/-! ### The entropies -/

/-- The density is measurable. -/
private lemma measurable_fockDensity {f : ℂ → ℂ} (hf : MemFock f) :
    Measurable (fockDensity f) := by
  have := hf.differentiable.continuous
  exact (by unfold fockDensity; fun_prop : Continuous (fockDensity f)).measurable

/-- `Φ'` is integrable on `(0, 1)` and `Φ(x) = ∫_0^x Φ'`. -/
private lemma eq_integral_rightSlope {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ) :
    IntervalIntegrable (rightSlope Φ) volume 0 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Φ x = ∫ t in (0 : ℝ)..x, rightSlope Φ t := by
  have key (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :=
    hΦ.integral_comp_eq (ν := Measure.dirac ()) (u := fun _ ↦ x) (fun _ ↦ hx)
      (integrable_const _) (integrable_const _)
  have hind (x t : ℝ) : rightSlope Φ t * (Measure.dirac ()).real {_u : Unit | t < x} =
      (Iio x).indicator (rightSlope Φ) t := by
    by_cases h : t < x
    · simp [h]
    · simp [h]
  simp only [hind, integral_const, probReal_univ, one_smul] at key
  have hae : (Iio (1 : ℝ)).indicator (rightSlope Φ) =ᵐ[volume.restrict (Ioc 0 1)]
      rightSlope Φ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact indicator_of_mem (s := Iio 1) ht.2 _
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have h := (key 1 (right_mem_Icc.2 zero_le_one)).1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
    exact h.congr hae
  · rw [(key x hx).2, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hx.1, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have : (Iio x ∩ Ioc 0 1 : Set ℝ) = Ioo 0 x := by
      ext t
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hx.2⟩⟩
    rw [this, integral_Ioc_eq_integral_Ioo]

/-- `Φ(u)` is integrable if the distribution function of `u` is at most `K log (K / t)` and
`Φ'(t) log (1 / t)` is integrable. -/
private lemma integrable_comp_of_le {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ)
    (hlog : IntervalIntegrable (fun t ↦ rightSlope Φ t * -Real.log t) volume 0 1)
    {u : ℂ → ℝ} (hu : Measurable u) (hu01 : ∀ z, u z ∈ Icc (0 : ℝ) 1) (hui : Integrable u)
    {K : ℝ} (hK : 0 < K)
    (hμ : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → volume.real {z | t < u z} ≤ K * Real.log (K / t)) :
    Integrable fun z ↦ Φ (u z) := by
  obtain ⟨hs, hΦs⟩ := eq_integral_rightSlope hΦ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hs hlog
  set g : ℝ → ℝ := (Ioo 0 1).indicator fun t ↦ |rightSlope Φ t|
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioo).2 hs.abs
  have hg0 (t : ℝ) : 0 ≤ g t := indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  have hle (z : ℂ) : ‖Φ (u z)‖ ≤ ∫ t in (0 : ℝ)..(u z), g t := by
    have hz := hu01 z
    rw [hΦs _ hz, intervalIntegral.integral_of_le hz.1, intervalIntegral.integral_of_le hz.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_)
    rw [show g t = |rightSlope Φ t| from
      indicator_of_mem (s := Ioo 0 1) ⟨ht.1, ht.2.trans_le hz.2⟩ _, Real.norm_eq_abs]
  have hΦm : AEStronglyMeasurable (fun z ↦ Φ (u z)) volume := by
    have h := hΦ.continuousOn.domRestrict
    have : (fun z ↦ Φ (u z)) = (Icc 0 1).domRestrict Φ ∘ fun z ↦ ⟨u z, hu01 z⟩ := rfl
    rw [this]
    exact (h.measurable.comp (hu.subtype_mk)).aestronglyMeasurable
  have hbound : IntegrableOn (fun t ↦ K * Real.log K * |rightSlope Φ t| +
      K * |rightSlope Φ t * -Real.log t|) (Ioo 0 1) :=
    (hs.abs.const_mul _).add (hlog.abs.const_mul _)
  refine ⟨hΦm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hle z)).trans_lt ?_
  rw [lintegral_comp_eq_lintegral_meas_lt_mul volume (ae_of_all _ fun z ↦ (hu01 z).1)
    hu.aemeasurable (fun t _ ↦ hg.intervalIntegrable) (ae_of_all _ hg0)]
  have h (t : ℝ) : volume {z | t < u z} * ENNReal.ofReal (g t) =
      (Ioo 0 1).indicator (fun t ↦ volume {z | t < u z} * ENNReal.ofReal (g t)) t := by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, show g t = 0 from indicator_of_notMem ht _,
        ENNReal.ofReal_zero, mul_zero]
  rw [lintegral_congr h, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hbound.lintegral_lt_top
  filter_upwards [ae_restrict_of_ae hμ, ae_restrict_mem measurableSet_Ioo] with t ht htm
  have hfin : volume {z | t < u z} ≠ ⊤ := (hui.measure_gt_lt_top htm.1).ne
  rw [← ofReal_measureReal hfin, ← ENNReal.ofReal_mul measureReal_nonneg,
    show g t = |rightSlope Φ t| from indicator_of_mem htm _]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (ht htm)
    (abs_nonneg _)).trans_eq ?_)
  rw [Real.log_div hK.ne' htm.1.ne', abs_mul, abs_neg,
    abs_of_nonpos (Real.log_nonpos htm.1.le htm.2.le)]
  ring

/-- The density of the constant `1`. -/
private lemma fockDensity_one (z : ℂ) :
    fockDensity (fun _ ↦ 1) z = Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  simp [fockDensity]

/-- The distribution function of the constant `1` is `log (1 / t)`. -/
private lemma volume_superlevel_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    volume.real {z | t < fockDensity (fun _ ↦ 1) z} = -Real.log t := by
  have hl : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2.le)
  have h : {z | t < fockDensity (fun _ ↦ 1) z} =
      Metric.ball (0 : ℂ) √(-Real.log t / Real.pi) := by
    ext z
    rw [mem_ofPred_eq, fockDensity_one, mem_ball_zero_iff,
      Real.lt_sqrt (norm_nonneg _), lt_div_iff₀ Real.pi_pos,
      ← Real.log_lt_iff_lt_exp ht.1, neg_mul, mul_comm Real.pi]
    exact lt_neg
  rw [h, measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hl Real.pi_pos.le),
    ENNReal.coe_toReal, NNReal.coe_real_pi, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The density of `1` takes values in `[0, 1]`. -/
private lemma fockDensity_one_mem (z : ℂ) : fockDensity (fun _ ↦ 1) z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fockDensity_nonneg _ _, ?_⟩
  rw [fockDensity_one, Real.exp_le_one_iff, neg_mul]
  exact neg_nonpos.2 (by positivity)

/-- `1 ∈ ℱ²`. -/
private lemma memFock_one : MemFock fun _ : ℂ ↦ (1 : ℂ) := by
  simpa using memFock_polynomial 1

/-- If the entropy of `1` is finite, `Φ'(t) log (1/t)` is integrable. -/
private lemma intervalIntegrable_rightSlope_mul_log {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ)
    (hfin : Integrable fun z : ℂ ↦ Φ (fockDensity (fun _ ↦ 1) z)) :
    IntervalIntegrable (fun t ↦ rightSlope Φ t * -Real.log t) volume 0 1 := by
  have h := (hΦ.integral_comp_eq fockDensity_one_mem memFock_one.integrable hfin).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h ⊢
  refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  change rightSlope Φ t * _ = _
  rw [volume_superlevel_one ht]

/-- Dominated convergence for the entropy of the rescaled polynomials. -/
private lemma tendsto_add_one_mul_superlevel_dct {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ)
    (hlog : IntervalIntegrable (fun t ↦ rightSlope Φ t * -Real.log t) volume 0 1)
    {P : ℂ[X]} (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, rightSlope Φ t * ((N + 1) *
        superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, rightSlope Φ t *
        volume.real {z | t < fockDensity (fun z ↦ P.eval z) z})) := by
  obtain ⟨hs, -⟩ := eq_integral_rightSlope hΦ
  obtain ⟨K, hK, hbound⟩ := exists_mul_superlevel_le h1
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ K * Real.log K * |rightSlope Φ t| + K * |rightSlope Φ t * -Real.log t|)
    (Eventually.of_forall fun N ↦ ?_) ?_
    ((hs.abs.const_mul _).add (hlog.abs.const_mul _)) ?_
  · have hm : Antitone (superlevel N
        (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P)) := fun a b hab ↦
      measureReal_mono fun z (hz : b < _) ↦ lt_of_le_of_lt hab hz
    exact (hs.def'.aestronglyMeasurable).mul
      (hm.measurable.const_mul _).aestronglyMeasurable
  · filter_upwards [hbound] with N hN
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.lt_of_ne ht1⟩
    have h := hN t ht
    have h0 : 0 ≤ (N + 1) *
        superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t :=
      mul_nonneg (by positivity) measureReal_nonneg
    rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
    rw [Real.log_div hK.ne' ht'.1.ne', abs_mul, abs_neg,
      abs_of_nonpos (Real.log_nonpos ht'.1.le ht'.2.le)]
    ring
  · filter_upwards [tendsto_mul_superlevel h1] with t ht htm
    rw [uIoc_of_le zero_le_one] at htm
    exact (ht htm.1).const_mul _

/-! ### Limits of the model distribution function -/

/-- `0 ≤ N μ₀(t) ≤ log (1/t)`. -/
private lemma natCast_mul_model_mem {N : ℕ} (hN : N ≠ 0) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (N : ℝ) * modelSuperlevel N t ∈ Icc 0 (-Real.log t) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 : t ^ (1 / (N : ℝ)) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by positivity)
  refine ⟨mul_nonneg hN'.le (sub_nonneg.2 h1), ?_⟩
  have h2 := Real.add_one_le_exp (Real.log t * (1 / N))
  rw [← Real.rpow_def_of_pos ht.1] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hN'.le
  have e : (N : ℝ) * (Real.log t * (1 / N) + 1) = Real.log t + N := by field_simp
  rw [modelSuperlevel]
  linarith

/-- `N μ₀(t) → log (1/t)`. -/
private lemma tendsto_natCast_mul_model {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * modelSuperlevel N t) atTop (𝓝 (-Real.log t)) := by
  have hl : Real.log t ≠ 0 := (Real.log_neg ht.1 ht.2).ne
  have h0 : Tendsto (fun N : ℕ ↦ Real.log t / N) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact div_ne_zero hl (by exact_mod_cast hN)
  have h := ((Real.hasDerivAt_exp 0).tendsto_slope_zero.comp h0).const_mul (-Real.log t)
  rw [Real.exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [Function.comp_apply, zero_add, smul_eq_mul, modelSuperlevel,
    Real.rpow_def_of_pos ht.1, mul_one_div]
  field_simp
  ring

/-- `(N + 1) x_N → L` implies `N x_N → L`. -/
private lemma tendsto_natCast_mul_of_succ {x : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (N + 1) * x N) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ N * x N) atTop (𝓝 L) := by
  have := h.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at this
  refine this.congr fun N ↦ ?_
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Lemma 4.4**, if the entropy of the constant `1` is finite. -/
theorem lemma4_4 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ)
    (hfin : Integrable fun z : ℂ ↦ Φ (fockDensity (fun _ ↦ 1) z)) {P : ℂ[X]}
    (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    Integrable (fun z : ℂ ↦ Φ (fockDensity (fun z ↦ P.eval z) z)) ∧
      Tendsto (fun N : ℕ ↦ wehrlEntropy N Φ (rescale N P)) atTop
        (𝓝 (fockWehrlEntropy Φ fun z ↦ P.eval z)) := by
  have hlog := intervalIntegrable_rightSlope_mul_log hΦ hfin
  have hmem := memFock_polynomial P
  obtain ⟨K, hK, hbound⟩ := exists_mul_superlevel_le h1
  set u := fockDensity fun z ↦ P.eval z
  have hu01 (z : ℂ) : u z ∈ Icc (0 : ℝ) 1 :=
    ⟨fockDensity_nonneg _ _, fockDensity_le_one hmem h1 z⟩
  have hμ : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → volume.real {z | t < u z} ≤ K * Real.log (K / t) := by
    filter_upwards [tendsto_mul_superlevel h1] with t ht htm
    exact le_of_tendsto (ht htm.1) (hbound.mono fun N hN ↦ hN t (Ioo_subset_Ioc_self htm))
  have hi : Integrable fun z ↦ Φ (u z) :=
    integrable_comp_of_le hΦ hlog (measurable_fockDensity hmem) hu01 hmem.integrable hK hμ
  refine ⟨hi, ?_⟩
  have hlim := (tendsto_add_one_mul_superlevel_dct hΦ hlog h1).neg
  rw [fockWehrlEntropy, (hΦ.integral_comp_eq hu01 hmem.integrable hi).2]
  refine hlim.congr' ?_
  filter_upwards [eventually_normalized h1] with N ⟨_, hc0, hdeg, hnorm⟩
  set Q := C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P with hQ
  have hv01 (z : ℂ) : density N Q z ∈ Icc (0 : ℝ) 1 :=
    ⟨density_nonneg _ _ _, by simpa [hnorm] using density_le hdeg z⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ.continuousOn
  have hiv : Integrable (fun z ↦ Φ (density N Q z)) chordalMeasure :=
    (integrable_const M).mono' (hΦ.continuousOn.comp_continuous (continuous_density _ _)
      hv01).aestronglyMeasurable (ae_of_all _ fun z ↦ hM _ (hv01 z))
  have he (z : ℂ) : density N (rescale N P) z / polyNorm N (rescale N P) ^ 2 =
      density N Q z := by
    rw [hQ, density_C_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le, inv_pow,
      inv_mul_eq_div]
  rw [wehrlEntropy]
  simp only [he]
  rw [(hΦ.integral_comp_eq hv01 (integrable_density hdeg) hiv).2,
    ← intervalIntegral.integral_const_mul]
  refine congrArg Neg.neg (intervalIntegral.integral_congr fun t _ ↦ ?_)
  simp only [superlevel]
  ring

/-! ### The distribution functions of the Fock space -/

/-- If the level set `{u = t}`, `t > 0`, is null, then so are, in the limit, the sets
`{|u - t| ≤ t / (n + 2)}`. -/
private lemma tendsto_volume_abs_sub_le {u : ℂ → ℝ} (hu : Measurable u) (hui : Integrable u)
    {t : ℝ} (ht0 : 0 < t) (hlev : volume {z | u z = t} = 0) :
    (∀ n : ℕ, volume {z | |u z - t| ≤ t / (n + 2)} ≠ ⊤) ∧
      Tendsto (fun n : ℕ ↦ volume.real {z | |u z - t| ≤ t / (n + 2)}) atTop (𝓝 0) := by
  set A : ℕ → Set ℂ := fun n ↦ {z | |u z - t| ≤ t / (n + 2)}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le ((hu.sub_const t).abs) measurable_const
  have hAfin (n : ℕ) : volume (A n) ≠ ⊤ := by
    have h4 : 0 < t / 2 / 2 := by positivity
    have hsub : A n ⊆ {z | t / 2 / 2 < u z} := fun z hz ↦ by
      change |u z - t| ≤ t / (n + 2) at hz
      change t / 2 / 2 < u z
      have h1 : t / (n + 2) ≤ t / 2 := div_le_div_of_nonneg_left ht0.le two_pos
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
      linarith [(abs_le.1 hz).1]
    exact ((measure_mono hsub).trans_lt (hui.measure_gt_lt_top h4)).ne
  refine ⟨hAfin, ?_⟩
  have hanti : Antitone A := fun m n hmn z (hz : _ ≤ _) ↦
    hz.trans (div_le_div_of_nonneg_left ht0.le (by positivity)
      (add_le_add_left (by exact_mod_cast hmn) 2))
  have h := tendsto_measure_iInter_atTop (μ := volume)
    (fun n ↦ (hAm n).nullMeasurableSet) hanti ⟨0, hAfin 0⟩
  have h0 : volume (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) hlev
    have h2 : Tendsto (fun n : ℕ ↦ t / (n + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 : |u z - t| ≤ 0 := ge_of_tendsto' h2 fun n ↦ mem_iInter.1 hz n
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)
  rw [h0] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- `L¹` convergence gives convergence of the distribution functions at the levels `t` with
`|{u = t}| = 0`. -/
private lemma tendsto_volume_superlevel {u : ℂ → ℝ} {v : ℕ → ℂ → ℝ} (hu : Measurable u)
    (hui : Integrable u) (hvi : ∀ k, Integrable (v k))
    (hlim : Tendsto (fun k ↦ ∫ z, |u z - v k z|) atTop (𝓝 0)) :
    ∀ᵐ t : ℝ, 0 < t → Tendsto (fun k ↦ volume.real {z | t < v k z}) atTop
      (𝓝 (volume.real {z | t < u z})) := by
  filter_upwards [(Measure.countable_meas_level_set_pos (μ := volume) hu).ae_notMem
    volume] with t ht ht0
  have hlev : volume {z | u z = t} = 0 := le_antisymm (not_lt.1 ht) zero_le
  obtain ⟨hAfin, hA⟩ := tendsto_volume_abs_sub_le hu hui ht0 hlev
  set A : ℕ → Set ℂ := fun n ↦ {z | |u z - t| ≤ t / (n + 2)}
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hA.eventually_lt_const (half_pos hε)).exists
  set δ := t / (n + 2)
  have hδ0 : 0 < δ := by positivity
  have h2 := hlim.div_const δ
  rw [zero_div] at h2
  filter_upwards [h2.eventually_lt_const (half_pos hε)] with k hk
  set B := {z | δ ≤ |u z - v k z|}
  have hBi : Integrable fun z ↦ |u z - v k z| := (hui.sub (hvi k)).abs
  have hB : volume.real B < ε / 2 := by
    refine lt_of_le_of_lt ?_ hk
    rw [le_div_iff₀ hδ0, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z ↦ abs_nonneg _) hBi δ
  have hBfin : volume B ≠ ⊤ := (hBi.measure_ge_lt_top hδ0).ne
  have key (f g : ℂ → ℝ) (hg : Integrable g)
      (h : ∀ z, t < f z → ¬ t < g z → z ∈ A n ∨ z ∈ B) :
      volume.real {z | t < f z} ≤ volume.real {z | t < g z} + (volume.real (A n) +
        volume.real B) := by
    have hgfin : volume {z | t < g z} ≠ ⊤ := (hg.measure_gt_lt_top ht0).ne
    have hsub : {z | t < f z} ⊆ {z | t < g z} ∪ (A n ∪ B) := fun z hz ↦ by
      by_cases h' : t < g z
      · exact Or.inl h'
      · exact Or.inr (h z hz h')
    refine (measureReal_mono hsub (measure_union_ne_top hgfin
      (measure_union_ne_top (hAfin n) hBfin))).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add le_rfl (measureReal_union_le _ _)
  have k1 := key (v k) u hui fun z h1 h2 ↦ by
    by_cases hB' : δ ≤ |u z - v k z|
    · exact Or.inr hB'
    · refine Or.inl (show |u z - t| ≤ δ from abs_le.2 ?_)
      have := abs_le.1 (not_le.1 hB').le
      constructor <;> linarith [not_lt.1 h2, this.1, this.2]
  have k2 := key u (v k) (hvi k) fun z h1 h2 ↦ by
    by_cases hB' : δ ≤ |u z - v k z|
    · exact Or.inr hB'
    · refine Or.inl (show |u z - t| ≤ δ from abs_le.2 ?_)
      have := abs_le.1 (not_le.1 hB').le
      constructor <;> linarith [not_lt.1 h2, this.1, this.2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Chebyshev: `|{u > t}| ≤ 1/t`. -/
private lemma volume_superlevel_le {u : ℂ → ℝ} (hu0 : ∀ z, 0 ≤ u z) (hui : Integrable u)
    (h1 : ∫ z, u z = 1) {t : ℝ} (ht : 0 < t) : volume.real {z | t < u z} ≤ 1 / t := by
  rw [le_div_iff₀ ht, mul_comm, ← h1]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun z (hz : t < u z) ↦ hz.le)
    (hui.measure_ge_lt_top ht).ne) ht.le) ?_
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hu0) hui t

/-- The distribution function decreases. -/
private lemma antitone_volume_superlevel {u : ℂ → ℝ} (hui : Integrable u) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : volume.real {z | t < u z} ≤ volume.real {z | s < u z} :=
  measureReal_mono (fun _ (hz : t < _) ↦ lt_of_le_of_lt hst hz) (hui.measure_gt_lt_top hs).ne

/-! ### The crossing of the distribution functions -/

/-- The estimate of Theorem 1.2 for a polynomial. -/
private lemma le_integral_polynomial {t₀ C₃ c : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (h3 : ∀ (N k : ℕ) (R : Fin k → ℂ[X]), N ≠ 0 → IsNormalizedFamily N R →
      C₃ / N * (1 - famSup N R) ≤ rightMass N (famSuperlevel N R))
    (h5 : ∀ (N : ℕ) (μ : ℝ → ℝ) (T : ℝ), IsProfile N μ T → C₃ / N * (1 - T) ≤ rightMass N μ →
      c / N * (1 - T) ≤ ∫ t in t₀..1, (modelSuperlevel N t - μ t))
    {P : ℂ[X]} (h1 : fockNorm (fun z ↦ P.eval z) = 1) :
    c * (1 - ⨆ z, fockDensity (fun z ↦ P.eval z) z) ≤
      ∫ t in t₀..1, (-Real.log t - volume.real {z | t < fockDensity (fun z ↦ P.eval z) z}) := by
  obtain ⟨K, hK, hbound⟩ := exists_mul_superlevel_le h1
  set Q : ℕ → ℂ[X] := fun N ↦ C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P
  have hmeas (N : ℕ) : Antitone (superlevel N (Q N)) := fun a b hab ↦
    measureReal_mono fun z (hz : b < _) ↦ lt_of_le_of_lt hab hz
  have hR : Tendsto (fun N : ℕ ↦ ∫ t in t₀..1,
        (N * modelSuperlevel N t - N * superlevel N (Q N) t)) atTop
      (𝓝 (∫ t in t₀..1,
        (-Real.log t - volume.real {z | t < fockDensity (fun z ↦ P.eval z) z}))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ -Real.log t₀ + K * Real.log (K / t₀)) (Eventually.of_forall fun N ↦ ?_) ?_
      intervalIntegrable_const ?_
    · have hm : Measurable fun t ↦ modelSuperlevel N t := by
        unfold modelSuperlevel; fun_prop
      exact ((hm.const_mul _).sub ((hmeas N).measurable.const_mul _)).aestronglyMeasurable
    · filter_upwards [hbound, eventually_ne_atTop 0] with N hN hN0
      refine ae_of_all _ fun t ht ↦ ?_
      rw [uIoc_of_le ht₀.2.le] at ht
      have ht0 : 0 < t := ht₀.1.trans ht.1
      have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have hm := natCast_mul_model_mem hN0 ⟨ht0, ht.2⟩
      have h2 : (N : ℝ) * superlevel N (Q N) t ≤ K * Real.log (K / t₀) := by
        have h := hN t ⟨ht0, ht.2⟩
        refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          measureReal_nonneg).trans (h.trans (mul_le_mul_of_nonneg_left ?_ hK.le))
        exact Real.log_le_log (div_pos hK ht0)
          (div_le_div_of_nonneg_left hK.le ht₀.1 ht.1.le)
      have h3' : 0 ≤ (N : ℝ) * superlevel N (Q N) t := mul_nonneg hN'.le measureReal_nonneg
      have h4 : -Real.log t ≤ -Real.log t₀ := neg_le_neg (Real.log_le_log ht₀.1 ht.1.le)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hm.1, hm.2]
    · filter_upwards [tendsto_mul_superlevel h1, Measure.ae_ne volume (1 : ℝ)]
        with t ht ht1 htm
      rw [uIoc_of_le ht₀.2.le] at htm
      have ht0 : 0 < t := ht₀.1.trans htm.1
      exact (tendsto_natCast_mul_model ⟨ht0, htm.2.lt_of_ne ht1⟩).sub
        (tendsto_natCast_mul_of_succ (ht ht0))
  have hL := ((tendsto_supDensity h1).const_sub 1).const_mul c
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_normalized h1] with N ⟨hN, _, hdeg, hnorm⟩
  have hfam := isNormalizedFamily_single hdeg hnorm
  have hsup : famSup N ![Q N] = supDensity N (Q N) := by
    simp only [famSup, supDensity, famDensity_single, Q]
  have hmu : famSuperlevel N ![Q N] = superlevel N (Q N) := by
    funext t; simp only [famSuperlevel, superlevel, famDensity_single, Q]
  have h := h5 N _ _ (hfam.isProfile hN) (h3 N 1 _ hN hfam)
  rw [hsup, hmu] at h
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h' := mul_le_mul_of_nonneg_left h hN'.le
  rw [← intervalIntegral.integral_const_mul] at h'
  simp only [mul_sub (N : ℝ) (modelSuperlevel N _)] at h'
  rw [← mul_assoc, mul_div_cancel₀ c hN'.ne'] at h'
  exact h'

/-- The limits of the distribution functions of polynomials cross `log (1/t)` at most once. -/
private lemma not_crossing_polynomial {P : ℂ[X]} (h1 : fockNorm (fun z ↦ P.eval z) = 1)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s < t)
    (hls : Tendsto (fun N : ℕ ↦ (N : ℝ) *
        superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) s) atTop
      (𝓝 (volume.real {z | s < fockDensity (fun z ↦ P.eval z) z})))
    (hlt : Tendsto (fun N : ℕ ↦ (N : ℝ) *
        superlevel N (C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P) t) atTop
      (𝓝 (volume.real {z | t < fockDensity (fun z ↦ P.eval z) z}))) :
    ¬ (volume.real {z | s < fockDensity (fun z ↦ P.eval z) z} < -Real.log s ∧
      -Real.log t < volume.real {z | t < fockDensity (fun z ↦ P.eval z) z}) := by
  rintro ⟨a, b⟩
  have ev := ((hls.sub (tendsto_natCast_mul_model hs)).eventually_lt_const (sub_neg.2 a)).and
    ((hlt.sub (tendsto_natCast_mul_model ht)).eventually_const_lt (sub_pos.2 b))
  obtain ⟨N, ⟨hN1, hN2⟩, hN, _, hdeg, hnorm⟩ := (ev.and (eventually_normalized h1)).exists
  set Q := C ((polyNorm N (rescale N P) : ℝ) : ℂ)⁻¹ * rescale N P
  have hmu : famSuperlevel N ![Q] = superlevel N Q := by
    funext t; simp only [famSuperlevel, superlevel, famDensity_single]
  have hprof := (isNormalizedFamily_single hdeg hnorm).isProfile hN
  rw [hmu] at hprof
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have a' : superlevel N Q s < modelSuperlevel N s :=
    lt_of_mul_lt_mul_left (sub_neg.1 hN1) hN'.le
  have b' : modelSuperlevel N t < superlevel N Q t :=
    lt_of_mul_lt_mul_left (sub_pos.1 hN2) hN'.le
  rcases lt_or_ge s (crossing N (superlevel N Q)) with h | h
  · exact (hprof.le_of_lt_crossing ⟨hs.1, h⟩).not_gt a'
  · exact (hprof.le_of_crossing_lt ⟨h.trans_lt hst, ht.2.le⟩).not_gt b'

/-- A property that holds a.e. holds somewhere in every interval. -/
private lemma exists_mem_Ioo_of_ae {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ, p x) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, p x := by
  by_contra h
  push Not at h
  have h0 : volume (Ioo a b) = 0 := measure_mono_null (fun x hx ↦ h x hx) (ae_iff.1 hp)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- A function of the Fock space crosses `log (1 / t)` at most once: a.e. statement. -/
private lemma ae_not_crossing {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1) :
    ∃ p : ℝ → Prop, (∀ᵐ x : ℝ, p x) ∧ ∀ s t : ℝ, p s → p t → s ∈ Ioo (0 : ℝ) 1 →
      t ∈ Ioo (0 : ℝ) 1 → s < t →
        ¬ (volume.real {z | s < fockDensity f z} < -Real.log s ∧
          -Real.log t < volume.real {z | t < fockDensity f z}) := by
  obtain ⟨P, hP, hlim⟩ := exists_seq_polynomial hf h1
  have hv := tendsto_volume_superlevel (measurable_fockDensity hf) hf.integrable
    (fun k ↦ (memFock_polynomial (P k)).integrable) (tendsto_integral_abs_sub hf h1 hP hlim)
  have hN := ae_all_iff.2 fun k ↦ (tendsto_mul_superlevel (hP k)).mono
    fun t ht ht0 ↦ tendsto_natCast_mul_of_succ (ht ht0)
  refine ⟨_, hv.and hN, fun s t hs ht hs1 ht1 hst ⟨a, b⟩ ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ := (((hs.1 hs1.1).eventually_lt_const a).and
    ((ht.1 ht1.1).eventually_const_lt b)).exists
  exact not_crossing_polynomial (hP k) hs1 ht1 hst (hs.2 k hs1.1) (ht.2 k ht1.1) ⟨hk1, hk2⟩

/-- `not_crossing_polynomial` for every `f ∈ ℱ²` of norm `1` and all levels. -/
private lemma not_crossing {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s < t)
    (a : volume.real {z | s < fockDensity f z} < -Real.log s)
    (b : -Real.log t < volume.real {z | t < fockDensity f z}) : False := by
  obtain ⟨p, hp, hcross⟩ := ae_not_crossing hf h1
  set u := fockDensity f
  have hui : Integrable u := hf.integrable
  have hR : ∃ t' ∈ Ioo t 1, -Real.log t < volume.real {z | t' < u z} := by
    have hmono : Monotone fun n : ℕ ↦ {z | t + 1 / (n + 1) < u z} := fun m n hmn z hz ↦
      lt_of_le_of_lt (add_le_add le_rfl (Nat.one_div_le_one_div hmn)) (show _ < u z from hz)
    have hU : ⋃ n : ℕ, {z | t + 1 / (n + 1) < u z} = {z | t < u z} := by
      ext z
      rw [mem_iUnion]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_trans (lt_add_of_pos_right t (by positivity)) hn, fun hz ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show t < u z from hz))
      exact ⟨n, show _ < u z by linarith⟩
    have h := (ENNReal.tendsto_toReal (hui.measure_gt_lt_top ht.1).ne).comp
      (hU ▸ tendsto_measure_iUnion_atTop (μ := volume) hmono)
    have h0 : Tendsto (fun n : ℕ ↦ t + 1 / (n + 1)) atTop (𝓝 t) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
      rwa [add_zero] at this
    obtain ⟨n, hn1, hn2⟩ := ((h.eventually_const_lt b).and (h0.eventually_lt_const ht.2)).exists
    exact ⟨_, ⟨lt_add_of_pos_right t (by positivity), hn2⟩, hn1⟩
  obtain ⟨t₁, ht₁, hb⟩ := hR
  have hlog : ContinuousAt (fun x ↦ -Real.log x) s := (Real.continuousAt_log hs.1.ne').neg
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 (hlog.eventually_const_lt a)
  obtain ⟨s', hs', hps⟩ := exists_mem_Ioo_of_ae hp
    (show s < min (s + δ) t from lt_min (lt_add_of_pos_right s hδ) hst)
  obtain ⟨t', ht', hpt⟩ := exists_mem_Ioo_of_ae hp ht₁.1
  have hs'1 : s' ∈ Ioo (0 : ℝ) 1 :=
    ⟨hs.1.trans hs'.1, (hs'.2.trans_le (min_le_right _ _)).trans ht.2⟩
  have ht'1 : t' ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans ht'.1, ht'.2.trans ht₁.2⟩
  refine hcross s' t' hps hpt hs'1 ht'1 ((hs'.2.trans_le (min_le_right _ _)).trans ht'.1)
    ⟨?_, ?_⟩
  · refine (antitone_volume_superlevel hui hs.1 hs'.1.le).trans_lt (hδs ?_)
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs'.1)]
    linarith [hs'.2.trans_le (min_le_left _ _)]
  · refine lt_of_le_of_lt (neg_le_neg (Real.log_le_log ht.1 ht'.1.le)) (hb.trans_le ?_)
    exact antitone_volume_superlevel hui ht'1.1 ht'.2.le

/-- The two distribution functions have the same integral. -/
private lemma integral_volume_superlevel {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1) :
    ∫ t in (0 : ℝ)..1, volume.real {z | t < fockDensity f z} = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine Eq.trans ?_ (integral_fockDensity h1)
  rw [Integrable.integral_eq_integral_meas_lt hf.integrable
      (ae_of_all _ (fockDensity_nonneg f))]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun t ht ↦ ?_).symm
  have ht1 : 1 < t := not_le.1 fun h ↦ ht.2 ⟨ht.1, h⟩
  have : {z | t < fockDensity f z} = ∅ := eq_empty_of_forall_notMem fun z (hz : t < _) ↦
    (hz.trans_le (fockDensity_le_one hf h1 z)).not_gt ht1
  rw [this, measureReal_empty]

/-- The crossing point of the distribution function of `f` with `log (1/t)`. -/
private lemma exists_crossing {f : ℂ → ℂ} (hf : MemFock f) (h1 : fockNorm f = 1) :
    ∃ ts ∈ Ioc (0 : ℝ) 1,
      (∀ t ∈ Ioo 0 ts, -Real.log t ≤ volume.real {z | t < fockDensity f z}) ∧
      ∀ t ∈ Ioo ts 1, volume.real {z | t < fockDensity f z} ≤ -Real.log t := by
  set μ : ℝ → ℝ := fun t ↦ volume.real {z | t < fockDensity f z}
  set A := {t ∈ Ioo (0 : ℝ) 1 | -Real.log t < μ t}
  have hbdd : BddAbove A := ⟨1, fun a ha ↦ ha.1.2.le⟩
  rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
  swap
  · have h1A : sSup A ≤ 1 := csSup_le ⟨a, ha⟩ fun b hb ↦ hb.1.2.le
    refine ⟨sSup A, ⟨ha.1.1.trans_le (le_csSup hbdd ha), h1A⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ ht.2
      by_contra h
      exact not_crossing hf h1 ⟨ht.1, htb.trans hb.1.2⟩ hb.1 htb (not_le.1 h) hb.2
    · by_contra h
      exact ht.1.not_ge (le_csSup hbdd ⟨⟨(ha.1.1.trans_le (le_csSup hbdd ha)).trans ht.1, ht.2⟩,
        not_le.1 h⟩)
  have hle (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : μ t ≤ -Real.log t := by
    by_contra h
    have : t ∈ A := ⟨ht, not_le.1 h⟩
    rw [hA] at this
    exact this
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun t ht ↦ ?_, fun t ht ↦ absurd ht.2 ht.1.not_gt⟩
  have hμi : IntervalIntegrable μ volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (by rw [integral_volume_superlevel hf h1]; exact one_ne_zero)
  have hli : IntervalIntegrable (fun t ↦ -Real.log t) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.neg
  have h0 : ∫ t in (0 : ℝ)..1, (-Real.log t - μ t) = 0 := by
    rw [intervalIntegral.integral_sub hli hμi, integral_volume_superlevel hf h1,
      intervalIntegral.integral_neg, integral_log]
    norm_num
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] fun t ↦ -Real.log t - μ t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact sub_nonneg.2 (hle t ht)
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hnn
    (hli.sub hμi)).1 h0
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
  by_contra h
  have hlog : ContinuousAt (fun x ↦ -Real.log x) t := (Real.continuousAt_log ht.1.ne').neg
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1
    (hlog.eventually_const_lt (not_le.1 h))
  obtain ⟨t', ht', hp⟩ := exists_mem_Ioo_of_ae hae
    (show t < min (t + δ) 1 from lt_min (lt_add_of_pos_right t hδ) ht.2)
  have h2 := hp ⟨ht.1.trans ht'.1, (ht'.2.trans_le (min_le_right _ _)).le⟩
  have h3 : μ t < -Real.log t' := hδt (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht'.1)]
    linarith [ht'.2.trans_le (min_le_left _ _)])
  have h4 : μ t' ≤ μ t := antitone_volume_superlevel hf.integrable ht.1 ht'.1.le
  simp only [Pi.zero_apply] at h2
  linarith

/-- Integrability of `Φ'(t) log (1/t)` from that of `Φ'(t) μ(t)` and the crossing. -/
private lemma intervalIntegrable_log_of_crossing {Φ μ : ℝ → ℝ}
    (hs : IntervalIntegrable (rightSlope Φ) volume 0 1)
    (hΦμ : IntervalIntegrable (fun t ↦ rightSlope Φ t * μ t) volume 0 1) {ts : ℝ}
    (hts : ts ∈ Ioc (0 : ℝ) 1) (hlow : ∀ t ∈ Ioo 0 ts, -Real.log t ≤ μ t) :
    IntervalIntegrable (fun t ↦ rightSlope Φ t * -Real.log t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hs hΦμ ⊢
  refine (hΦμ.abs.add (hs.abs.const_mul (-Real.log ts))).mono'
    (hs.aestronglyMeasurable.mul Real.measurable_log.neg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ne volume ts)] with t ht hne
  have hl : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2.le)
  have hlts : 0 ≤ -Real.log ts := neg_nonneg.2 (Real.log_nonpos hts.1.le hts.2)
  simp only [Pi.add_apply]
  rw [norm_mul, Real.norm_of_nonneg hl, Real.norm_eq_abs, abs_mul]
  rcases hne.lt_or_gt with h | h
  · have h2 := (hlow t ⟨ht.1, h⟩).trans (le_abs_self _)
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hlts (abs_nonneg _)))
  · have h2 : -Real.log t ≤ -Real.log ts := neg_le_neg (Real.log_le_log hts.1 h.le)
    rw [mul_comm (-Real.log ts)]
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- The analogue in `ℱ²` of the estimate in the proof of Theorem 1.2, and the crossing of the
distribution functions. -/
theorem exists_fock_crossing {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∀ f : ℂ → ℂ, MemFock f → fockNorm f = 1 →
      c * (1 - ⨆ z, fockDensity f z) ≤
        ∫ t in t₀..1, (-Real.log t - volume.real {z | t < fockDensity f z}) ∧
      ∃ ts ∈ Ioc (0 : ℝ) 1,
        (∀ t ∈ Ioo 0 ts, -Real.log t ≤ volume.real {z | t < fockDensity f z}) ∧
        ∀ t ∈ Ioo ts 1, volume.real {z | t < fockDensity f z} ≤ -Real.log t := by
  obtain ⟨C₃, hC₃, h3⟩ := exists_le_rightMass
  obtain ⟨c, hc, h5⟩ := exists_le_integral_sub ht₀ hC₃.1
  refine ⟨c, hc, fun f hf h1 ↦ ⟨?_, exists_crossing hf h1⟩⟩
  obtain ⟨P, hP, hlim⟩ := exists_seq_polynomial hf h1
  have hsup {g : ℂ → ℂ} (hg : MemFock g) (hg1 : fockNorm g = 1) :
      ⨆ z, fockDensity g z = (1 - fockKernelDist g ^ 2 / 2) ^ 2 := by
    have h0 : 0 ≤ ⨆ z, fockDensity g z := Real.iSup_nonneg (fockDensity_nonneg g)
    rw [hg.fockKernelDist_sq hg1]
    conv_lhs => rw [← Real.sq_sqrt h0]
    ring
  have hS : Tendsto (fun k ↦ ⨆ z, fockDensity (fun z ↦ (P k).eval z) z) atTop
      (𝓝 (⨆ z, fockDensity f z)) := by
    rw [hsup hf h1]
    refine Tendsto.congr (fun k ↦ (hsup (memFock_polynomial (P k)) (hP k)).symm) ?_
    exact ((((tendsto_fockKernelDist hf hlim).pow 2).div_const 2).const_sub 1).pow 2
  have hv := tendsto_volume_superlevel (measurable_fockDensity hf) hf.integrable
    (fun k ↦ (memFock_polynomial (P k)).integrable) (tendsto_integral_abs_sub hf h1 hP hlim)
  refine le_of_tendsto_of_tendsto' ((hS.const_sub 1).const_mul c) ?_
    fun k ↦ le_integral_polynomial ht₀ h3 h5 (hP k)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ -Real.log t₀ + 1 / t₀) (Eventually.of_forall fun k ↦ ?_)
    (Eventually.of_forall fun k ↦ ae_of_all _ fun t ht ↦ ?_) intervalIntegrable_const ?_
  · have hm : AntitoneOn (fun t ↦ volume.real {z | t < fockDensity (fun z ↦ (P k).eval z) z})
        (Ioc t₀ 1) := fun a ha b _ hab ↦ antitone_volume_superlevel
      (memFock_polynomial (P k)).integrable (ht₀.1.trans ha.1) hab
    rw [uIoc_of_le ht₀.2.le]
    exact (Real.measurable_log.neg.aemeasurable.sub
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hm)).aestronglyMeasurable
  · rw [uIoc_of_le ht₀.2.le] at ht
    have ht0 : 0 < t := ht₀.1.trans ht.1
    have h2 := (volume_superlevel_le (fockDensity_nonneg _)
      (memFock_polynomial (P k)).integrable (integral_fockDensity (hP k)) ht0).trans
      (one_div_le_one_div_of_le ht₀.1 ht.1.le)
    have h3' : 0 ≤ volume.real {z | t < fockDensity (fun z ↦ (P k).eval z) z} :=
      measureReal_nonneg
    have h4 : -Real.log t ≤ -Real.log t₀ := neg_le_neg (Real.log_le_log ht₀.1 ht.1.le)
    have h5' : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht0.le ht.2)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · filter_upwards [hv] with t ht htm
    rw [uIoc_of_le ht₀.2.le] at htm
    exact (ht (ht₀.1.trans htm.1)).const_sub _

/-- **Corollary 4.2**, if the entropy of `f` is finite, that is, if `Φ(|f|² e^{-π|z|²})` is
integrable. If it is `+∞` there is nothing to prove. -/
theorem corollary4_2 {Φ : ℝ → ℝ} (hΦ : IsEntropyFunction Φ) :
    ∃ c > 0, ∀ f : ℂ → ℂ, MemFock f → fockNorm f = 1 →
      Integrable (fun z ↦ Φ (fockDensity f z)) →
        Integrable (fun z : ℂ ↦ Φ (fockDensity (fun _ ↦ 1) z)) ∧
        fockKernelDist f ^ 2 ≤ c * (fockWehrlEntropy Φ f - fockWehrlEntropy Φ fun _ ↦ 1) := by
  obtain ⟨a, b, ha, hab, hb, hlt⟩ := hΦ.exists_rightSlope_lt
  obtain ⟨ca, hca, hA⟩ := exists_fock_crossing (t₀ := a) ⟨ha, hab.trans hb⟩
  obtain ⟨cb, hcb, hB⟩ := exists_fock_crossing (t₀ := b) ⟨ha.trans hab, hb⟩
  set gap := rightSlope Φ b - rightSlope Φ a with hgapdef
  have hgap : 0 < gap := sub_pos.2 hlt
  have hm : 0 < min ca cb := lt_min hca hcb
  refine ⟨2 / (gap * min ca cb), by positivity, fun f hf h1 hi ↦ ?_⟩
  obtain ⟨hIa, ts, hts, hlow, hup⟩ := hA f hf h1
  obtain ⟨hIb, -⟩ := hB f hf h1
  have hint := integral_volume_superlevel hf h1
  have hdist := hf.fockKernelDist_sq h1
  set u := fockDensity f with hu
  have hu01 (z : ℂ) : u z ∈ Icc (0 : ℝ) 1 :=
    ⟨fockDensity_nonneg _ _, fockDensity_le_one hf h1 z⟩
  set μ : ℝ → ℝ := fun t ↦ volume.real {z | t < u z}
  obtain ⟨hΦμ, hΦf⟩ := hΦ.integral_comp_eq hu01 hf.integrable hi
  obtain ⟨hs, -⟩ := eq_integral_rightSlope hΦ
  have hlog := intervalIntegrable_log_of_crossing hs hΦμ hts hlow
  have hi1 : Integrable fun z ↦ Φ (fockDensity (fun _ ↦ 1) z) := by
    refine integrable_comp_of_le hΦ hlog (measurable_fockDensity memFock_one)
      fockDensity_one_mem memFock_one.integrable one_pos (ae_of_all _ fun t ht ↦ ?_)
    rw [volume_superlevel_one ht, one_mul, one_div, Real.log_inv]
  refine ⟨hi1, ?_⟩
  have hΦ1 : ∫ z, Φ (fockDensity (fun _ ↦ 1) z) =
      ∫ t in (0 : ℝ)..1, rightSlope Φ t * -Real.log t := by
    rw [(hΦ.integral_comp_eq fockDensity_one_mem memFock_one.integrable hi1).2,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [volume_superlevel_one ht]
  have hμi : IntervalIntegrable μ volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hint]; exact one_ne_zero)
  have hli : IntervalIntegrable (fun t ↦ -Real.log t) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.neg
  set S := ⨆ z, u z
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun z ↦ (hu01 z).1
  have hS1 : S ≤ 1 := ciSup_le fun z ↦ (hu01 z).2
  have heq : ∫ t in (0 : ℝ)..1, μ t = ∫ t in (0 : ℝ)..1, -Real.log t := by
    norm_num [hint, intervalIntegral.integral_neg, integral_log]
  have key := hΦ.le_integral_rightSlope_mul (μ := μ) (ν := fun t ↦ -Real.log t) (ts := ts)
    (δ := min ca cb * (1 - S)) ha hab hb hts hμi hli hΦμ hlog heq hlow hup
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.2 hS1)).trans hIa)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.2 hS1)).trans hIb)
  rw [← hgapdef] at key
  simp only [mul_sub (rightSlope Φ _)] at key
  rw [intervalIntegral.integral_sub hlog hΦμ, ← hΦ1, ← hΦf] at key
  have hD : fockKernelDist f ^ 2 ≤ 2 * (1 - S) := by
    have : S ≤ √S := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hdist]
    linarith
  rw [fockWehrlEntropy, fockWehrlEntropy, neg_sub_neg, ← hu, div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hgap hm)]
  refine (mul_le_mul_of_nonneg_right hD (mul_pos hgap hm).le).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left key zero_le_two)
  ring

end ConcStab
