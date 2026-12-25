/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs
public import ConcStab.Riesz.Polarization
import ConcStab.Riesz.Spheres
import ConcStab.Riesz.Compactness
import AnalysisToolkit.Sphere.Euclidean.Geodesic

/-!
# The Riesz rearrangement inequality on the sphere (Theorem 7.1)

The paper quotes it from Baernstein's book. The proof here is by two-point symmetrization and the
theorem of Arzelà and Ascoli.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal NNReal Topology BoundedContinuousFunction

namespace ConcStab

variable {n : ℕ}

/-- Every function has a symmetric decreasing rearrangement. If `f` is not measurable, the sets
`{f > t}` are measured with the outer measure. -/
theorem exists_isSymmRearrangement (hn : n ≠ 0) (e : Sph n) (f : Sph n → ℝ≥0∞) :
    ∃ fs, IsSymmRearrangement e f fs := by
  set F : ℝ → ℝ≥0∞ := fun r ↦ normSphereMeasure n {x | dist x e < r}
  set G : ℝ≥0∞ → ℝ≥0∞ := fun t ↦ normSphereMeasure n {x | t < f x}
  set fs : Sph n → ℝ≥0∞ := fun x ↦ sSup {t | F (dist x e) < G t}
  have hF : Monotone F := fun a b hab ↦
    measure_mono fun x (hx : dist x e < a) ↦ hx.trans_le hab
  have hG : Antitone G := fun a b hab ↦
    measure_mono fun x (hx : b < f x) ↦ hab.trans_lt hx
  have hsup : ∀ x t, t < fs x ↔ F (dist x e) < G t := by
    intro x t
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨s, hs, hts⟩ := lt_sSup_iff.1 h
      exact lt_of_lt_of_le hs (hG hts.le)
    have ht : t < ⊤ := by
      refine lt_top_iff_ne_top.2 fun htop ↦ ?_
      simp [G, htop] at h
    obtain ⟨u, hu, hut, hlim⟩ := exists_seq_strictAnti_tendsto' ht
    have hU : {x | t < f x} = ⋃ k, {x | u k < f x} := by
      ext y
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hy ↦ (hlim.eventually_lt_const hy).exists,
        fun ⟨k, hk⟩ ↦ (hut k).1.trans hk⟩
    have hmo : Monotone fun k ↦ {x | u k < f x} := fun a b hab y (hy : u a < f y) ↦
      (hu.antitone hab).trans_lt hy
    simp only [G, hU, hmo.measure_iUnion, lt_iSup_iff] at h
    obtain ⟨k, hk⟩ := h
    exact (hut k).1.trans_le (le_sSup hk)
  have hset : ∀ t, {x | t < fs x} = {x | F (dist x e) < G t} := fun t ↦ by
    ext x
    exact hsup x t
  refine ⟨fs, measurable_of_Ioi fun t ↦ ?_, fun x y hxy ↦ ?_, fun t ↦ ?_⟩
  · change MeasurableSet {x | t < fs x}
    rw [hset]
    exact measurableSet_lt (hF.measurable.comp (by fun_prop)) measurable_const
  · exact sSup_le_sSup fun t (ht : F (dist y e) < G t) ↦ (hF hxy).trans_lt ht
  rw [hset]
  change normSphereMeasure n {x | F (dist x e) < G t} = G t
  rcases eq_zero_or_pos (G t) with h0 | h0
  · simp [h0]
  obtain ⟨R, hR, hiff⟩ := exists_radius hn e h0 prob_le_one
  rw [← hR]
  congr 1
  ext x
  rw [hR]
  exact hiff (dist x e)

/-- A rearrangement with nonnegative real values decreases with the distance to the pole. -/
private theorem anti_of_isSymmRearrangement {e : Sph n} {f : Sph n → ℝ≥0∞} {fs : Sph n → ℝ}
    (hfs : IsSymmRearrangement e f fun x ↦ ENNReal.ofReal (fs x)) (hfs0 : ∀ x, 0 ≤ fs x) :
    ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x :=
  fun x y h ↦ (ENNReal.ofReal_le_ofReal_iff (hfs0 x)).1 (hfs.anti x y h)

/-- A nonnegative function is measurable if its values in `ℝ≥0∞` are. -/
private theorem measurable_of_ofReal {α : Type*} [MeasurableSpace α] {a : α → ℝ}
    (h : Measurable fun x ↦ ENNReal.ofReal (a x)) (h0 : ∀ x, 0 ≤ a x) : Measurable a := by
  simpa only [ENNReal.toReal_ofReal (h0 _)] using h.ennreal_toReal

/-- The superlevel sets of two nonnegative real functions, from those of the functions with values
in `ℝ≥0∞`. -/
private theorem superlevel_of_ofReal {f g : Sph n → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h : ∀ t, normSphereMeasure n {x | t < ENNReal.ofReal (f x)} =
      normSphereMeasure n {x | t < ENNReal.ofReal (g x)}) (t : ℝ) :
    normSphereMeasure n {x | t < f x} = normSphereMeasure n {x | t < g x} := by
  rcases lt_or_ge t 0 with ht | ht
  · have : ∀ a : Sph n → ℝ, (∀ x, 0 ≤ a x) → {x | t < a x} = univ := fun a ha ↦
      eq_univ_of_forall fun x ↦ ht.trans_le (ha x)
    rw [this f hf0, this g hg0]
  · have : ∀ a : Sph n → ℝ, {x | ENNReal.ofReal t < ENNReal.ofReal (a x)} = {x | t < a x} :=
      fun a ↦ by
        ext x
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
    simpa only [this] using h (ENNReal.ofReal t)

/-- An antitone kernel of the distance is a bounded measurable function of the two points. -/
private theorem exists_kernel {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∃ (W : Sph n × Sph n → ℝ) (C : ℝ), Measurable W ∧ (∀ z, ‖W z‖ ≤ C) ∧
      ∀ a b : Sph n → ℝ, Measurable a → Measurable b → (∃ A, ∀ x, ‖a x‖ ≤ A) →
        (∃ B, ∀ x, ‖b x‖ ≤ B) →
        ∫ x, ∫ y, a x * b y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n =
          pairing W a b := by
  set ψ : ℝ → ℝ := fun t ↦ φ (max t 0) with hψ
  have hψa : Antitone ψ := antitone_comp_max_zero hφ
  have hWm : Measurable fun z : Sph n × Sph n ↦ ψ (dist z.1 z.2) :=
    hψa.measurable.comp measurable_dist
  have hWb : ∀ z : Sph n × Sph n, ‖ψ (dist z.1 z.2)‖ ≤ max ‖ψ 2‖ ‖ψ 0‖ := fun z ↦
    abs_le_max_abs_abs (hψa (sphere_dist_le_two z.1 z.2)) (hψa dist_nonneg)
  refine ⟨_, _, hWm, hWb, fun a b ha hb ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  have h : ∀ x y : Sph n, φ (dist x y) = ψ (dist x y) := fun x y ↦ by
    simp only [hψ, max_eq_left dist_nonneg]
  simp only [h]
  exact integral_integral (integrable_pairing hWm ha hb hWb hA hB)

/-- A nonnegative Lipschitz function belongs to its class. -/
private theorem mem_lawClass_self {f : Sph n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hf0 : ∀ x, 0 ≤ f x) :
    BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩ ∈
      lawClass K (.mkOfCompact ⟨f, hf.continuous⟩) := by
  refine ⟨hf, fun x ↦ ⟨hf0 x, ?_⟩, fun _ ↦ rfl⟩
  exact (le_abs_self _).trans
    ((BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩).norm_coe_le_norm x)

/-- The members of the class of `f` have the superlevel sets of a rearrangement of `f`. -/
private theorem superlevel_of_mem_lawClass {e : Sph n} {f fs : Sph n → ℝ} {K : ℝ≥0}
    {h : Sph n →ᵇ ℝ} {hc : Continuous f}
    (hh : h ∈ lawClass K (.mkOfCompact ⟨f, hc⟩)) (hf : LipschitzWith K f)
    (hfs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ENNReal.ofReal (fs x))
    (hf0 : ∀ x, 0 ≤ f x) (hfs0 : ∀ x, 0 ≤ fs x) (t : ℝ) :
    normSphereMeasure n {x | t < fs x} = normSphereMeasure n {x | t < h x} := by
  have hm := hf.continuous.measurable
  rw [superlevel_of_ofReal hfs0 hf0 hfs.measure_eq]
  exact ((map_eq_iff_superlevel h.continuous.measurable hm).1
    (map_eq_of_integral_comp h.continuous.measurable hm hh.2.2) t).symm

/-- The classes are invariant under polarization. -/
private theorem exists_polarize_mem_lawClass (v : Sph n) {K : ℝ≥0} {f h : Sph n →ᵇ ℝ}
    (hh : h ∈ lawClass K f) :
    ∃ h' ∈ lawClass K f, ⇑h' = polarize v h := by
  have hL := lipschitzWith_polarize v hh.1
  refine ⟨.mkOfCompact ⟨_, hL.continuous⟩, ⟨hL, fun x ↦ ?_, fun φ ↦ ?_⟩, rfl⟩
  · change polarize v h x ∈ Icc 0 ‖f‖
    unfold polarize
    split_ifs
    · rcases max_choice (h x) (h (reflect v x)) with e | e <;> rw [e] <;> exact hh.2.1 _
    · rcases min_choice (h x) (h (reflect v x)) with e | e <;> rw [e] <;> exact hh.2.1 _
  · have hm := h.continuous.measurable
    have hm' := hL.continuous.measurable
    have hmap := (map_eq_iff_superlevel hm' hm).2 (measure_lt_polarize v hm)
    have h1 := integral_map (μ := normSphereMeasure n) hm'.aemeasurable
      (φ.continuous.aestronglyMeasurable)
    have h2 := integral_map (μ := normSphereMeasure n) hm.aemeasurable
      (φ.continuous.aestronglyMeasurable)
    rw [hmap, h2] at h1
    exact h1.symm.trans (hh.2.2 φ)

/-- Among the pairs of the classes of `f` and `g` that do not decrease the bilinear form, one that
is nearest to the pair of the rearrangements is that pair. -/
private theorem exists_lawClass_ae_eq (hn : n ≠ 0) {e : Sph n} {f g fs gs : Sph n → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ENNReal.ofReal (fs x))
    (hgs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (g x)) fun x ↦ ENNReal.ofReal (gs x))
    (hfs0 : ∀ x, 0 ≤ fs x) (hgs0 : ∀ x, 0 ≤ gs x) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0))
    {W : Sph n × Sph n → ℝ} {C : ℝ} (hWm : Measurable W) (hWb : ∀ z, ‖W z‖ ≤ C)
    (hW : ∀ a b : Sph n → ℝ, Measurable a → Measurable b → (∃ A, ∀ x, ‖a x‖ ≤ A) →
      (∃ B, ∀ x, ‖b x‖ ≤ B) →
      ∫ x, ∫ y, a x * b y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n =
        pairing W a b) :
    ∃ h k : Sph n →ᵇ ℝ, pairing W f g ≤ pairing W h k ∧ h =ᵐ[normSphereMeasure n] fs ∧
      k =ᵐ[normSphereMeasure n] gs := by
  have hfa := anti_of_isSymmRearrangement hfs hfs0
  have hga := anti_of_isSymmRearrangement hgs hgs0
  obtain ⟨hfsm, _, hfb⟩ := measurable_and_bounded_of_anti hfa
  obtain ⟨hgsm, _, hgb⟩ := measurable_and_bounded_of_anti hga
  set f0 : Sph n →ᵇ ℝ := .mkOfCompact ⟨f, hf.continuous⟩
  set g0 : Sph n →ᵇ ℝ := .mkOfCompact ⟨g, hg.continuous⟩
  set T := (lawClass K f0 ×ˢ lawClass K g0) ∩ {p | pairing W f0 g0 ≤ pairing W p.1 p.2}
  have hTc : IsCompact T := ((isCompact_lawClass K f0).prod (isCompact_lawClass K g0)).inter_right
    (isClosed_le continuous_const (continuous_pairing hWm hWb))
  set D : (Sph n →ᵇ ℝ) × (Sph n →ᵇ ℝ) → ℝ := fun p ↦
    (∫ x, (p.1 x - fs x) ^ 2 ∂normSphereMeasure n) +
      ∫ x, (p.2 x - gs x) ^ 2 ∂normSphereMeasure n with hD
  have hDc : Continuous D :=
    ((continuous_integral_sub_sq hfsm hfb).comp continuous_fst).add
      ((continuous_integral_sub_sq hgsm hgb).comp continuous_snd)
  obtain ⟨⟨h, k⟩, ⟨⟨hh, hk⟩, hJ⟩, hmin⟩ :=
    hTc.exists_isMinOn ⟨(f0, g0), ⟨mem_lawClass_self hf hf0, mem_lawClass_self hg hg0⟩,
      show pairing W f0 g0 ≤ pairing W f0 g0 from le_refl _⟩ hDc.continuousOn
  have hhs := superlevel_of_mem_lawClass hh hf hfs hf0 hfs0
  have hks := superlevel_of_mem_lawClass hk hg hgs hg0 hgs0
  -- a minimizer is the pair of the rearrangements
  refine ⟨h, k, hJ, ?_⟩
  by_contra hne
  obtain ⟨v, -, hlt⟩ : ∃ v : Sph n,
      0 ≤ inner ℝ (e : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
      (∫ x, (polarize v h x - fs x) ^ 2 ∂normSphereMeasure n) +
        (∫ x, (polarize v k x - gs x) ^ 2 ∂normSphereMeasure n) < D (h, k) := by
    rcases not_and_or.1 hne with hne | hne
    · obtain ⟨v, hv, hlt⟩ := exists_integral_sub_sq_polarize_lt hn h.continuous hfa hhs hne
      exact ⟨v, hv, add_lt_add_of_lt_of_le hlt
        (integral_sub_sq_polarize_le hv k.continuous hga)⟩
    · obtain ⟨v, hv, hlt⟩ := exists_integral_sub_sq_polarize_lt hn k.continuous hga hks hne
      exact ⟨v, hv, add_lt_add_of_le_of_lt
        (integral_sub_sq_polarize_le hv h.continuous hfa) hlt⟩
  obtain ⟨h', hh', e1⟩ := exists_polarize_mem_lawClass v hh
  obtain ⟨k', hk', e2⟩ := exists_polarize_mem_lawClass v hk
  have hJ' : pairing W h k ≤ pairing W h' k' := by
    have h2 := integral_le_integral_polarize v h.continuous k.continuous hφ
    rw [← e1, ← e2, hW _ _ h.continuous.measurable k.continuous.measurable
        ⟨_, h.norm_coe_le_norm⟩ ⟨_, k.norm_coe_le_norm⟩,
      hW _ _ h'.continuous.measurable k'.continuous.measurable
        ⟨_, h'.norm_coe_le_norm⟩ ⟨_, k'.norm_coe_le_norm⟩] at h2
    exact h2
  have hmem : (h', k') ∈ T := ⟨⟨hh', hk'⟩, le_trans hJ hJ'⟩
  have := isMinOn_iff.1 hmin _ hmem
  refine hlt.not_ge (this.trans_eq ?_)
  simp only [hD, e1, e2]

/-- The Riesz inequality for Lipschitz functions and a kernel with real values. -/
theorem riesz_lipschitz (hn : n ≠ 0) {e : Sph n} {f g fs gs : Sph n → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ENNReal.ofReal (fs x))
    (hgs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (g x)) fun x ↦ ENNReal.ofReal (gs x))
    (hfs0 : ∀ x, 0 ≤ fs x) (hgs0 : ∀ x, 0 ≤ gs x)
    {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∫ x, ∫ y, f x * g y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n ≤
      ∫ x, ∫ y, fs x * gs y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n := by
  have hfa := anti_of_isSymmRearrangement hfs hfs0
  have hga := anti_of_isSymmRearrangement hgs hgs0
  obtain ⟨hfsm, _, hfb⟩ := measurable_and_bounded_of_anti hfa
  obtain ⟨hgsm, _, hgb⟩ := measurable_and_bounded_of_anti hga
  obtain ⟨W, C, hWm, hWb, hW⟩ := exists_kernel (n := n) hφ
  obtain ⟨h, k, hJ, hae₁, hae₂⟩ :=
    exists_lawClass_ae_eq hn hf hg hf0 hg0 hfs hgs hfs0 hgs0 hφ hWm hWb hW
  have hfb' := hf.continuous.bounded_above_of_compact_support (.of_compactSpace f)
  have hgb' := hg.continuous.bounded_above_of_compact_support (.of_compactSpace g)
  rw [hW f g hf.continuous.measurable hg.continuous.measurable hfb' hgb',
    hW fs gs hfsm hgsm ⟨_, hfb⟩ ⟨_, hgb⟩]
  refine le_trans hJ (le_of_eq (integral_congr_ae ?_))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hae₁,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hae₂] with z h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2]

/-! ### Indicators -/

/-- The superlevel sets of an indicator. -/
theorem setOf_lt_indicator_one {α : Type*} (S : Set α) (t : ℝ≥0∞) :
    {x | t < S.indicator (1 : α → ℝ≥0∞) x} = if t < 1 then S else ∅ := by
  ext x
  by_cases hx : x ∈ S <;> split_ifs with ht <;> simp [hx, ht]

/-- The superlevel sets of a rearrangement are rearrangements of the superlevel sets. -/
private theorem IsSymmRearrangement.superlevel {e : Sph n} {f fs : Sph n → ℝ≥0∞}
    (h : IsSymmRearrangement e f fs) (c : ℝ≥0∞) :
    IsSymmRearrangement e ({x | c < f x}.indicator 1) ({x | c < fs x}.indicator 1) := by
  have hm : MeasurableSet {x | c < fs x} := measurableSet_lt measurable_const h.measurable
  refine ⟨measurable_one.indicator hm, fun x y hxy ↦ ?_, fun t ↦ ?_⟩
  · by_cases hy : y ∈ {x | c < fs x}
    · have hx : x ∈ {x | c < fs x} := lt_of_lt_of_le hy (h.anti x y hxy)
      simp only [indicator_of_mem hy, indicator_of_mem hx, Pi.one_apply, le_refl]
    · simp only [indicator_of_notMem hy, zero_le]
  rw [setOf_lt_indicator_one, setOf_lt_indicator_one]
  split_ifs
  exacts [h.measure_eq c, rfl]

/-- A rearrangement of an indicator is the indicator of a set of the same area, which contains
every point that is nearer to the pole than one of its points. -/
private theorem isSymmRearrangement_indicator {e : Sph n} {A As : Set (Sph n)}
    (h : IsSymmRearrangement e (A.indicator 1) (As.indicator 1)) :
    MeasurableSet As ∧ normSphereMeasure n As = normSphereMeasure n A ∧
      ∀ x y, dist x e ≤ dist y e → y ∈ As → x ∈ As := by
  have key : ∀ S : Set (Sph n), {x | 0 < S.indicator (1 : Sph n → ℝ≥0∞) x} = S := fun S ↦ by
    rw [setOf_lt_indicator_one, ite_eq_left zero_lt_one]
  refine ⟨(measurable_indicator_const_iff (1 : ℝ≥0∞)).1 h.measurable, ?_, fun x y hxy hy ↦ ?_⟩
  · simpa only [key] using h.measure_eq 0
  · by_contra hx
    have := h.anti x y hxy
    rw [indicator_of_mem hy, indicator_of_notMem hx] at this
    exact one_ne_zero (nonpos_iff_eq_zero.1 this)

/-- Indicators of measurable sets are approximated in `L¹` by Lipschitz functions with values in
`[0, 1]`. -/
private theorem exists_lipschitz_approx {A : Set (Sph n)} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 < ε) : ∃ (h : Sph n → ℝ) (K : ℝ≥0), LipschitzWith K h ∧ (∀ x, h x ∈ Icc (0 : ℝ) 1) ∧
      ∫ x, |h x - A.indicator 1 x| ∂normSphereMeasure n ≤ ε := by
  set μ := normSphereMeasure n
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using half_pos hε
  obtain ⟨F, hFA, hF, hAF⟩ := hA.exists_isClosed_lt_add (measure_ne_top μ A) hε2
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ by positivity
  have hlim := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF hδ
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const
    (ENNReal.lt_add_right (measure_ne_top μ F) hε2)).exists
  set h : Sph n → ℝ := fun x ↦ (thickenedIndicator (hδ k) F x : ℝ) with hh
  have h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.2 (thickenedIndicator_le_one (hδ k) F x)⟩
  have hL : LipschitzWith (1 / ((k : ℝ) + 1)).toNNReal⁻¹ h := .of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.dist_eq, Real.dist_eq, hh] using
      (lipschitzWith_thickenedIndicator (hδ k) F).dist_le_mul x y
  refine ⟨h, _, hL, h1, ?_⟩
  have hint : Integrable h μ := .of_bound hL.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h1 x).1]; exact (h1 x).2)
  have hi : ∀ S : Set (Sph n), MeasurableSet S → Integrable (S.indicator (1 : Sph n → ℝ)) μ :=
    fun S hS ↦ (integrable_const (1 : ℝ)).indicator hS
  have hpt : ∀ x, |h x - A.indicator 1 x| ≤
      h x - F.indicator 1 x + (A.indicator 1 x - F.indicator 1 x) := by
    intro x
    have hFh : F.indicator (1 : Sph n → ℝ) x ≤ h x := by
      refine indicator_le' (fun y hy ↦ ?_) (fun y _ ↦ (h1 y).1) x
      change 1 ≤ ((thickenedIndicator (hδ k) F y : ℝ≥0) : ℝ)
      rw [thickenedIndicator_one (hδ k) F hy, NNReal.coe_one]
    have hFA' : F.indicator (1 : Sph n → ℝ) x ≤ A.indicator 1 x :=
      indicator_le_indicator_of_subset hFA (fun _ ↦ zero_le_one) x
    rw [abs_le]
    constructor <;> linarith
  have hb : ∫ x, h x ∂μ ≤ μ.real F + ε / 2 := by
    have e : ∫⁻ x, ENNReal.ofReal (h x) ∂μ = ∫⁻ x, (thickenedIndicator (hδ k) F x : ℝ≥0∞) ∂μ :=
      lintegral_congr fun x ↦ ENNReal.ofReal_coe_nnreal
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (h1 x).1)
      hint.aestronglyMeasurable, e]
    refine (ENNReal.toReal_mono (by finiteness) hk.le).trans_eq ?_
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le, measureReal_def]
  have hAF' : μ.real A ≤ μ.real F + ε / 2 := by
    refine (ENNReal.toReal_mono (by finiteness) hAF.le).trans_eq ?_
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le, measureReal_def]
  have i1 : Integrable (fun x ↦ h x - F.indicator 1 x) μ := hint.sub (hi F hF.measurableSet)
  have i2 : Integrable (fun x ↦ A.indicator (1 : Sph n → ℝ) x - F.indicator 1 x) μ :=
    (hi A hA).sub (hi F hF.measurableSet)
  refine (integral_mono (hint.sub (hi A hA)).abs (i1.add i2) hpt).trans ?_
  rw [integral_add' i1 i2, integral_sub hint (hi F hF.measurableSet),
    integral_sub (hi A hA) (hi F hF.measurableSet), integral_indicator_one hA,
    integral_indicator_one hF.measurableSet]
  linarith

/-- A function with values in `[0, 1]` has a rearrangement with values in `[0, 1]`. -/
private theorem exists_rearrangement_Icc (hn : n ≠ 0) (e : Sph n) {h : Sph n → ℝ}
    (h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    ∃ hs : Sph n → ℝ, (∀ x, hs x ∈ Icc (0 : ℝ) 1) ∧
      IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (h x)) fun x ↦ ENNReal.ofReal (hs x) := by
  obtain ⟨H, hH⟩ := exists_isSymmRearrangement hn e fun x ↦ ENNReal.ofReal (h x)
  have htop : ∀ x, min (H x) 1 ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨fun x ↦ (min (H x) 1).toReal, fun x ↦ ⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (H x) 1)
  simp only [ENNReal.ofReal_toReal (htop _)]
  refine ⟨hH.measurable.min measurable_const, fun x y hxy ↦ min_le_min_right _ (hH.anti x y hxy),
    fun t ↦ ?_⟩
  rcases lt_or_ge t 1 with ht | ht
  · simp only [lt_min_iff, ht, and_true]
    exact hH.measure_eq t
  · have h2 : ∀ x, ¬ t < ENNReal.ofReal (h x) := fun x ↦
      not_lt.2 ((ENNReal.ofReal_le_one.2 (h1 x).2).trans ht)
    simp [lt_min_iff, not_lt.2 ht, h2]

/-- The `L¹` distance from a function with values in `[0, 1]` to an indicator. -/
private theorem integral_abs_sub_indicator {A : Set (Sph n)} (hA : MeasurableSet A)
    {h : Sph n → ℝ} (hm : Measurable h) (h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    Integrable h (normSphereMeasure n) ∧
      ∫ x, |h x - A.indicator 1 x| ∂normSphereMeasure n = (normSphereMeasure n).real A +
        (∫ x, h x ∂normSphereMeasure n) - 2 * ∫ x in A, h x ∂normSphereMeasure n := by
  have hint : Integrable h (normSphereMeasure n) := .of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h1 x).1]; exact (h1 x).2)
  have hi : Integrable (A.indicator (1 : Sph n → ℝ)) (normSphereMeasure n) :=
    (integrable_const (1 : ℝ)).indicator hA
  have hpt : ∀ x, |h x - A.indicator 1 x| = A.indicator 1 x + h x - 2 * A.indicator h x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply]
      rw [abs_of_nonpos (by linarith [(h1 x).2])]
      ring
    · simp only [indicator_of_notMem hx, sub_zero, mul_zero, zero_add]
      exact abs_of_nonneg (h1 x).1
  have i1 : Integrable (fun x ↦ A.indicator (1 : Sph n → ℝ) x + h x) (normSphereMeasure n) :=
    hi.add hint
  refine ⟨hint, ?_⟩
  simp only [hpt]
  rw [integral_sub i1 ((hint.indicator hA).const_mul 2), integral_add hi hint,
    integral_const_mul, integral_indicator_one hA, integral_indicator hA]

/-- The Hardy-Littlewood inequality for a function and a set. -/
private theorem setIntegral_le_rearrangement {e : Sph n} {A As : Set (Sph n)}
    (hA : IsSymmRearrangement e (A.indicator 1) (As.indicator 1)) {h hs : Sph n → ℝ}
    (hhs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (h x)) fun x ↦ ENNReal.ofReal (hs x))
    (hAm : MeasurableSet A) (h0 : ∀ x, 0 ≤ h x) (hs0 : ∀ x, 0 ≤ hs x)
    (hint : Integrable h (normSphereMeasure n))
    (hsint : Integrable hs (normSphereMeasure n)) :
    ∫ x in A, h x ∂normSphereMeasure n ≤ ∫ x in As, hs x ∂normSphereMeasure n := by
  obtain ⟨hAs, hμ, hdown⟩ := isSymmRearrangement_indicator hA
  set μ := normSphereMeasure n
  have hcake : ∀ (S : Set (Sph n)) (a : Sph n → ℝ), (∀ x, 0 ≤ a x) → Integrable a μ →
      ENNReal.ofReal (∫ x in S, a x ∂μ) = ∫⁻ t in Ioi (0 : ℝ), μ.restrict S {x | t < a x} := by
    intro S a ha hai
    rw [ofReal_integral_eq_lintegral_ofReal hai.restrict (ae_of_all _ ha)]
    exact lintegral_eq_lintegral_meas_lt _ (ae_of_all _ ha) hai.aemeasurable.restrict
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ hs0 x), hcake A h h0 hint,
    hcake As hs hs0 hsint]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  have heq := superlevel_of_ofReal hs0 h0 hhs.measure_eq t
  have hanti := anti_of_isSymmRearrangement hhs hs0
  rw [Measure.restrict_apply' hAm, Measure.restrict_apply' hAs]
  -- the two sets on the right are nested
  by_cases hsub : {x | t < hs x} ⊆ As
  · rw [inter_eq_self_of_subset_left hsub, heq]
    exact measure_mono inter_subset_left
  obtain ⟨x, hx : t < hs x, hxA⟩ := not_subset.1 hsub
  have hsub' : As ⊆ {x | t < hs x} := fun y hy ↦ by
    have hyx : dist y e ≤ dist x e := le_of_not_ge fun h ↦ hxA (hdown x y h hy)
    exact hx.trans_le (hanti y x hyx)
  rw [inter_eq_self_of_subset_right hsub', hμ]
  exact measure_mono inter_subset_right

/-- Rearrangement does not increase the `L¹` distance to an indicator. -/
private theorem integral_abs_sub_rearrangement_le {e : Sph n} {A As : Set (Sph n)}
    (hAm : MeasurableSet A) (hA : IsSymmRearrangement e (A.indicator 1) (As.indicator 1))
    {h hs : Sph n → ℝ} (hm : Measurable h) (hsm : Measurable hs)
    (h1 : ∀ x, h x ∈ Icc (0 : ℝ) 1) (hs1 : ∀ x, hs x ∈ Icc (0 : ℝ) 1)
    (hhs : IsSymmRearrangement e (fun x ↦ ENNReal.ofReal (h x)) fun x ↦ ENNReal.ofReal (hs x)) :
    ∫ x, |hs x - As.indicator 1 x| ∂normSphereMeasure n ≤
      ∫ x, |h x - A.indicator 1 x| ∂normSphereMeasure n := by
  obtain ⟨hAs, hμ, -⟩ := isSymmRearrangement_indicator hA
  obtain ⟨hint, e1⟩ := integral_abs_sub_indicator hAm hm h1
  obtain ⟨hsint, e2⟩ := integral_abs_sub_indicator hAs hsm hs1
  have hsup := superlevel_of_ofReal (fun x ↦ (hs1 x).1) (fun x ↦ (h1 x).1) hhs.measure_eq
  have hmap := (map_eq_iff_superlevel hsm hm).2 hsup
  have hI : ∫ x, hs x ∂normSphereMeasure n = ∫ x, h x ∂normSphereMeasure n := by
    have a := integral_map (μ := normSphereMeasure n) (f := id) hsm.aemeasurable
      aestronglyMeasurable_id
    have b := integral_map (μ := normSphereMeasure n) (f := id) hm.aemeasurable
      aestronglyMeasurable_id
    rw [hmap, b] at a
    exact a.symm
  have hHL := setIntegral_le_rearrangement hA hhs hAm (fun x ↦ (h1 x).1) (fun x ↦ (hs1 x).1)
    hint hsint
  have hμr : (normSphereMeasure n).real As = (normSphereMeasure n).real A := by
    rw [measureReal_def, hμ, measureReal_def]
  rw [e1, e2, hI, hμr]
  linarith

/-- The bilinear form is Lipschitz in `L¹` for functions with values in `[0, 1]`. -/
private theorem pairing_sub_le {W : Sph n × Sph n → ℝ} {C : ℝ} (hW : Measurable W)
    (hC : ∀ z, ‖W z‖ ≤ C) {a b a' b' : Sph n → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha' : Measurable a') (hb' : Measurable b') (h1 : ∀ x, a x ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ x, b x ∈ Icc (0 : ℝ) 1) (h3 : ∀ x, a' x ∈ Icc (0 : ℝ) 1)
    (h4 : ∀ x, b' x ∈ Icc (0 : ℝ) 1) :
    pairing W a b - pairing W a' b' ≤ C * ((∫ x, |a x - a' x| ∂normSphereMeasure n) +
      ∫ x, |b x - b' x| ∂normSphereMeasure n) := by
  have hn1 : ∀ c : Sph n → ℝ, (∀ x, c x ∈ Icc (0 : ℝ) 1) → ∀ x, ‖c x‖ ≤ 1 := fun c hc x ↦ by
    rw [Real.norm_of_nonneg (hc x).1]
    exact (hc x).2
  have hd : ∀ c c' : Sph n → ℝ, Measurable c → Measurable c' → (∀ x, c x ∈ Icc (0 : ℝ) 1) →
      (∀ x, c' x ∈ Icc (0 : ℝ) 1) → Integrable (fun x ↦ |c x - c' x|) (normSphereMeasure n) := by
    intro c c' hc hc' k k'
    refine (Integrable.of_bound (hc.sub hc').aestronglyMeasurable (1 + 1) (ae_of_all _ fun x ↦ ?_)
      ).abs
    exact (norm_sub_le _ _).trans (add_le_add (hn1 c k x) (hn1 c' k' x))
  have i1 := integrable_pairing hW ha hb hC (hn1 a h1) (hn1 b h2)
  have i2 := integrable_pairing hW ha' hb' hC (hn1 a' h3) (hn1 b' h4)
  have j1 : Integrable (fun z : Sph n × Sph n ↦ |a z.1 - a' z.1|)
      ((normSphereMeasure n).prod (normSphereMeasure n)) := (hd a a' ha ha' h1 h3).comp_fst _
  have j2 : Integrable (fun z : Sph n × Sph n ↦ |b z.2 - b' z.2|)
      ((normSphereMeasure n).prod (normSphereMeasure n)) := (hd b b' hb hb' h2 h4).comp_snd _
  have hsum := (integral_add j1 j2).trans (congrArg₂ (· + ·)
    (integral_fun_fst (μ := normSphereMeasure n) (ν := normSphereMeasure n)
      fun x ↦ |a x - a' x|)
    (integral_fun_snd (μ := normSphereMeasure n) (ν := normSphereMeasure n)
      fun x ↦ |b x - b' x|))
  simp only [probReal_univ, one_smul] at hsum
  rw [pairing, pairing, ← integral_sub i1 i2, ← hsum, ← integral_const_mul]
  refine integral_mono (i1.sub i2) ((j1.add j2).const_mul C) fun z ↦ ?_
  have : 0 ≤ C := (norm_nonneg _).trans (hC z)
  have key : |a z.1 * b z.2 - a' z.1 * b' z.2| ≤ |a z.1 - a' z.1| + |b z.2 - b' z.2| := by
    have e : a z.1 * b z.2 - a' z.1 * b' z.2 =
        (a z.1 - a' z.1) * b z.2 + a' z.1 * (b z.2 - b' z.2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (hn1 b h2 z.2)
    · exact mul_le_of_le_one_left (abs_nonneg _) (hn1 a' h3 z.1)
  calc a z.1 * b z.2 * W z - a' z.1 * b' z.2 * W z
      = (a z.1 * b z.2 - a' z.1 * b' z.2) * W z := by ring
    _ ≤ |a z.1 * b z.2 - a' z.1 * b' z.2| * ‖W z‖ := by
        rw [Real.norm_eq_abs, ← abs_mul]
        exact le_abs_self _
    _ ≤ (|a z.1 - a' z.1| + |b z.2 - b' z.2|) * C := by
        gcongr
        exact hC z
    _ = C * (|a z.1 - a' z.1| + |b z.2 - b' z.2|) := mul_comm _ _

/-- The Riesz inequality for indicators and a bounded kernel. -/
private theorem integral_indicator_le (hn : n ≠ 0) {e : Sph n} {A B As Bs : Set (Sph n)}
    (hA : IsSymmRearrangement e (A.indicator 1) (As.indicator 1))
    (hB : IsSymmRearrangement e (B.indicator 1) (Bs.indicator 1)) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ici 0)) :
    ∫ x, ∫ y, A.indicator 1 x * B.indicator 1 y * φ (dist x y)
        ∂normSphereMeasure n ∂normSphereMeasure n ≤
      ∫ x, ∫ y, As.indicator 1 x * Bs.indicator 1 y * φ (dist x y)
        ∂normSphereMeasure n ∂normSphereMeasure n := by
  obtain ⟨W, C, hWm, hWb, hW⟩ := exists_kernel (n := n) hφ
  have hAs := (isSymmRearrangement_indicator hA).1
  have hBs := (isSymmRearrangement_indicator hB).1
  have hi : ∀ S : Set (Sph n), ∀ x, S.indicator (1 : Sph n → ℝ) x ∈ Icc (0 : ℝ) 1 := fun S x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  have him : ∀ S : Set (Sph n), MeasurableSet S → Measurable (S.indicator (1 : Sph n → ℝ)) :=
    fun S hS ↦ measurable_one.indicator hS
  have hbd : ∀ c : Sph n → ℝ, (∀ x, c x ∈ Icc (0 : ℝ) 1) → ∃ D, ∀ x, ‖c x‖ ≤ D :=
    fun c hc ↦ ⟨1, fun x ↦ by rw [Real.norm_of_nonneg (hc x).1]; exact (hc x).2⟩
  rw [hW _ _ (him A hAm) (him B hBm) (hbd _ (hi A)) (hbd _ (hi B)),
    hW _ _ (him As hAs) (him Bs hBs) (hbd _ (hi As)) (hbd _ (hi Bs))]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hWb (e, e))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (4 * C + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨h, K, hL, h1, ha⟩ := exists_lipschitz_approx hAm hδ0
  obtain ⟨k, K', hL', k1, hb⟩ := exists_lipschitz_approx hBm hδ0
  have hm := hL.continuous.measurable
  have km := hL'.continuous.measurable
  obtain ⟨hs, s1, hhs⟩ := exists_rearrangement_Icc hn e h1
  obtain ⟨ks, t1, hks⟩ := exists_rearrangement_Icc hn e k1
  have hsm := measurable_of_ofReal hhs.measurable fun x ↦ (s1 x).1
  have ksm := measurable_of_ofReal hks.measurable fun x ↦ (t1 x).1
  have hR := riesz_lipschitz hn (hL.weaken (le_max_left K K')) (hL'.weaken (le_max_right K K'))
    (fun x ↦ (h1 x).1) (fun x ↦ (k1 x).1) hhs hks (fun x ↦ (s1 x).1) (fun x ↦ (t1 x).1) hφ
  rw [hW _ _ hm km (hbd _ h1) (hbd _ k1), hW _ _ hsm ksm (hbd _ s1) (hbd _ t1)] at hR
  have p1 := pairing_sub_le hWm hWb (him A hAm) (him B hBm) hm km (hi A) (hi B) h1 k1
  have p2 := pairing_sub_le hWm hWb hsm ksm (him As hAs) (him Bs hBs) s1 t1 (hi As) (hi Bs)
  have q1 := (integral_abs_sub_rearrangement_le hAm hA hm hsm h1 s1 hhs).trans ha
  have q2 := (integral_abs_sub_rearrangement_le hBm hB km ksm k1 t1 hks).trans hb
  simp only [abs_sub_comm (A.indicator 1 _), abs_sub_comm (B.indicator 1 _)] at p1
  have r1 := p1.trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) hC0)
  have r2 := p2.trans (mul_le_mul_of_nonneg_left (add_le_add q1 q2) hC0)
  have hδε : (4 * C + 1) * δ = ε := by
    rw [hδ]
    field_simp
  nlinarith

/-- The inequality for indicators, with values in `ℝ≥0∞` and a bounded kernel. -/
private theorem lintegral_sets_le_of_bounded (hn : n ≠ 0) {e : Sph n} {A B As Bs : Set (Sph n)}
    (hA : IsSymmRearrangement e (A.indicator 1) (As.indicator 1))
    (hB : IsSymmRearrangement e (B.indicator 1) (Bs.indicator 1)) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) {ψ : ℝ → ℝ≥0∞} (hψ : Antitone ψ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hψc : ∀ t, ψ t ≤ c) :
    ∫⁻ z, A.indicator 1 z.1 * B.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure n).prod (normSphereMeasure n) ≤
      ∫⁻ z, As.indicator 1 z.1 * Bs.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure n).prod (normSphereMeasure n) := by
  set φ : ℝ → ℝ := fun t ↦ (ψ t).toReal with hφ
  have hfin : ∀ t, ψ t ≠ ⊤ := fun t ↦ ne_top_of_le_ne_top hc (hψc t)
  have hφa : Antitone φ := fun a b hab ↦ ENNReal.toReal_mono (hfin a) (hψ hab)
  have hWm : Measurable fun z : Sph n × Sph n ↦ φ (dist z.1 z.2) :=
    hφa.measurable.comp measurable_dist
  have hWb : ∀ z : Sph n × Sph n, ‖φ (dist z.1 z.2)‖ ≤ c.toReal := fun z ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hc (hψc _)
  have key : ∀ S T : Set (Sph n), MeasurableSet S → MeasurableSet T →
      ∫⁻ z, S.indicator 1 z.1 * T.indicator 1 z.2 * ψ (dist z.1 z.2)
          ∂(normSphereMeasure n).prod (normSphereMeasure n) =
        ENNReal.ofReal (∫ x, ∫ y, S.indicator 1 x * T.indicator 1 y * φ (dist x y)
          ∂normSphereMeasure n ∂normSphereMeasure n) := by
    intro S T hS hT
    have h1 : ∀ U : Set (Sph n), ∀ x, ‖U.indicator (1 : Sph n → ℝ) x‖ ≤ 1 := fun U x ↦ by
      by_cases hx : x ∈ U <;> simp [hx]
    have hi := integrable_pairing hWm (measurable_one.indicator hS) (measurable_one.indicator hT)
      hWb (h1 S) (h1 T)
    have h0 : ∀ U : Set (Sph n), ∀ x, 0 ≤ U.indicator (1 : Sph n → ℝ) x := fun U x ↦
      indicator_nonneg (fun _ _ ↦ zero_le_one) x
    rw [integral_integral hi, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z ↦
      mul_nonneg (mul_nonneg (h0 S _) (h0 T _)) ENNReal.toReal_nonneg)]
    refine lintegral_congr fun z ↦ ?_
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ T <;>
      simp [h₁, h₂, hφ, ENNReal.ofReal_toReal (hfin _)]
  rw [key A B hAm hBm, key As Bs (isSymmRearrangement_indicator hA).1
    (isSymmRearrangement_indicator hB).1]
  exact ENNReal.ofReal_le_ofReal (integral_indicator_le hn hA hB hAm hBm (hφa.antitoneOn _))

/-- The inequality for indicators and every kernel, by monotone convergence. -/
private theorem lintegral_sets_le (hn : n ≠ 0) {e : Sph n} {A B As Bs : Set (Sph n)}
    (hA : IsSymmRearrangement e (A.indicator 1) (As.indicator 1))
    (hB : IsSymmRearrangement e (B.indicator 1) (Bs.indicator 1)) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) {ψ : ℝ → ℝ≥0∞} (hψ : Antitone ψ) :
    ∫⁻ z, A.indicator 1 z.1 * B.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure n).prod (normSphereMeasure n) ≤
      ∫⁻ z, As.indicator 1 z.1 * Bs.indicator 1 z.2 * ψ (dist z.1 z.2)
        ∂(normSphereMeasure n).prod (normSphereMeasure n) := by
  set ψj : ℕ → ℝ → ℝ≥0∞ := fun j t ↦ min (ψ t) j
  have hmono : ∀ j, Antitone (ψj j) := fun j a b hab ↦ min_le_min_right _ (hψ hab)
  have hsup : ∀ t, ψ t = ⨆ j, ψj j t := fun t ↦ by
    change ψ t = ⨆ j : ℕ, ψ t ⊓ (j : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have key : ∀ S T : Set (Sph n), MeasurableSet S → MeasurableSet T →
      ∫⁻ z, S.indicator 1 z.1 * T.indicator 1 z.2 * ψ (dist z.1 z.2)
          ∂(normSphereMeasure n).prod (normSphereMeasure n) =
        ⨆ j, ∫⁻ z, S.indicator 1 z.1 * T.indicator 1 z.2 * ψj j (dist z.1 z.2)
          ∂(normSphereMeasure n).prod (normSphereMeasure n) := by
    intro S T hS hT
    rw [← lintegral_iSup]
    · refine lintegral_congr fun z ↦ ?_
      rw [hsup, ENNReal.mul_iSup]
    · exact fun j ↦ (((measurable_one.indicator hS).comp measurable_fst).mul
        ((measurable_one.indicator hT).comp measurable_snd)).mul
          ((hmono j).measurable.comp measurable_dist)
    · exact fun i j hij z ↦ mul_le_mul_right (min_le_min_left _ (Nat.cast_le.2 hij)) _
  rw [key A B hAm hBm, key As Bs (isSymmRearrangement_indicator hA).1
    (isSymmRearrangement_indicator hB).1]
  exact iSup_mono fun j ↦ lintegral_sets_le_of_bounded hn hA hB hAm hBm (hmono j)
    (ENNReal.natCast_ne_top j) fun t ↦ min_le_right _ _

/-! ### Layer cake -/

-- Copied from `MR3742810`, `PeriodicRiesz/Rearrangement/Riesz.lean`.
/-- The layer cake formula for a value in `ℝ≥0∞`. -/
private theorem lintegral_Ioi_indicator_lt (a : ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < a}.indicator 1 s = a := by
  have hm : MeasurableSet {s : ℝ | ENNReal.ofReal s < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [ENNReal.ofReal_lt_top]
  have h : {s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal hs.le ha
  rw [h, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

/-- The functional is an integral, over two levels, of the functionals of the superlevel sets. -/
private theorem lintegral_layerCake {f g : Sph n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {Ψ : Sph n × Sph n → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, f z.1 * g z.2 * Ψ z ∂(normSphereMeasure n).prod (normSphereMeasure n) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z,
        {x | ENNReal.ofReal s < f x}.indicator 1 z.1 *
          {x | ENNReal.ofReal t < g x}.indicator 1 z.2 * Ψ z
          ∂(normSphereMeasure n).prod (normSphereMeasure n) := by
  set F : (Sph n × Sph n) × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    {x | ENNReal.ofReal p.2.1 < f x}.indicator (1 : Sph n → ℝ≥0∞) p.1.1 *
      {x | ENNReal.ofReal p.2.2 < g x}.indicator (1 : Sph n → ℝ≥0∞) p.1.2 * Ψ p.1 with hF
  have hind : ∀ (a : Sph n → ℝ≥0∞), Measurable a →
      Measurable fun q : Sph n × ℝ ↦
        {x | ENNReal.ofReal q.2 < a x}.indicator (1 : Sph n → ℝ≥0∞) q.1 := by
    intro a ha
    have : MeasurableSet {q : Sph n × ℝ | ENNReal.ofReal q.2 < a q.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (ha.comp measurable_fst)
    exact measurable_one.indicator this
  have hFm : Measurable F :=
    (((hind f hf).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul
      ((hind g hg).comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))).mul (hΨ.comp measurable_fst)
  have hcake : ∀ (a : Sph n → ℝ≥0∞) (x : Sph n),
      a x = ∫⁻ s in Ioi (0 : ℝ),
        {y | ENNReal.ofReal s < a y}.indicator (1 : Sph n → ℝ≥0∞) x := by
    intro a x
    conv_lhs => rw [← lintegral_Ioi_indicator_lt (a x)]
    rfl
  have hpt : ∀ z, f z.1 * g z.2 * Ψ z =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (z, s, t) := by
    intro z
    have h2 : Measurable fun t : ℝ ↦
        {x | ENNReal.ofReal t < g x}.indicator (1 : Sph n → ℝ≥0∞) z.2 :=
      (hind g hg).comp (measurable_const.prodMk measurable_id)
    have h1 : Measurable fun s : ℝ ↦
        {x | ENNReal.ofReal s < f x}.indicator (1 : Sph n → ℝ≥0∞) z.1 :=
      (hind f hf).comp (measurable_const.prodMk measurable_id)
    conv_lhs => rw [hcake f z.1, hcake g z.2]
    rw [← lintegral_mul_const _ h1, ← lintegral_mul_const _ (h1.mul_const _)]
    refine lintegral_congr fun s ↦ ?_
    simp only [hF]
    rw [lintegral_mul_const _ (h2.const_mul _), lintegral_const_mul _ h2]
  have hin : Measurable fun q : (Sph n × Sph n) × ℝ ↦ ∫⁻ t in Ioi (0 : ℝ), F (q.1, q.2, t) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun p : ((Sph n × Sph n) × ℝ) × ℝ ↦ F (p.1.1, p.1.2, p.2))
      (hFm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  simp only [hpt]
  rw [lintegral_lintegral_swap (by exact hin.aemeasurable)]
  refine lintegral_congr fun s ↦ ?_
  refine lintegral_lintegral_swap (by exact (hFm.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable)

/-- **Theorem 7.1**, the Riesz rearrangement inequality on the sphere `𝕊^n`, `n ≥ 1`. -/
theorem theorem7_1 (hn : n ≠ 0) {e : Sph n} {f g fs gs : Sph n → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hfs : IsSymmRearrangement e f fs) (hgs : IsSymmRearrangement e g gs)
    {φ : ℝ → ℝ≥0∞} (hφ : AntitoneOn φ (Ici 0)) :
    ∫⁻ x, ∫⁻ y, f x * g y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n ≤
      ∫⁻ x, ∫⁻ y, fs x * gs y * φ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n := by
  set ψ : ℝ → ℝ≥0∞ := fun t ↦ φ (max t 0) with hψ
  have hψa : Antitone ψ := antitone_comp_max_zero hφ
  have h : ∀ x y : Sph n, φ (dist x y) = ψ (dist x y) := fun x y ↦ by
    simp only [hψ, max_eq_left dist_nonneg]
  have hΨ : Measurable fun z : Sph n × Sph n ↦ ψ (dist z.1 z.2) :=
    hψa.measurable.comp measurable_dist
  have hprod : ∀ a b : Sph n → ℝ≥0∞, Measurable a → Measurable b →
      ∫⁻ x, ∫⁻ y, a x * b y * ψ (dist x y) ∂normSphereMeasure n ∂normSphereMeasure n =
        ∫⁻ z, a z.1 * b z.2 * ψ (dist z.1 z.2)
          ∂(normSphereMeasure n).prod (normSphereMeasure n) := fun a b ha hb ↦
    (lintegral_prod _ (((ha.comp measurable_fst).mul (hb.comp measurable_snd)).mul
      hΨ).aemeasurable).symm
  simp only [h]
  rw [hprod f g hf hg, hprod fs gs hfs.measurable hgs.measurable,
    lintegral_layerCake hf hg hΨ, lintegral_layerCake hfs.measurable hgs.measurable hΨ]
  exact lintegral_mono fun s ↦ lintegral_mono fun t ↦
    lintegral_sets_le hn (hfs.superlevel _) (hgs.superlevel _)
      (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg) hψa

end ConcStab
