/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Defs
import AnalysisToolkit.Sphere.Euclidean.Annulus
import AnalysisToolkit.Sphere.Euclidean.Surface
import AnalysisToolkit.Sphere.Euclidean.Geodesic

/-!
# The area of the chordal caps of the sphere

The spheres of the sphere are null sets, so the area of the cap of radius `r` is a continuous
function of `r`, and every number in `(0, 1]` is the area of the first cap that reaches it.
-/

@[expose] public section

open MeasureTheory Set AnalysisToolkit Filter
open scoped ENNReal NNReal Topology

namespace ConcStab

variable {n : ℕ}

/-- The geodesic spheres of positive radius are null sets. -/
private theorem sphereMeasure_geoDist_eq (hn : 1 ≤ n) (e : Sph n) {r : ℝ} (hr : 0 < r) :
    sphereMeasure n {x | geoDist e x = r} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  set M : ℝ≥0 := (sphereMeasure n univ).toNNReal + 1
  have hM : sphereMeasure n univ ≤ M := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (measure_ne_top _ _)]
    exact le_self_add
  have hM0 : 0 < M := by positivity
  obtain ⟨t, h0, h1, h⟩ := exists_sphereMeasure_cap_diff_le hn (η := ε / M) (by positivity)
  have hd : r < r / (1 - t) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δ, h2, h3⟩ := exists_between hd
  rw [lt_div_iff₀ (by linarith)] at h3
  calc _ ≤ sphereMeasure n (sphericalCap e δ \ sphericalCap e ((1 - t) * δ)) := by
        refine measure_mono fun x (hx : geoDist e x = r) ↦ ⟨?_, ?_⟩
        · change geoDist e x < δ
          linarith
        · change ¬ geoDist e x < (1 - t) * δ
          linarith
    _ ≤ _ := h e δ (hr.trans h2)
    _ ≤ ((ε / M : ℝ≥0) : ℝ≥0∞) * M := by
        gcongr
        exact (measure_mono (subset_univ _)).trans hM
    _ ≤ 0 + ε := by rw [zero_add, ← ENNReal.coe_mul, div_mul_cancel₀ _ hM0.ne']

/-- The points are null sets. -/
private theorem sphereMeasure_singleton_eq (hn : 1 ≤ n) (e : Sph n) : sphereMeasure n {e} = 0 := by
  obtain ⟨K, hK⟩ := exists_sphereMeasure_ball_le hn
  have h : ∀ δ ∈ Ioo (0 : ℝ) 1, sphereMeasure n {e} ≤ K * ENNReal.ofReal δ := fun δ hδ ↦ by
    refine (measure_mono (singleton_subset_iff.2 (Metric.mem_ball_self hδ.1))).trans
      ((hK e δ hδ.1).trans ?_)
    gcongr
    exact pow_le_of_le_one hδ.1.le hδ.2.le (by omega)
  have hlim : Tendsto (fun δ ↦ (K : ℝ≥0∞) * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.coe_ne_top)
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ using h δ hδ

/-- The chordal spheres are null sets. -/
theorem normSphereMeasure_dist_eq (hn : n ≠ 0) (e : Sph n) (r : ℝ) :
    normSphereMeasure n {x | dist x e = r} = 0 := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  suffices h : sphereMeasure n {x | dist x e = r} = 0 by simp [normSphereMeasure, h]
  rcases eq_or_ne r 0 with rfl | hr
  · simpa only [dist_eq_zero, ofPred_eq_eq_singleton] using sphereMeasure_singleton_eq hn1 e
  rcases {x | dist x e = r}.eq_empty_or_nonempty with h0 | ⟨x0, hx0 : dist x0 e = r⟩
  · rw [h0, measure_empty]
  have hρ : 0 < geoDist e x0 := by
    refine (geoDist_nonneg _ _).lt_of_ne fun h ↦ hr ?_
    rw [← hx0, geoDist_eq_zero_iff.1 h.symm, dist_self]
  refine measure_mono_null (fun x (hx : dist x e = r) ↦ ?_) (sphereMeasure_geoDist_eq hn1 e hρ)
  have h := hx.trans hx0.symm
  rw [dist_comm, dist_comm x0, sphere_dist_eq_two_mul_sin, sphere_dist_eq_two_mul_sin] at h
  have hmem : ∀ y : Sph n, geoDist e y / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun y ↦
    ⟨by linarith [geoDist_nonneg e y, Real.pi_pos], by linarith [geoDist_le_pi e y]⟩
  have := Real.injOn_sin (hmem x) (hmem x0) (by linarith)
  change geoDist e x = geoDist e x0
  linarith

/-- Every number in `(0, 1]` is the area of the first open cap that reaches it. -/
theorem exists_radius (hn : n ≠ 0) (e : Sph n) {m : ℝ≥0∞} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ∃ R, normSphereMeasure n {x | dist x e < R} = m ∧
      ∀ r, normSphereMeasure n {x | dist x e < r} < m ↔ r < R := by
  set F : ℝ → ℝ≥0∞ := fun r ↦ normSphereMeasure n {x | dist x e < r} with hF
  have hmono : Monotone F := fun a b hab ↦
    measure_mono fun x (hx : dist x e < a) ↦ hx.trans_le hab
  have h3 : F 3 = 1 := by
    have : {x : Sph n | dist x e < 3} = univ :=
      eq_univ_of_forall fun x ↦ (sphere_dist_le_two x e).trans_lt (by norm_num)
    simp only [hF, this, measure_univ]
  set S : Set ℝ := {r | F r < m}
  have h0 : (0 : ℝ) ∈ S := by
    have : {x : Sph n | dist x e < 0} = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : dist x e < 0) ↦ (dist_nonneg.trans_lt hx).false
    simpa only [S, mem_ofPred_eq, hF, this, measure_empty] using hm0
  have hbdd : BddAbove S := ⟨3, fun r (hr : F r < m) ↦ le_of_not_ge fun h ↦
    (hm1.trans (h3 ▸ hmono h)).not_gt hr⟩
  set R := sSup S
  have hlow : ∀ r < R, F r < m := fun r hr ↦ by
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hr
    exact (hmono hrs.le).trans_lt hs
  -- continuity from below
  have hle : F R ≤ m := by
    obtain ⟨u, hu, huR, hlim⟩ := exists_seq_strictMono_tendsto R
    have hU : {x : Sph n | dist x e < R} = ⋃ k, {x | dist x e < u k} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hx ↦ (hlim.eventually_const_lt hx).exists,
        fun ⟨k, hk⟩ ↦ hk.trans (huR k)⟩
    have hmo : Monotone fun k ↦ {x : Sph n | dist x e < u k} := fun a b hab x
        (hx : dist x e < u a) ↦ hx.trans_le (hu.monotone hab)
    simp only [hF, hU, hmo.measure_iUnion]
    exact iSup_le fun k ↦ (hlow _ (huR k)).le
  -- continuity from above, since the sphere of radius `R` is null
  have hge : m ≤ F R := by
    by_contra h
    obtain ⟨u, hu, huR, hlim⟩ := exists_seq_strictAnti_tendsto R
    have hI : ⋂ k, {x : Sph n | dist x e < u k} = {x | dist x e < R} ∪ {x | dist x e = R} := by
      ext x
      simp only [mem_iInter, mem_union, mem_ofPred_eq, ← le_iff_lt_or_eq]
      exact ⟨fun hx ↦ ge_of_tendsto' hlim fun k ↦ (hx k).le, fun hx k ↦ hx.trans_lt (huR k)⟩
    have hanti : Antitone fun k ↦ {x : Sph n | dist x e < u k} := fun a b hab x
        (hx : dist x e < u b) ↦ hx.trans_le (hu.antitone hab)
    have htend := tendsto_measure_iInter_atTop (μ := normSphereMeasure n)
      (s := fun k ↦ {x : Sph n | dist x e < u k})
      (fun k ↦ (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hnull := normSphereMeasure_dist_eq hn e R
    rw [hI, measure_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hnull))] at htend
    obtain ⟨k, hk⟩ := (htend.eventually_lt_const (not_le.1 h)).exists
    exact (le_csSup hbdd hk).not_gt (huR k)
  refine ⟨R, le_antisymm hle hge, fun r ↦ ⟨fun hr ↦ lt_of_not_ge fun h ↦ ?_, hlow r⟩⟩
  exact (hge.trans (hmono h)).not_gt hr

end ConcStab
