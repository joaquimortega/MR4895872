/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The implicit curve `r_s` and the bounds of its derivatives

`r_s` is the positive solution of `f r - B s h r = 1`. It is differentiable in `s`, with
`r' = B h(r) / ∂_r g(r, s)`; no implicit function theorem is needed, the monotonicity in `r` and
`dslope` are enough. The second part contains the estimates of `r'` and `r''` of Step 4 of the proof
of Lemma 2.1, as inequalities between real numbers.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace ConcStab

variable {f f' h h' : ℝ → ℝ} {B a b : ℝ}

/-- The solution `ρ s` of `f r - B s h r = 1` depends continuously on `s`, if the left side is
strictly increasing in `r ≥ 0`. -/
theorem continuousAt_implicit {ρ : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo a b)
    (hmono : ∀ s ∈ Ioo a b, StrictMonoOn (fun r ↦ f r - B * s * h r) (Ici 0))
    (hρ : ∀ s ∈ Ioo a b, 0 < ρ s ∧ f (ρ s) - B * s * h (ρ s) = 1) : ContinuousAt ρ s := by
  have hcont (r : ℝ) : ContinuousAt (fun s ↦ f r - B * s * h r) s := by fun_prop
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hc0 : max c 0 < ρ s := max_lt hc (hρ s hs).1
    have h1 : f (max c 0) - B * s * h (max c 0) < 1 := by
      have := hmono s hs (le_max_right c 0) (hρ s hs).1.le hc0
      simpa only [(hρ s hs).2] using this
    filter_upwards [(hcont _).eventually_lt_const h1, Ioo_mem_nhds hs.1 hs.2] with t ht htI
    refine (le_max_left c 0).trans_lt (lt_of_not_ge fun hle ↦ ?_)
    have := (hmono t htI).monotoneOn (hρ t htI).1.le (le_max_right c 0) hle
    simp only [(hρ t htI).2] at this
    exact (this.trans_lt ht).false
  · have hc0 : (0 : ℝ) ≤ c := (hρ s hs).1.le.trans hc.le
    have h1 : 1 < f c - B * s * h c := by
      have := hmono s hs (hρ s hs).1.le hc0 hc
      simpa only [(hρ s hs).2] using this
    filter_upwards [(hcont _).eventually_const_lt h1, Ioo_mem_nhds hs.1 hs.2] with t ht htI
    refine lt_of_not_ge fun hle ↦ ?_
    have := (hmono t htI).monotoneOn hc0 (hρ t htI).1.le hle
    simp only [(hρ t htI).2] at this
    exact (ht.trans_le this).false

/-- The derivative of the solution of `f r - B s h r = 1`. -/
theorem hasDerivAt_implicit {ρ : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo a b)
    (hρ : ∀ s ∈ Ioo a b, f (ρ s) - B * s * h (ρ s) = 1) (hc : ContinuousAt ρ s)
    (hf : HasDerivAt f (f' (ρ s)) (ρ s)) (hh : HasDerivAt h (h' (ρ s)) (ρ s))
    (hD : f' (ρ s) - B * s * h' (ρ s) ≠ 0) :
    HasDerivAt ρ (B * h (ρ s) / (f' (ρ s) - B * s * h' (ρ s))) s := by
  set G : ℝ → ℝ := fun r ↦ f r - B * s * h r with hG
  have hGd : HasDerivAt G (f' (ρ s) - B * s * h' (ρ s)) (ρ s) := hf.sub (hh.const_mul _)
  have hds : Tendsto (fun t ↦ dslope G (ρ s) (ρ t)) (𝓝 s)
      (𝓝 (f' (ρ s) - B * s * h' (ρ s))) := by
    have h1 : ContinuousAt (dslope G (ρ s)) (ρ s) :=
      continuousAt_dslope_same.2 hGd.differentiableAt
    have h2 := h1.tendsto.comp hc.tendsto
    rwa [dslope_same, hGd.deriv] at h2
  have hh' : Tendsto (fun t ↦ B * h (ρ t)) (𝓝 s) (𝓝 (B * h (ρ s))) :=
    ((hh.continuousAt.tendsto.comp hc.tendsto).const_mul B)
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hh'.div hds hD).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [(hds.eventually_ne hD).filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2), self_mem_nhdsWithin] with t ht htI hts
  have key : (ρ t - ρ s) * dslope G (ρ s) (ρ t) = B * h (ρ t) * (t - s) := by
    have := sub_smul_dslope G (ρ s) (ρ t)
    rw [smul_eq_mul] at this
    rw [this, hG]
    linear_combination hρ t htI - hρ s hs
  rw [slope_def_field, Pi.div_apply, div_eq_div_iff ht (sub_ne_zero.2 hts)]
  exact key.symm

/-- The solutions of `f r - B s h r = 1`, `s ∈ (a, b)`, form a differentiable curve. -/
theorem exists_implicit_curve
    (hf : ∀ r, HasDerivAt f (f' r) r) (hh : ∀ r, HasDerivAt h (h' r) r)
    (h0 : ∀ s ∈ Ioo a b, f 0 - B * s * h 0 < 1)
    (htop : ∀ s ∈ Ioo a b, ∃ R, 0 ≤ R ∧ 1 < f R - B * s * h R)
    (hmono : ∀ s ∈ Ioo a b, StrictMonoOn (fun r ↦ f r - B * s * h r) (Ici 0))
    (hD : ∀ s ∈ Ioo a b, ∀ r, 0 < r → f' r - B * s * h' r ≠ 0) :
    ∃ ρ : ℝ → ℝ, ∀ s ∈ Ioo a b, 0 < ρ s ∧ f (ρ s) - B * s * h (ρ s) = 1 ∧
      HasDerivAt ρ (B * h (ρ s) / (f' (ρ s) - B * s * h' (ρ s))) s := by
  have hex : ∀ s, ∃ r, s ∈ Ioo a b → 0 < r ∧ f r - B * s * h r = 1 := by
    intro s
    by_cases hs : s ∈ Ioo a b
    swap
    · exact ⟨0, fun h ↦ (hs h).elim⟩
    obtain ⟨R, hR, h1⟩ := htop s hs
    have hcont : Continuous fun r ↦ f r - B * s * h r := by
      have hfc : Continuous f := continuous_iff_continuousAt.2 fun r ↦ (hf r).continuousAt
      have hhc : Continuous h := continuous_iff_continuousAt.2 fun r ↦ (hh r).continuousAt
      fun_prop
    obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc hR hcont.continuousOn
      ⟨(h0 s hs).le, h1.le⟩
    refine ⟨r, fun _ ↦ ⟨hr.1.lt_of_ne ?_, hr1⟩⟩
    rintro rfl
    exact (h0 s hs).ne hr1
  choose ρ hρ using hex
  refine ⟨ρ, fun s hs ↦ ⟨(hρ s hs).1, (hρ s hs).2, ?_⟩⟩
  refine hasDerivAt_implicit hs (fun t ht ↦ (hρ t ht).2) ?_ (hf _) (hh _)
    (hD s hs _ (hρ s hs).1)
  exact continuousAt_implicit hs hmono hρ

/-- The estimate of `r'`. Here `x = 1 + r²` and `z = √x ^ (N - 2)`. -/
theorem abs_radial_deriv_le {r x z n τ A B s h h' : ℝ} (hr : 0 < r) (hx : 1 ≤ x) (hz : 1 ≤ z)
    (hn : 2 ≤ n) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hD : 2 * τ * n * r * (z ^ 2 * x) ≤ 2 * n * A * r * (z ^ 2 * x) - B * s * h')
    (hh : |h| ≤ n / √2 * r ^ 2 * (z * x)) :
    |B * h / (2 * n * A * r * (z ^ 2 * x) - B * s * h')| ≤ B / (2 * √2 * τ) * r / z := by
  have : 0 < z := zero_lt_one.trans_le hz
  have : 0 < x := zero_lt_one.trans_le hx
  have : 0 < n := zero_lt_two.trans_le hn
  have hL : 0 < 2 * τ * n * r * (z ^ 2 * x) := by positivity
  rw [abs_div, abs_of_pos (hL.trans_le hD), abs_mul, abs_of_nonneg hB]
  calc B * |h| / (2 * n * A * r * (z ^ 2 * x) - B * s * h')
      ≤ B * (n / √2 * r ^ 2 * (z * x)) / (2 * τ * n * r * (z ^ 2 * x)) := by gcongr
    _ = B / (2 * √2 * τ) * r / z := by field_simp

/-- The estimate of `r''`. Here `x = 1 + r²`, `z = √x ^ (N - 2)`, `D = ∂_r g`, `E = ∂_rr g` and
`p = r'`. -/
theorem abs_radial_deriv2_le {r x z n τ B D E h' p : ℝ} (hr : 0 < r) (hx : 1 ≤ x)
    (hz : 1 ≤ z) (hn : 2 ≤ n) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hB : 0 ≤ B)
    (hD : 2 * τ * n * r * (z ^ 2 * x) ≤ D) (hh' : |h'| ≤ √2 * n * r * (z * x))
    (hE : |E| ≤ 8 * n * (1 + n * r ^ 2) * z ^ 2) (hb : 1 + n * r ^ 2 ≤ 2 * (z ^ 2 * x))
    (hp : |p| ≤ B / (2 * √2 * τ) * r / z) :
    |(2 * (B * h') * p - E * p ^ 2) / D| ≤ 3 / 2 * B ^ 2 * r / τ ^ 3 := by
  have : 0 < z := zero_lt_one.trans_le hz
  have : 0 < x := zero_lt_one.trans_le hx
  have : 0 < n := zero_lt_two.trans_le hn
  have hL : 0 < 2 * τ * n * r * (z ^ 2 * x) := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : |2 * (B * h') * p| / D ≤ B ^ 2 * r / (2 * τ ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hB, abs_two]
    calc 2 * (B * |h'|) * |p| / D
        ≤ 2 * (B * (√2 * n * r * (z * x))) * (B / (2 * √2 * τ) * r / z) /
            (2 * τ * n * r * (z ^ 2 * x)) := by gcongr
      _ = B ^ 2 * r / (2 * τ ^ 2) / z ^ 2 := by field_simp
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hz)
  have h2 : |E * p ^ 2| / D ≤ B ^ 2 * r / τ ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |E| * |p| ^ 2 / D
        ≤ 8 * n * (1 + n * r ^ 2) * z ^ 2 * (B / (2 * √2 * τ) * r / z) ^ 2 /
            (2 * τ * n * r * (z ^ 2 * x)) := by gcongr
      _ = B ^ 2 * r / τ ^ 3 * ((1 + n * r ^ 2) / (2 * (z ^ 2 * x))) := by
        rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, hs2]
        field_simp
        ring
      _ ≤ B ^ 2 * r / τ ^ 3 * 1 := by
        gcongr
        exact (div_le_one (by positivity)).2 hb
      _ = _ := mul_one _
  have h3 : B ^ 2 * r / (2 * τ ^ 2) ≤ B ^ 2 * r / τ ^ 3 / 2 := by
    rw [div_div, mul_comm (τ ^ 3)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by have := pow_le_pow_of_le_one hτ.le hτ1 (by omega : 2 ≤ 3); linarith)
  rw [abs_div, abs_of_pos (hL.trans_le hD)]
  calc |2 * (B * h') * p - E * p ^ 2| / D
      ≤ (|2 * (B * h') * p| + |E * p ^ 2|) / D :=
        div_le_div_of_nonneg_right (abs_sub _ _) (hL.trans_le hD).le
    _ = |2 * (B * h') * p| / D + |E * p ^ 2| / D := add_div _ _ _
    _ ≤ B ^ 2 * r / τ ^ 3 / 2 + B ^ 2 * r / τ ^ 3 := add_le_add (h1.trans h3) h2
    _ = _ := by ring

/-- The estimates of `ζ'` and `ζ''` for `ζ = r² / (1 + r²)`, from those of `r'` and `r''`. -/
theorem abs_zeta_deriv_le {r p q τ B : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hB : 0 ≤ B)
    (hp : |p| ≤ B / (2 * √2 * τ) * r) (hq : |q| ≤ 3 / 2 * B ^ 2 * r / τ ^ 3) :
    |2 * r * p / (1 + r ^ 2) ^ 2| ≤ B / (√2 * τ) * (r ^ 2 / (1 + r ^ 2)) ∧
      |2 * p ^ 2 * (1 - 3 * r ^ 2) / (1 + r ^ 2) ^ 3 + 2 * r * q / (1 + r ^ 2) ^ 2| ≤
        4 * B ^ 2 / τ ^ 3 * (r ^ 2 / (1 + r ^ 2)) := by
  have hx : 1 ≤ 1 + r ^ 2 := by nlinarith
  have hx0 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hz : r ^ 2 / (1 + r ^ 2) ^ 2 ≤ r ^ 2 / (1 + r ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hx0 (le_self_pow₀ hx two_ne_zero)
  constructor
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * r),
      abs_of_pos (by positivity : 0 < (1 + r ^ 2) ^ 2)]
    calc 2 * r * |p| / (1 + r ^ 2) ^ 2
        ≤ 2 * r * (B / (2 * √2 * τ) * r) / (1 + r ^ 2) ^ 2 := by gcongr
      _ = B / (√2 * τ) * (r ^ 2 / (1 + r ^ 2) ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have h1 : |2 * p ^ 2 * (1 - 3 * r ^ 2) / (1 + r ^ 2) ^ 3| ≤
      B ^ 2 / τ ^ 3 * (r ^ 2 / (1 + r ^ 2)) := by
    have h3 : |1 - 3 * r ^ 2| ≤ 3 * (1 + r ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos (pow_pos hx0 3)]
    calc 2 * |p| ^ 2 * |1 - 3 * r ^ 2| / (1 + r ^ 2) ^ 3
        ≤ 2 * (B / (2 * √2 * τ) * r) ^ 2 * (3 * (1 + r ^ 2)) / (1 + r ^ 2) ^ 3 := by gcongr
      _ = 3 / 4 * (B ^ 2 / τ ^ 2) * (r ^ 2 / (1 + r ^ 2) ^ 2) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, hs2]
        field_simp
        ring
      _ ≤ 1 * (B ^ 2 / τ ^ 3) * (r ^ 2 / (1 + r ^ 2)) := by
        gcongr ?_ * (B ^ 2 / ?_) * ?_
        · norm_num
        · exact pow_le_pow_of_le_one hτ.le hτ1 (by omega)
      _ = _ := by rw [one_mul]
  have h2 : |2 * r * q / (1 + r ^ 2) ^ 2| ≤ 3 * (B ^ 2 / τ ^ 3) * (r ^ 2 / (1 + r ^ 2)) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * r),
      abs_of_pos (by positivity : 0 < (1 + r ^ 2) ^ 2)]
    calc 2 * r * |q| / (1 + r ^ 2) ^ 2
        ≤ 2 * r * (3 / 2 * B ^ 2 * r / τ ^ 3) / (1 + r ^ 2) ^ 2 := by gcongr
      _ = 3 * (B ^ 2 / τ ^ 3) * (r ^ 2 / (1 + r ^ 2) ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Gronwall and Taylor: if `|ζ'| ≤ k ζ` and `|ζ''| ≤ L ζ` on `[0, 1]`, then
`ζ 1 ≤ ζ 0 + ζ' 0 + L e^k ζ 0 / 2`. -/
theorem le_taylor_of_abs_deriv_le {ζ ζ' ζ'' : ℝ → ℝ} {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ζ (ζ' s) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ζ' (ζ'' s) s)
    (hb1 : ∀ s ∈ Icc (0 : ℝ) 1, |ζ' s| ≤ k * ζ s)
    (hb2 : ∀ s ∈ Icc (0 : ℝ) 1, |ζ'' s| ≤ L * ζ s) (h0 : 0 ≤ ζ 0) :
    ζ 1 ≤ ζ 0 + ζ' 0 + L * Real.exp k * ζ 0 / 2 := by
  have hgr : ∀ s ∈ Icc (0 : ℝ) 1, ζ s ≤ Real.exp k * ζ 0 := by
    intro s hs
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ ζ t * Real.exp (-(k * t)))
        ((ζ' t - k * ζ t) * Real.exp (-(k * t))) t := fun t ht ↦
      ((h1 t ht).mul ((hasDerivAt_id t).const_mul k).neg.exp).congr_deriv (by
        simp only [id_eq, Pi.neg_apply]; ring)
    have hanti : AntitoneOn (fun t ↦ ζ t * Real.exp (-(k * t))) (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
      have := (le_abs_self _).trans (hb1 t (interior_subset ht))
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have := hanti (left_mem_Icc.2 zero_le_one) hs hs.1
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_of_le_one_right hk hs.2)) h0
  -- Taylor's formula with the Lagrange remainder, by the mean value theorem applied twice
  set M := L * Real.exp k * ζ 0 with hM
  have hM2 : ∀ s ∈ Icc (0 : ℝ) 1, ζ'' s ≤ M := fun s hs ↦
    (le_abs_self _).trans ((hb2 s hs).trans (by
      rw [hM, mul_assoc]; exact mul_le_mul_of_nonneg_left (hgr s hs) hL))
  have hmono : ∀ (φ φ' : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, φ' s ≤ 0) → AntitoneOn φ (Icc 0 1) := fun φ φ' hd hle ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ hle t (interior_subset ht)
  have hA : ∀ s ∈ Icc (0 : ℝ) 1, ζ' s ≤ ζ' 0 + M * s := by
    intro s hs
    have := hmono (fun t ↦ ζ' t - M * t) (fun t ↦ ζ'' t - M)
      (fun t ht ↦ ((h2 t ht).sub ((hasDerivAt_id t).const_mul M)).congr_deriv (by ring))
      (fun t ht ↦ sub_nonpos.2 (hM2 t ht)) (left_mem_Icc.2 zero_le_one) hs hs.1
    simp only [mul_zero, sub_zero] at this
    linarith
  have := hmono (fun t ↦ ζ t - ζ' 0 * t - M * t ^ 2 / 2) (fun t ↦ ζ' t - ζ' 0 - M * t)
    (fun t ht ↦ (((h1 t ht).sub ((hasDerivAt_id t).const_mul (ζ' 0))).sub
      (((hasDerivAt_pow 2 t).const_mul M).div_const 2)).congr_deriv (by push_cast; ring))
    (fun t ht ↦ by linarith [hA t ht]) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only at this
  linarith

end ConcStab
