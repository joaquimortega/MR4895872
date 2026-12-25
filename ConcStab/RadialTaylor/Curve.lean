/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.RadialTaylor.Implicit

/-!
# The curve `r_s` for `g(r, s) = A (1 + r²)^N - B s h(r)`

Steps 3 and 4 of the proof of Lemma 2.1: existence of `r_s`, the estimates of `r_s'` and `r_s''`,
and Taylor's formula for `ζ(s) = r_s² / (1 + r_s²)`.
-/

@[expose] public section

open Set

namespace ConcStab

/-- The derivative of `A (1 + r²)^N`. -/
private theorem hasDerivAt_model (N : ℕ) (A r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ A * (1 + r ^ 2) ^ N) (2 * N * A * r * (1 + r ^ 2) ^ (N - 1)) r :=
  ((((hasDerivAt_pow 2 r).const_add 1).fun_pow N).const_mul A).congr_deriv (by push_cast; ring)

/-- The second derivative of `A (1 + r²)^N`. -/
private theorem hasDerivAt_model_deriv (M : ℕ) (A r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 2 * ((M + 2 : ℕ) : ℝ) * A * r * (1 + r ^ 2) ^ (M + 2 - 1))
      (2 * ((M + 2 : ℕ) : ℝ) * A * (1 + r ^ 2) ^ (M + 1) +
        4 * ((M + 2 : ℕ) : ℝ) * (M + 1) * A * r ^ 2 * (1 + r ^ 2) ^ M) r := by
  have h := ((hasDerivAt_id r).const_mul (2 * ((M + 2 : ℕ) : ℝ) * A)).mul
    (((hasDerivAt_pow 2 r).const_add 1).fun_pow (M + 1))
  refine h.congr_deriv ?_
  simp only [id_eq, Nat.add_sub_cancel]
  push_cast
  ring

/-- `√(1 + r²)^N`, `(1 + r²)^(N-1)` in terms of `z = √(1 + r²)^(N-2)`. -/
private theorem pow_eq_of_sqrt (M : ℕ) (r : ℝ) :
    √(1 + r ^ 2) ^ (M + 2) = √(1 + r ^ 2) ^ M * (1 + r ^ 2) ∧
      (1 + r ^ 2) ^ (M + 1) = (√(1 + r ^ 2) ^ M) ^ 2 * (1 + r ^ 2) ∧
      (1 + r ^ 2) ^ M = (√(1 + r ^ 2) ^ M) ^ 2 := by
  have h : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have h' : (1 + r ^ 2) ^ M = (√(1 + r ^ 2) ^ M) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, h]
  exact ⟨by rw [pow_add, h], by rw [pow_succ, h'], h'⟩

/-- The lower bound of `∂_r g`, where `g(r, s) = A (1 + r²)^N - B s h(r)`. -/
private theorem le_radial_partial {M : ℕ} {A B s σ r d : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hσ : σ ≤ A - B / √2 * |s|)
    (hd : |d| ≤ √2 * ((M + 2 : ℕ) : ℝ) * r * √(1 + r ^ 2) ^ (M + 2)) :
    2 * σ * ((M + 2 : ℕ) : ℝ) * r * (1 + r ^ 2) ^ (M + 2 - 1) ≤
      2 * ((M + 2 : ℕ) : ℝ) * A * r * (1 + r ^ 2) ^ (M + 2 - 1) - B * s * d := by
  obtain ⟨h1, h2, -⟩ := pow_eq_of_sqrt M r
  rw [h1] at hd
  rw [show M + 2 - 1 = M + 1 from rfl, h2]
  have hz : 1 ≤ √(1 + r ^ 2) ^ M :=
    one_le_pow₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg r)))
  set z := √(1 + r ^ 2) ^ M
  set n := ((M + 2 : ℕ) : ℝ)
  have : 0 ≤ n := Nat.cast_nonneg _
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have key : B * s * d ≤ 2 * n * r * (z ^ 2 * (1 + r ^ 2)) * (B / √2 * |s|) := by
    calc B * s * d ≤ B * |s| * |d| := by
          refine (le_abs_self _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hB]
      _ ≤ B * |s| * (√2 * n * r * (z ^ 2 * (1 + r ^ 2))) := by
          have : z ≤ z ^ 2 := le_self_pow₀ hz two_ne_zero
          gcongr
          exact hd.trans (by gcongr)
      _ = _ := by
          field_simp
          rw [hs2]
          ring
  have := mul_le_mul_of_nonneg_left hσ
    (by positivity : 0 ≤ 2 * n * r * (z ^ 2 * (1 + r ^ 2)))
  linarith

/-- The bound of `∂_rr g`. -/
private theorem abs_radial_partial2_le {M : ℕ} {A B s r d : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1)
    (hB : 0 ≤ B) (hB2 : B ≤ √2) (hs : |s| ≤ 1)
    (hd : |d| ≤ 2 * ((M + 2 : ℕ) : ℝ) * (1 + ((M + 2 : ℕ) : ℝ) * r ^ 2) * √(1 + r ^ 2) ^ M) :
    |2 * ((M + 2 : ℕ) : ℝ) * A * (1 + r ^ 2) ^ (M + 1) +
        4 * ((M + 2 : ℕ) : ℝ) * (M + 1) * A * r ^ 2 * (1 + r ^ 2) ^ M - B * s * d| ≤
      8 * ((M + 2 : ℕ) : ℝ) * (1 + ((M + 2 : ℕ) : ℝ) * r ^ 2) * (√(1 + r ^ 2) ^ M) ^ 2 := by
  obtain ⟨-, h2, h3⟩ := pow_eq_of_sqrt M r
  rw [h2, h3]
  have hz : 1 ≤ √(1 + r ^ 2) ^ M :=
    one_le_pow₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg r)))
  set z := √(1 + r ^ 2) ^ M
  have hnM : ((M + 2 : ℕ) : ℝ) = M + 2 := by push_cast; ring
  rw [hnM] at hd ⊢
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hs32 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h4 : |B * s * d| ≤ 3 / 2 * (2 * (M + 2) * (1 + (M + 2) * r ^ 2) * z ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hB]
    have : z ≤ z ^ 2 := le_self_pow₀ hz two_ne_zero
    calc B * |s| * |d| ≤ 3 / 2 * 1 * (2 * (M + 2) * (1 + (M + 2) * r ^ 2) * z) := by
          gcongr
          exact hB2.trans hs32
      _ ≤ _ := by
          rw [mul_one]
          gcongr
  have h5 : 0 ≤ 2 * (M + 2) * A * (z ^ 2 * (1 + r ^ 2)) +
      4 * (M + 2) * (M + 1) * A * r ^ 2 * z ^ 2 := by positivity
  have h6 : 2 * (M + 2) * A * (z ^ 2 * (1 + r ^ 2)) + 4 * (M + 2) * (M + 1) * A * r ^ 2 * z ^ 2 ≤
      2 * (M + 2) * 1 * (z ^ 2 * (1 + r ^ 2)) + 4 * (M + 2) * (M + 1) * 1 * r ^ 2 * z ^ 2 := by
    gcongr
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h5]
  refine (add_le_add h6 h4).trans ?_
  have h7 : 0 ≤ ((M : ℝ) + 2) * z ^ 2 * (3 + (M + 2) * r ^ 2 + 2 * r ^ 2) := by positivity
  linear_combination h7

/-- `g(r, s) > 1` for some `r`, if `∂_r g(r, s) ≥ τ ∂_r (1 + r²)^N`. -/
private theorem exists_one_lt_radial {M : ℕ} {τ : ℝ} {g g' : ℝ → ℝ} (hτ : 0 < τ)
    (hg : ∀ r, HasDerivAt g (g' r) r) (h0 : 0 ≤ g 0)
    (hD : ∀ r, 0 < r → 2 * (τ / 2) * ((M + 2 : ℕ) : ℝ) * r * (1 + r ^ 2) ^ (M + 2 - 1) ≤ g' r) :
    ∃ R, 0 ≤ R ∧ 1 < g R := by
  set R := √(2 / τ) + 1
  have hR : 0 ≤ R := by positivity
  have hmono : MonotoneOn (fun r ↦ g r - τ / 2 * (1 + r ^ 2) ^ (M + 2)) (Ici 0) := by
    have hd (r : ℝ) := (hg r).sub (hasDerivAt_model (M + 2) (τ / 2) r)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd r).hasDerivWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have h1 := hD r hr
    have : 0 ≤ ((M + 2 : ℕ) : ℝ) * (τ / 2) * r * (1 + r ^ 2) ^ (M + 2 - 1) := by
      have : (0 : ℝ) < r := hr
      positivity
    linarith
  have h1 := hmono self_mem_Ici hR hR
  norm_num only [one_pow] at h1
  have h2 : R ^ 2 ≤ (1 + R ^ 2) ^ (M + 2) - 1 := by
    have := le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg R)) (by omega : M + 2 ≠ 0)
    linarith
  have h3 : 1 < τ / 2 * R ^ 2 := by
    have h4 : 2 / τ < R ^ 2 := by
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / τ)
      have := Real.sqrt_nonneg (2 / τ)
      nlinarith
    rw [div_lt_iff₀ hτ] at h4
    linarith
  refine ⟨R, hR, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ τ / 2)]

/-- The solutions `r_s` of `g(r, s) = 1`, for `s` in a neighbourhood of `[0, 1]`. -/
theorem exists_radial_curve {N : ℕ} {τ A B : ℝ} {h h' : ℝ → ℝ} (hN : 2 ≤ N)
    (hτ : 0 < τ) (hB : 0 ≤ B) (hAτ : τ ≤ A - B / √2) (hA1 : A < 1) (hh0 : h 0 = 0)
    (hh : ∀ r, HasDerivAt h (h' r) r)
    (hb : ∀ r, 0 ≤ r → |h' r| ≤ √2 * N * r * √(1 + r ^ 2) ^ N) :
    ∃ ρ : ℝ → ℝ, (∀ s ∈ Ioo (-(τ / 2)) (1 + τ / 2), 0 < ρ s ∧
      A * (1 + ρ s ^ 2) ^ N - B * s * h (ρ s) = 1 ∧
      HasDerivAt ρ (B * h (ρ s) / (2 * N * A * ρ s * (1 + ρ s ^ 2) ^ (N - 1) -
        B * s * h' (ρ s))) s) ∧
      ∀ s ∈ Ioo (-(τ / 2)) (1 + τ / 2),
        StrictMonoOn (fun r ↦ A * (1 + r ^ 2) ^ N - B * s * h r) (Ici 0) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have : B / √2 ≤ 1 := by linarith
  have hB0 : 0 ≤ B / √2 := by positivity
  have hσ : ∀ s ∈ Ioo (-(τ / 2)) (1 + τ / 2), τ / 2 ≤ A - B / √2 * |s| := by
    intro s hs
    have : |s| ≤ 1 + τ / 2 := abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩
    nlinarith [mul_le_mul_of_nonneg_left this hB0]
  have hD (s) (hs : s ∈ Ioo (-(τ / 2)) (1 + τ / 2)) (r : ℝ) (hr : 0 ≤ r) :=
    le_radial_partial hB hr (hσ s hs) (hb r hr)
  have hpos (r : ℝ) (hr : 0 < r) :
      0 < 2 * (τ / 2) * ((M + 2 : ℕ) : ℝ) * r * (1 + r ^ 2) ^ (M + 2 - 1) := by positivity
  have hg (s r : ℝ) : HasDerivAt (fun r ↦ A * (1 + r ^ 2) ^ (M + 2) - B * s * h r)
      (2 * ((M + 2 : ℕ) : ℝ) * A * r * (1 + r ^ 2) ^ (M + 2 - 1) - B * s * h' r) r :=
    (hasDerivAt_model _ _ _).sub ((hh r).const_mul _)
  have hmono : ∀ s ∈ Ioo (-(τ / 2)) (1 + τ / 2),
      StrictMonoOn (fun r ↦ A * (1 + r ^ 2) ^ (M + 2) - B * s * h r) (Ici 0) := by
    intro s hs
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun r _ ↦ (hg s r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hg s r).hasDerivWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    exact (hpos r hr).trans_le (hD s hs r (le_of_lt hr))
  have hg0 (s : ℝ) : A * (1 + (0 : ℝ) ^ 2) ^ (M + 2) - B * s * h 0 = A := by simp [hh0]
  have htop : ∀ s ∈ Ioo (-(τ / 2)) (1 + τ / 2), ∃ R, 0 ≤ R ∧
      1 < A * (1 + R ^ 2) ^ (M + 2) - B * s * h R := fun s hs ↦
    exists_one_lt_radial hτ (hg s) ((hg0 s).symm ▸ by linarith) fun r hr ↦ hD s hs r hr.le
  obtain ⟨ρ, hρ⟩ := exists_implicit_curve (B := B) (h := h) (h' := h')
    (a := -(τ / 2)) (b := 1 + τ / 2)
    (fun r ↦ hasDerivAt_model (M + 2) A r) hh (fun s _ ↦ (hg0 s).trans_lt hA1) htop hmono
    (fun s hs r hr ↦ ((hpos r hr).trans_le (hD s hs r hr.le)).ne')
  exact ⟨ρ, hρ, hmono⟩

/-- `∂_r g(r, s)` for `g(r, s) = A (1 + r²)^(M+2) - B s h(r)`. -/
noncomputable def radialD (M : ℕ) (A B : ℝ) (h' : ℝ → ℝ) (s r : ℝ) : ℝ :=
  2 * ((M + 2 : ℕ) : ℝ) * A * r * (1 + r ^ 2) ^ (M + 2 - 1) - B * s * h' r

/-- `∂_rr g(r, s)`. -/
private noncomputable def radialE (M : ℕ) (A B : ℝ) (h'' : ℝ → ℝ) (s r : ℝ) : ℝ :=
  2 * ((M + 2 : ℕ) : ℝ) * A * (1 + r ^ 2) ^ (M + 1) +
    4 * ((M + 2 : ℕ) : ℝ) * (M + 1) * A * r ^ 2 * (1 + r ^ 2) ^ M - B * s * h'' r

/-- `∂_s² r_s`, with `p = ∂_s r_s`. -/
private noncomputable def radialQ (M : ℕ) (A B : ℝ) (h' h'' : ℝ → ℝ) (s r p : ℝ) : ℝ :=
  (2 * (B * h' r) * p - radialE M A B h'' s r * p ^ 2) / radialD M A B h' s r

/-- The estimates of `r'` and `r''` at a point `r = r_s`, `0 ≤ s ≤ 1`. -/
private theorem radial_bounds {M : ℕ} {τ A B s r : ℝ} {h h' h'' : ℝ → ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hB : 0 ≤ B) (hAτ : τ ≤ A - B / √2) (hA1 : A < 1) (hr : 0 < r)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (b0 : |h r| ≤ ((M + 2 : ℕ) : ℝ) / √2 * r ^ 2 * √(1 + r ^ 2) ^ (M + 2))
    (b1 : |h' r| ≤ √2 * ((M + 2 : ℕ) : ℝ) * r * √(1 + r ^ 2) ^ (M + 2))
    (b2 : |h'' r| ≤
      2 * ((M + 2 : ℕ) : ℝ) * (1 + ((M + 2 : ℕ) : ℝ) * r ^ 2) * √(1 + r ^ 2) ^ M) :
    radialD M A B h' s r ≠ 0 ∧ |B * h r / radialD M A B h' s r| ≤ B / (2 * √2 * τ) * r ∧
      |radialQ M A B h' h'' s r (B * h r / radialD M A B h' s r)| ≤
        3 / 2 * B ^ 2 * r / τ ^ 3 := by
  have hn2 : (2 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 M
  have hA0 : 0 ≤ A := by
    have : 0 ≤ B / √2 := by positivity
    linarith
  have hB2 : B ≤ √2 := by
    have : B / √2 ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have hx : 1 ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hz : 1 ≤ √(1 + r ^ 2) ^ M := one_le_pow₀ (Real.one_le_sqrt.2 hx)
  have hs1 : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  have hσ : τ ≤ A - B / √2 * |s| := by
    have := mul_le_of_le_one_right (by positivity : 0 ≤ B / √2) hs1
    linarith
  obtain ⟨e1, e2, -⟩ := pow_eq_of_sqrt M r
  have hD := le_radial_partial hB hr.le hσ b1
  rw [show M + 2 - 1 = M + 1 from rfl, e2] at hD
  have hDs : radialD M A B h' s r =
      2 * ((M + 2 : ℕ) : ℝ) * A * r * ((√(1 + r ^ 2) ^ M) ^ 2 * (1 + r ^ 2)) - B * s * h' r := by
    rw [radialD, ← e2]
    rfl
  rw [← hDs] at hD
  rw [e1] at b0 b1
  have hp : |B * h r / radialD M A B h' s r| ≤
      B / (2 * √2 * τ) * r / √(1 + r ^ 2) ^ M := by
    have := abs_radial_deriv_le (A := A) (s := s) (h' := h' r) hr hx hz hn2 hτ hB
      (hDs ▸ hD) b0
    rwa [← hDs] at this
  have hbern : 1 + ((M + 2 : ℕ) : ℝ) * r ^ 2 ≤
      2 * ((√(1 + r ^ 2) ^ M) ^ 2 * (1 + r ^ 2)) := by
    have := one_add_mul_le_pow (by nlinarith : -2 ≤ r ^ 2) (M + 1)
    rw [e2] at this
    push_cast at this ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg r)]
  have hL : 0 < 2 * τ * ((M + 2 : ℕ) : ℝ) * r * ((√(1 + r ^ 2) ^ M) ^ 2 * (1 + r ^ 2)) := by
    have : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := zero_lt_two.trans_le hn2
    positivity
  refine ⟨(hL.trans_le hD).ne', hp.trans (div_le_self (by positivity) hz), ?_⟩
  exact abs_radial_deriv2_le hr hx hz hn2 hτ hτ1 hB hD b1
    (abs_radial_partial2_le hA0 hA1.le hB hB2 hs1 b2) hbern hp

/-- The second derivative of the curve `r_s`. -/
private theorem hasDerivAt_radial_deriv {M : ℕ} {A B s : ℝ} {h h' h'' ρ : ℝ → ℝ}
    (hh' : ∀ r, HasDerivAt h' (h'' r) r) (hh : ∀ r, HasDerivAt h (h' r) r)
    (hρ : HasDerivAt ρ (B * h (ρ s) / radialD M A B h' s (ρ s)) s)
    (hD0 : radialD M A B h' s (ρ s) ≠ 0) :
    HasDerivAt (fun t ↦ B * h (ρ t) / radialD M A B h' t (ρ t))
      (radialQ M A B h' h'' s (ρ s) (B * h (ρ s) / radialD M A B h' s (ρ s))) s := by
  set p := B * h (ρ s) / radialD M A B h' s (ρ s)
  have hnum : HasDerivAt (fun t ↦ B * h (ρ t)) (B * (h' (ρ s) * p)) s :=
    ((hh _).comp s hρ).const_mul B
  have hden : HasDerivAt (fun t ↦ radialD M A B h' t (ρ t))
      (radialE M A B h'' s (ρ s) * p - B * h' (ρ s)) s := by
    have a := (hasDerivAt_model_deriv M A (ρ s)).comp s hρ
    have b := ((hasDerivAt_id s).const_mul B).mul ((hh' _).comp s hρ)
    refine (a.sub b).congr_deriv ?_
    simp only [radialE, id_eq, Function.comp_apply]
    ring
  refine (hnum.div hden hD0).congr_deriv ?_
  have hbh : B * h (ρ s) = p * radialD M A B h' s (ρ s) := (div_mul_cancel₀ _ hD0).symm
  rw [hbh, radialQ]
  field_simp
  ring

/-- Step 4: the estimate of `ζ 1` along the curve `r_s`, `M = N - 2`. -/
theorem radial_curve_taylor {M : ℕ} {τ A B : ℝ} {h h' h'' ρ : ℝ → ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hB : 0 ≤ B) (hAτ : τ ≤ A - B / √2) (hA1 : A < 1)
    (hh' : ∀ r, HasDerivAt h' (h'' r) r) (hh : ∀ r, HasDerivAt h (h' r) r)
    (b0 : ∀ r, 0 ≤ r → |h r| ≤ ((M + 2 : ℕ) : ℝ) / √2 * r ^ 2 * √(1 + r ^ 2) ^ (M + 2))
    (b1 : ∀ r, 0 ≤ r → |h' r| ≤ √2 * ((M + 2 : ℕ) : ℝ) * r * √(1 + r ^ 2) ^ (M + 2))
    (b2 : ∀ r, 0 ≤ r → |h'' r| ≤
      2 * ((M + 2 : ℕ) : ℝ) * (1 + ((M + 2 : ℕ) : ℝ) * r ^ 2) * √(1 + r ^ 2) ^ M)
    (hρ : ∀ s ∈ Ioo (-(τ / 2)) (1 + τ / 2), 0 < ρ s ∧
      HasDerivAt ρ (B * h (ρ s) / radialD M A B h' s (ρ s)) s) :
    ρ 1 ^ 2 / (1 + ρ 1 ^ 2) ≤ ρ 0 ^ 2 / (1 + ρ 0 ^ 2) +
      2 * ρ 0 * (B * h (ρ 0) / radialD M A B h' 0 (ρ 0)) / (1 + ρ 0 ^ 2) ^ 2 +
      2 * Real.exp (1 / τ) / τ ^ 3 * B ^ 2 * (ρ 0 ^ 2 / (1 + ρ 0 ^ 2)) := by
  set p : ℝ → ℝ := fun s ↦ B * h (ρ s) / radialD M A B h' s (ρ s)
  set q : ℝ → ℝ := fun s ↦ radialQ M A B h' h'' s (ρ s) (p s)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (-(τ / 2)) (1 + τ / 2) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hbounds (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    have hr := (hρ s (hmem s hs)).1
    radial_bounds (h := h) (h' := h') (h'' := h'') hτ hτ1 hB hAτ hA1 hr hs
      (b0 _ hr.le) (b1 _ hr.le) (b2 _ hr.le)
  have hpd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ρ (p s) s := fun s hs ↦ (hρ s (hmem s hs)).2
  have hqd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt p (q s) s := fun s hs ↦
    hasDerivAt_radial_deriv hh' hh (hpd s hs) (hbounds s hs).1
  have hζ := le_taylor_of_abs_deriv_le (ζ := fun s ↦ ρ s ^ 2 / (1 + ρ s ^ 2))
    (ζ' := fun s ↦ 2 * ρ s * p s / (1 + ρ s ^ 2) ^ 2)
    (ζ'' := fun s ↦ 2 * p s ^ 2 * (1 - 3 * ρ s ^ 2) / (1 + ρ s ^ 2) ^ 3 +
      2 * ρ s * q s / (1 + ρ s ^ 2) ^ 2) (k := B / (√2 * τ)) (L := 4 * B ^ 2 / τ ^ 3)
    (by positivity) (by positivity) ?_ ?_
    (fun s hs ↦ (abs_zeta_deriv_le (hρ s (hmem s hs)).1 hτ hτ1 hB (hbounds s hs).2.1
      (hbounds s hs).2.2).1)
    (fun s hs ↦ (abs_zeta_deriv_le (hρ s (hmem s hs)).1 hτ hτ1 hB (hbounds s hs).2.1
      (hbounds s hs).2.2).2)
    (by positivity)
  · refine hζ.trans (add_le_add le_rfl ?_)
    have hk : B / (√2 * τ) ≤ 1 / τ := by
      have : 0 ≤ B / √2 := by positivity
      rw [← div_div]
      gcongr
      linarith
    calc _ ≤ 4 * B ^ 2 / τ ^ 3 * Real.exp (1 / τ) * (ρ 0 ^ 2 / (1 + ρ 0 ^ 2)) / 2 := by
          gcongr
      _ = _ := by ring
  · intro s hs
    have hx : 0 < 1 + ρ s ^ 2 := by positivity
    refine (((hpd s hs).pow 2).div (((hpd s hs).pow 2).const_add 1) hx.ne').congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  · intro s hs
    have hx : 0 < 1 + ρ s ^ 2 := by positivity
    refine ((((hpd s hs).const_mul 2).mul (hqd s hs)).div
      ((((hpd s hs).pow 2).const_add 1).pow 2) (pow_ne_zero 2 hx.ne')).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    push_cast
    field_simp
    ring

end ConcStab
