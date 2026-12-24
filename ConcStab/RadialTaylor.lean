/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import ConcStab.RadialTaylor.Curve

/-!
# The radial function `r_s(θ)` (Steps 3 and 4 of the proof of Lemma 2.1)

For a fixed angle, `g(r, s) = A (1 + r²)^N - B s h(r)`. The equation `g(r, s) = 1` has a unique
positive solution `r_s`, of class `C²` in `s`, and Taylor's formula for `ζ(s) = r_s² / (1 + r_s²)`
gives the estimate below. The integration in the angle is done later, in `ConcStab.LevelSetBound`.
-/

@[expose] public section

open MeasureTheory Set Polynomial Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- Taylor's formula for `ζ(s) = r_s² / (1 + r_s²)`, `0 ≤ s ≤ 1`. The constant depends only on the
lower bound `τ`. The point `r₀` is the solution for `s = 0`. If `g(r, 1) < 1` then `r < r_1`, and
`ζ(1) ≤ ζ(0) + ζ'(0) + K B² ζ(0)`. -/
theorem exists_radial_taylor {τ : ℝ} (hτ : 0 < τ) :
    ∃ K > 0, ∀ (N : ℕ) (A B r₀ : ℝ) (h h' h'' : ℝ → ℝ), 2 ≤ N → 0 ≤ B →
      τ ≤ A - B / √2 → 0 < r₀ → A * (1 + r₀ ^ 2) ^ N = 1 →
      (∀ r, HasDerivAt h (h' r) r) → (∀ r, HasDerivAt h' (h'' r) r) →
      (∀ r, 0 ≤ r → |h r| ≤ N / √2 * r ^ 2 * √(1 + r ^ 2) ^ N) →
      (∀ r, 0 ≤ r → |h' r| ≤ √2 * N * r * √(1 + r ^ 2) ^ N) →
      (∀ r, 0 ≤ r → |h'' r| ≤ 2 * N * (1 + N * r ^ 2) * √(1 + r ^ 2) ^ (N - 2)) →
      ∀ r, 0 < r → A * (1 + r ^ 2) ^ N - B * h r < 1 →
        r ^ 2 / (1 + r ^ 2) ≤ r₀ ^ 2 / (1 + r₀ ^ 2) +
          B * h r₀ / (N * A * (1 + r₀ ^ 2) ^ (N + 1)) +
          K * B ^ 2 * (r₀ ^ 2 / (1 + r₀ ^ 2)) := by
  refine ⟨2 * Real.exp (1 / τ) / τ ^ 3, by positivity, ?_⟩
  intro N A B r₀ h h' h'' hN hB hAτ hr₀ hA hh hh' b0 b1 b2 r hr hlt
  have hA1 : A < 1 := by
    have h1 : 1 < (1 + r₀ ^ 2) ^ N :=
      one_lt_pow₀ (lt_add_of_pos_right 1 (pow_pos hr₀ 2)) (by omega)
    by_contra h2
    nlinarith [not_lt.1 h2]
  have hτ1 : τ ≤ 1 := by
    have : 0 ≤ B / √2 := by positivity
    linarith
  have hh0 : h 0 = 0 := by
    have := b0 0 le_rfl
    simpa using this
  obtain ⟨ρ, hρ, hmono⟩ := exists_radial_curve hN hτ hB hAτ hA1 hh0 hh b1
  have h0mem : (0 : ℝ) ∈ Ioo (-(τ / 2)) (1 + τ / 2) := ⟨by linarith, by linarith⟩
  have h1mem : (1 : ℝ) ∈ Ioo (-(τ / 2)) (1 + τ / 2) := ⟨by linarith, by linarith⟩
  have hρ0 : ρ 0 = r₀ := by
    refine (hmono 0 h0mem).injOn (hρ 0 h0mem).1.le hr₀.le ?_
    simp only [(hρ 0 h0mem).2.1]
    simpa using hA.symm
  have hrρ : r < ρ 1 := by
    refine ((hmono 1 h1mem).lt_iff_lt hr.le (hρ 1 h1mem).1.le).1 ?_
    have h1 := (hρ 1 h1mem).2.1
    simp only [mul_one] at h1 ⊢
    rwa [h1]
  have hζ : r ^ 2 / (1 + r ^ 2) ≤ ρ 1 ^ 2 / (1 + ρ 1 ^ 2) := by
    have h2 : r ^ 2 ≤ ρ 1 ^ 2 := pow_le_pow_left₀ hr.le hrρ.le 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine hζ.trans ?_
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have := radial_curve_taylor hτ hτ1 hB hAτ hA1 hh' hh b0 b1 b2
    fun s hs ↦ ⟨(hρ s hs).1, (hρ s hs).2.2⟩
  rw [hρ0] at this
  refine this.trans_eq (congrArg₂ _ (congrArg₂ _ rfl ?_) rfl)
  have hn0 : ((M + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hA
  have : (0 : ℝ) < 1 + r₀ ^ 2 := by positivity
  rw [radialD, mul_zero, zero_mul, sub_zero, show M + 2 - 1 = M + 1 from rfl,
    show M + 2 + 1 = M + 1 + 2 from rfl, pow_add (1 + r₀ ^ 2) (M + 1) 2]
  field_simp

end ConcStab
