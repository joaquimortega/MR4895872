/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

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
    ∃ K > 0, ∀ (N : ℕ) (A B r₀ : ℝ) (h h' h'' : ℝ → ℝ), 2 ≤ N → A < 1 → 0 ≤ B →
      τ ≤ A - B / √2 → 0 < r₀ → A * (1 + r₀ ^ 2) ^ N = 1 →
      (∀ r, HasDerivAt h (h' r) r) → (∀ r, HasDerivAt h' (h'' r) r) →
      Continuous h'' →
      (∀ r, 0 ≤ r → |h r| ≤ N / √2 * r ^ 2 * √(1 + r ^ 2) ^ N) →
      (∀ r, 0 ≤ r → |h' r| ≤ √2 * N * r * √(1 + r ^ 2) ^ N) →
      (∀ r, 0 ≤ r → |h'' r| ≤ 2 * N * (1 + N * r ^ 2) * √(1 + r ^ 2) ^ (N - 2)) →
      ∀ r, 0 < r → A * (1 + r ^ 2) ^ N - B * h r < 1 →
        r ^ 2 / (1 + r ^ 2) ≤ r₀ ^ 2 / (1 + r₀ ^ 2) +
          B * h r₀ / (N * A * (1 + r₀ ^ 2) ^ (N + 1)) +
          K * B ^ 2 * (r₀ ^ 2 / (1 + r₀ ^ 2)) := by
  sorry

end ConcStab
