/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Basic

/-!
# Estimates for `h = Re Q` (Step 2 of the proof of Lemma 2.1)

`Q = ∑_{n ≥ 2} q_n e_n` with `∑ |q_n|² ≤ 1`, `e_n(z) = √(N choose n) zⁿ`, and `h = Re Q`.

Deviation from the paper: the constant in (14) is `√2`; the printed `1` is not correct for `N ≥ 3`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

/-- `h(z) = Re ∑_{n=2}^N q_n √(N choose n) zⁿ`. -/
noncomputable def harmPart (N : ℕ) (q : ℕ → ℂ) (z : ℂ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * z ^ n).re

/-- The first radial derivative of `h` at `r e^{iθ}`. -/
noncomputable def harmPartDeriv (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * n * r ^ (n - 1) *
    Complex.exp (n * θ * Complex.I)).re

/-- The second radial derivative of `h` at `r e^{iθ}`. -/
noncomputable def harmPartDeriv2 (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 N, q n * (√(N.choose n) : ℝ) * (n * (n - 1)) * r ^ (n - 2) *
    Complex.exp (n * θ * Complex.I)).re

variable {N : ℕ} {q : ℕ → ℂ}

/-- The first radial derivative. -/
theorem hasDerivAt_harmPart (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ harmPart N q (r * Complex.exp (θ * Complex.I)))
      (harmPartDeriv N q θ r) r := by
  sorry

/-- The second radial derivative. -/
theorem hasDerivAt_harmPartDeriv (N : ℕ) (q : ℕ → ℂ) (θ r : ℝ) :
    HasDerivAt (harmPartDeriv N q θ) (harmPartDeriv2 N q θ r) r := by
  sorry

/-- (13). -/
theorem abs_harmPart_le (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (z : ℂ) :
    |harmPart N q z| ≤ N / √2 * ‖z‖ ^ 2 * √(1 + ‖z‖ ^ 2) ^ N := by
  sorry

/-- (14), with the constant corrected. -/
theorem abs_harmPartDeriv_le (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (θ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : |harmPartDeriv N q θ r| ≤ √2 * N * r * √(1 + r ^ 2) ^ N := by
  sorry

/-- (15), with an explicit constant; `N ≥ 2`. -/
theorem abs_harmPartDeriv2_le (hN : 2 ≤ N) (hq : ∑ n ∈ Finset.Icc 2 N, ‖q n‖ ^ 2 ≤ 1) (θ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    |harmPartDeriv2 N q θ r| ≤ 2 * N * (1 + N * r ^ 2) * √(1 + r ^ 2) ^ (N - 2) := by
  sorry

/-- The mean value of `h` on the circles of centre `0` is `h(0) = 0`. -/
theorem integral_harmPart_circle (N : ℕ) (q : ℕ → ℂ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), harmPart N q (r * Complex.exp (θ * Complex.I)) = 0 := by
  sorry

end ConcStab
