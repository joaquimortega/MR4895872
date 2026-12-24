/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Isoperimetry
public import ConcStab.Asymmetry

/-!
# Uniqueness of the crossing point (Lemma 2.3)

If `μ = μ₀` on an interval, then `P` is a normalized reproducing kernel, up to a constant.

Deviation from the paper: the paper quotes the case of equality of the isoperimetric inequality.
Here equality in the Cauchy-Schwarz inequality on the level sets gives `|∇v|² = g(v)`, for
`v = (log u) / 2`, on an open set. With `S = P^(1/N)` this is `|S - z S'|² + |S'|² = 1`, and hence
`S'' = 0`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N : ℕ} {P : ℂ[X]}

/-- For one polynomial, `N ≥ 1`, the function `u` is not constant: `T > 1 / (N + 1)`. -/
theorem inv_lt_supDensity (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    1 / (N + 1 : ℝ) < supDensity N P := by
  sorry

/-- The distribution function of one polynomial is continuous. -/
theorem continuous_superlevel (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    Continuous (superlevel N P) := by
  sorry

/-- The complex analytic step: if `|(1 + |z|²) P'(z) / P(z) - N z̄|² = N² (u(z)^(-1/N) - 1)` on a
non-empty open set where `P ≠ 0`, then the supremum of `u` is `1`. -/
theorem supDensity_eq_one_of_norm_sq_eq (hN : N ≠ 0) (hP : P.natDegree ≤ N)
    (h1 : polyNorm N P = 1) {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty)
    (h : ∀ z ∈ V, P.eval z ≠ 0 ∧
      ‖(1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z‖ ^ 2 =
        N ^ 2 * (density N P z ^ (-(1 / (N : ℝ))) - 1)) :
    supDensity N P = 1 := by
  sorry

/-- The geometric step: if `μ = μ₀` on `(t₁, t₂)`, then the gradient of `log u` is a function of `u`
in the set `{t₁ < u < t₂}`. Since the degree is less than `N`, `u` tends to `0` at infinity. -/
theorem norm_sq_eq_of_superlevel_eq (hP : P.natDegree < N) (h1 : polyNorm N P = 1)
    {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ supDensity N P)
    (heq : ∀ t ∈ Ioo t₁ t₂, superlevel N P t = modelSuperlevel N t) :
    ∀ z, density N P z ∈ Ioo t₁ t₂ →
      ‖(1 + ‖z‖ ^ 2 : ℝ) * (P.derivative.eval z / P.eval z) - N * conj z‖ ^ 2 =
        N ^ 2 * (density N P z ^ (-(1 / (N : ℝ))) - 1) := by
  sorry

/-- If `T < 1`, then `μ` and `μ₀` are not equal on any interval of `(0, T)`. -/
theorem exists_superlevel_ne (hN : N ≠ 0) (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1)
    (hT : supDensity N P < 1) {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂)
    (h2 : t₂ ≤ supDensity N P) : ∃ t ∈ Ioo t₁ t₂, superlevel N P t ≠ modelSuperlevel N t := by
  sorry

end ConcStab
