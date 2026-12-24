/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Basic

/-!
# Orthonormal bases and eigenvalues in `𝒫_N`

The spectral theorem for the operators of `𝒫_N`, for the inner product `polyInner N`. The statements
do not use an instance of inner product space: `polyInner N` is linear in the first variable, and
Mathlib's inner product in the second.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit

namespace ConcStab

variable {N : ℕ}

/-- `e` is an orthonormal basis of `𝒫_N`. -/
def IsOrthoBasis (N : ℕ) (e : Fin (N + 1) → PolySpace N) : Prop :=
  ∀ i j, polyInner N (e i) (e j) = if i = j then 1 else 0

/-- The orthonormal basis `e_n(z) = √(N choose n) zⁿ`. -/
theorem exists_isOrthoBasis_monomial (N : ℕ) : ∃ e : Fin (N + 1) → PolySpace N,
    IsOrthoBasis N e ∧ ∀ n, (e n : ℂ[X]) = C ((√(N.choose n) : ℝ) : ℂ) * X ^ (n : ℕ) := by
  sorry

/-- The expansion of a polynomial in an orthonormal basis. -/
theorem IsOrthoBasis.sum_eq {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e)
    (q : PolySpace N) : ∑ j, polyInner N q (e j) • e j = q := by
  sorry

/-- The trace in an orthonormal basis. -/
theorem IsOrthoBasis.trace_eq {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e)
    (A : PolySpace N →ₗ[ℂ] PolySpace N) :
    LinearMap.trace ℂ (PolySpace N) A = ∑ j, polyInner N (A (e j)) (e j) := by
  sorry

/-- The reproducing kernel in an orthonormal basis. -/
theorem IsOrthoBasis.sum_eval_mul {e : Fin (N + 1) → PolySpace N} (he : IsOrthoBasis N e)
    (z w : ℂ) : ∑ j, (e j : ℂ[X]).eval z * star ((e j : ℂ[X]).eval w) = (1 + z * star w) ^ N := by
  sorry

/-- **The spectral theorem** in `𝒫_N`, for an operator with a real quadratic form. The roots of the
characteristic polynomial are the eigenvalues, with their multiplicities. -/
theorem exists_eigenbasis {A : PolySpace N →ₗ[ℂ] PolySpace N}
    (hA : ∀ q, (polyInner N (A q) q).im = 0) :
    ∃ (x : Fin (N + 1) → ℝ) (e : Fin (N + 1) → PolySpace N), IsOrthoBasis N e ∧
      (∀ j, A (e j) = (x j : ℂ) • e j) ∧
      A.charpoly.roots = Finset.univ.val.map fun j ↦ (x j : ℂ) := by
  sorry

/-- The Schatten norm in terms of the eigenvalues. -/
theorem schattenNorm_eq {A : PolySpace N →ₗ[ℂ] PolySpace N} {x : Fin (N + 1) → ℝ}
    (hx : A.charpoly.roots = Finset.univ.val.map fun j ↦ (x j : ℂ)) (p : ℝ) :
    schattenNorm p A = (∑ j, |x j| ^ p) ^ (1 / p) := by
  sorry

/-- The trace norm is at least the sum of the diagonal in any orthonormal basis. -/
theorem sum_norm_polyInner_le {A : PolySpace N →ₗ[ℂ] PolySpace N}
    (hA : ∀ q, (polyInner N (A q) q).im = 0) {e : Fin (N + 1) → PolySpace N}
    (he : IsOrthoBasis N e) : ∑ j, ‖polyInner N (A (e j)) (e j)‖ ≤ schattenNorm 1 A := by
  sorry

end ConcStab
