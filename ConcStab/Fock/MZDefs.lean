/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
-- Provenance: copied, keeping only what is needed, from `Defs.lean` of
-- MR4492500/MZFock (same author), keeping the namespace `MZFock`.
module

public import Mathlib

/-!
# The Fock space: definitions

The space `ℱ²` with its norm with values in `[0, ∞]`, its kernel and its monomials.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### The Fock space -/

/-- The square of the norm (1) of the Fock space, `‖f‖² = ∫ |f(z)|² e^{-π|z|²} dm(z)`. -/
noncomputable def fockSq (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2)))

/-- The Fock space `ℱ²`: the entire functions with finite norm. -/
structure MemFock (f : ℂ → ℂ) : Prop where
  /-- `f` is entire. -/
  differentiable : Differentiable ℂ f
  /-- `f` has finite norm. -/
  fockSq_lt_top : fockSq f < ∞

/-- The reproducing kernel of the Fock space, `k(z, w) = e^{π z w̄}`. -/
noncomputable def fockKernel (z w : ℂ) : ℂ := Complex.exp (Real.pi * z * conj w)

/-- The normalized monomial `e_k(z) = (πᵏ / k!)^{1/2} zᵏ`. -/
noncomputable def monomialFock (k : ℕ) (z : ℂ) : ℂ :=
  (√(Real.pi ^ k / k.factorial) : ℝ) * z ^ k

/-- The closed disc `B_ρ` with centre `0` and `π ρ² = x`. It is empty for `x < 0`. -/
def fockDisc (x : ℝ) : Set ℂ := {z | Real.pi * ‖z‖ ^ 2 ≤ x}

/-- The lower incomplete gamma function (5), `γ(n + 1, x) = ∫_0^x tⁿ e^{-t} dt`. -/
noncomputable def lowerGamma (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, t ^ n * Real.exp (-t)

end MZFock
