/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Basic
public import ConcStab.Profile

/-!
# The isoperimetric inequality and the distribution function

The first part of Lemma 2.2, for families: `(1 - μ(t)) / t^(1/N)` does not decrease. The proof uses
the isoperimetric inequality of the sphere, through the comparison theorem of the formalization of
MR4929479 (folder `Monotonicity/`), applied to `∑ |P_j|² / (1 + |z|²)^s` with `s > N` real; then
`s → N`.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {R : Fin k → ℂ[X]}

/-- The integrated form of (26): `(1 - μ(t)) / t^(1/N)` does not decrease on `(0, T)`. -/
theorem IsNormalizedFamily.monotoneOn_one_sub_div (hN : N ≠ 0) (hR : IsNormalizedFamily N R) :
    MonotoneOn (fun t ↦ (1 - famSuperlevel N R t) / t ^ (1 / (N : ℝ))) (Ioo 0 (famSup N R)) := by
  sorry

/-- The distribution function of a normalized family is a profile. -/
theorem IsNormalizedFamily.isProfile (hN : N ≠ 0) (hR : IsNormalizedFamily N R) :
    IsProfile N (famSuperlevel N R) (famSup N R) := by
  sorry

end ConcStab
