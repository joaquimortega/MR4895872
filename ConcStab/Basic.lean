/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ConcStab.Defs

/-!
# The space `𝒫_N`: basis, kernel, distribution functions, normal form

Section 1 and the beginning of Section 2 of the paper. The estimates are proved for finite families
`P₁, …, P_k` of polynomials with `∑ ‖P_j‖² = 1` and `u = ∑ |P_j|² / (1 + |z|²)^N`: one polynomial is
the case `k = 1`, and the operators of Section 6 are the general case.
-/

@[expose] public section

open MeasureTheory Set Polynomial AnalysisToolkit Filter
open scoped ComplexConjugate ENNReal Topology

namespace ConcStab

variable {N k : ℕ} {P Q : ℂ[X]}

/-! ### Coefficients, basis, kernel -/

/-- The inner product of `𝒫_N` in terms of the coefficients. -/
theorem polyInner_eq_sum (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N) :
    polyInner N P Q =
      ∑ n ∈ Finset.range (N + 1), P.coeff n * conj (Q.coeff n) / (N.choose n : ℂ) := by
  sorry

/-- The norm of `𝒫_N` in terms of the coefficients. -/
theorem polyNorm_sq_eq_sum (hP : P.natDegree ≤ N) :
    polyNorm N P ^ 2 = ∑ n ∈ Finset.range (N + 1), ‖P.coeff n‖ ^ 2 / (N.choose n : ℝ) := by
  sorry

/-- `⟨P, P⟩_N = ‖P‖_N²`. -/
theorem polyInner_self (N : ℕ) (P : ℂ[X]) :
    polyInner N P P = ((polyNorm N P ^ 2 : ℝ) : ℂ) := by
  sorry

/-- The norm of `𝒫_N` is definite. -/
theorem polyNorm_eq_zero_iff (hP : P.natDegree ≤ N) : polyNorm N P = 0 ↔ P = 0 := by
  sorry

/-- The norm of a difference. -/
theorem polyNorm_sub_sq (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N) :
    polyNorm N (P - Q) ^ 2 =
      polyNorm N P ^ 2 + polyNorm N Q ^ 2 - 2 * (polyInner N P Q).re := by
  sorry

/-- The functions `e_n(z) = √(N choose n) zⁿ`, `n ≤ N`, are orthonormal in `𝒫_N`. -/
theorem polyInner_basis {n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) :
    polyInner N (C ((√(N.choose n) : ℝ) : ℂ) * X ^ n) (C ((√(N.choose m) : ℝ) : ℂ) * X ^ m) =
      if n = m then 1 else 0 := by
  sorry

/-- The reproducing formula `⟨P, k_N(·, a)⟩_N = P(a)`. -/
theorem polyInner_reprKernel (hP : P.natDegree ≤ N) (a : ℂ) :
    polyInner N P (reprKernel N a) = P.eval a := by
  sorry

/-- The normalized reproducing kernels have degree at most `N`. -/
theorem natDegree_normKernel_le (N : ℕ) (a : ℂ) : (normKernel N a).natDegree ≤ N := by
  sorry

/-- The normalized reproducing kernels have norm `1`. -/
theorem polyNorm_normKernel (N : ℕ) (a : ℂ) : polyNorm N (normKernel N a) = 1 := by
  sorry

/-- The pointwise bound `|P(z)|² / (1 + |z|²)^N ≤ ‖P‖_N²`. -/
theorem density_le (hP : P.natDegree ≤ N) (z : ℂ) : density N P z ≤ polyNorm N P ^ 2 := by
  sorry

/-- The density is nonnegative. -/
theorem density_nonneg (N : ℕ) (P : ℂ[X]) (z : ℂ) : 0 ≤ density N P z := by
  sorry

/-- The density is continuous. -/
theorem continuous_density (N : ℕ) (P : ℂ[X]) : Continuous (density N P) := by
  sorry

/-- The density of an element of `𝒫_N` is integrable. -/
theorem integrable_density (hP : P.natDegree ≤ N) :
    Integrable (density N P) chordalMeasure := by
  sorry

/-! ### Families -/

/-- The function `u = ∑ |P_j|² / (1 + |z|²)^N` of a family of polynomials. -/
noncomputable def famDensity (N : ℕ) (P : Fin k → ℂ[X]) (z : ℂ) : ℝ := ∑ j, density N (P j) z

/-- The supremum `T` of `u`. -/
noncomputable def famSup (N : ℕ) (P : Fin k → ℂ[X]) : ℝ := ⨆ z, famDensity N P z

/-- The distribution function `μ(t) = m({u > t})`. -/
noncomputable def famSuperlevel (N : ℕ) (P : Fin k → ℂ[X]) (t : ℝ) : ℝ :=
  chordalMeasure.real {z | t < famDensity N P z}

/-- The polynomials `P_j` have degree at most `N` and `∑ ‖P_j‖_N² = 1`. -/
structure IsNormalizedFamily (N : ℕ) (P : Fin k → ℂ[X]) : Prop where
  natDegree_le : ∀ j, (P j).natDegree ≤ N
  sum_eq_one : ∑ j, polyNorm N (P j) ^ 2 = 1

/-- A polynomial of norm `1` is a normalized family with one element. -/
theorem isNormalizedFamily_single (hP : P.natDegree ≤ N) (h1 : polyNorm N P = 1) :
    IsNormalizedFamily N ![P] := by
  sorry

/-- The density of a family with one element. -/
theorem famDensity_single (N : ℕ) (P : ℂ[X]) : famDensity N ![P] = density N P := by
  sorry

variable {R : Fin k → ℂ[X]}

/-- The density of a family is continuous. -/
theorem continuous_famDensity (N : ℕ) (R : Fin k → ℂ[X]) : Continuous (famDensity N R) := by
  sorry

/-- The density of a family is nonnegative. -/
theorem famDensity_nonneg (N : ℕ) (R : Fin k → ℂ[X]) (z : ℂ) : 0 ≤ famDensity N R z := by
  sorry

/-- The density of a normalized family is at most `1`. -/
theorem IsNormalizedFamily.density_le_one (hR : IsNormalizedFamily N R) (z : ℂ) :
    famDensity N R z ≤ 1 := by
  sorry

/-- `u ≤ T`. -/
theorem IsNormalizedFamily.density_le_famSup (hR : IsNormalizedFamily N R) (z : ℂ) :
    famDensity N R z ≤ famSup N R := by
  sorry

/-- `0 < T ≤ 1`. -/
theorem IsNormalizedFamily.famSup_mem (hR : IsNormalizedFamily N R) :
    famSup N R ∈ Ioc (0 : ℝ) 1 := by
  sorry

/-- `∫ u dm = 1 / (N + 1)`. -/
theorem IsNormalizedFamily.integral_density (hR : IsNormalizedFamily N R) :
    ∫ z, famDensity N R z ∂chordalMeasure = 1 / (N + 1) := by
  sorry

/-- The layer cake formula: `∫_Ω u dm = ∫_0^1 m(Ω ∩ {u > t}) dt`. -/
theorem IsNormalizedFamily.setIntegral_density (hR : IsNormalizedFamily N R) (Ω : Set ℂ) :
    ∫ z in Ω, famDensity N R z ∂chordalMeasure =
      ∫ t in (0 : ℝ)..1, chordalMeasure.real ({z | t < famDensity N R z} ∩ Ω) := by
  sorry

/-! ### The constant function and the discs -/

/-- The disc `Ω*` has measure `ℓ`. -/
theorem chordalMeasure_centredDisc {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) 1) :
    chordalMeasure.real (centredDisc ℓ) = ℓ := by
  sorry

/-- `u₀(z) = (1 + |z|²)^(-N)`, and `1 / (1 + |z|²) = 1 - |z|² / (1 + |z|²)`. -/
theorem density_one_eq (N : ℕ) (z : ℂ) : density N 1 z = (1 - chordalDist z 0 ^ 2) ^ N := by
  sorry

/-- The concentration of the constant `1` in the disc `Ω*`. -/
theorem concentration_centredDisc_one (N : ℕ) {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) 1) :
    concentration N (centredDisc ℓ) 1 = 1 - (1 - ℓ) ^ (N + 1) := by
  sorry

/-- (4): the distribution function of the constant `1`. -/
theorem superlevel_one (hN : N ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    superlevel N 1 t = modelSuperlevel N t := by
  sorry

/-! ### Rotations and normal form -/

/-- A rotated family is normalized. -/
theorem IsNormalizedFamily.rotate (hR : IsNormalizedFamily N R) {a b : ℂ}
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    IsNormalizedFamily N fun j ↦ rotatePolynomial a b N (R j) := by
  sorry

/-- The density of a rotated family is the composition of `u` with the rotation. -/
theorem famDensity_rotate {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hR : ∀ j, (R j).natDegree ≤ N) :
    famDensity N (fun j ↦ rotatePolynomial a b N (R j)) =ᵐ[chordalMeasure]
      famDensity N R ∘ chordalRotation a b := by
  sorry

/-- The supremum of `u` does not change under rotations. -/
theorem famSup_rotate {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (hR : ∀ j, (R j).natDegree ≤ N) :
    famSup N (fun j ↦ rotatePolynomial a b N (R j)) = famSup N R := by
  sorry

/-- After a rotation of the sphere the supremum of `u` is attained at `0`. The rotation can send the
point at infinity to `0`. -/
theorem IsNormalizedFamily.exists_normalForm (hR : IsNormalizedFamily N R) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
      famDensity N (fun j ↦ rotatePolynomial a b N (R j)) 0 = famSup N R := by
  sorry

/-- The distribution function does not change under rotations. -/
theorem famSuperlevel_congr {k' : ℕ} {R' : Fin k' → ℂ[X]} {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hR : famDensity N R' =ᵐ[chordalMeasure] famDensity N R ∘ chordalRotation a b) :
    famSuperlevel N R' = famSuperlevel N R := by
  sorry

end ConcStab
