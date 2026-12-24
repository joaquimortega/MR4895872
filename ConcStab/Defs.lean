/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.PolynomialKernel
public import AnalysisToolkit.Sphere.Euclidean.Defs

/-!
# Definitions

The notions of M. Á. García-Ferrero, J. Ortega-Cerdà, *Stability of the concentration inequality on
polynomials*, Comm. Math. Phys. 406 (2025), 112. The measure `m` of the paper is
`AnalysisToolkit.chordalMeasure`, the probability `dx dy / (π (1 + |z|²)²)` on `ℂ`, and the chordal
distance `d` of the paper is `chordalDist / √π`.

## Main definitions

* `polyInner`, `polyNorm`: the inner product and the norm of the space `𝒫_N` of the polynomials of
  degree at most `N`; `normKernel N a` is the normalized reproducing kernel `κ_{N,a}`.
* `concentration`, `deficit`, `kernelDist`: `C_{N,Ω}(P)`, `δ_N(P, Ω)` and `D_N(P)`.
* `asymmetry`: the Fraenkel asymmetry `𝒜_m(Ω)`; `wehrlEntropy`: `S_{N,Φ}(P)`.
* `superlevel`, `modelSuperlevel`: the distribution functions `μ` and `μ₀`.
* `IsDensityOperator`, `opDensity`, `opConcentration`, `opWehrlEntropy`, `schattenNorm`,
  `opKernelDist`: Section 6.
* `fockNorm`, `fockConcentration`, `fockKernelDist`, `lebAsymmetry`, `fockWehrlEntropy`: Section 4.
* `localization`: the operator `L_Ω` of Section 7; `IsSymmRearrangement`: symmetric decreasing
  rearrangements on the sphere.
-/

@[expose] public noncomputable section

open MeasureTheory Set Polynomial AnalysisToolkit
open scoped ComplexConjugate ENNReal

namespace ConcStab

/-! ### Polynomials with the spherical weight -/

/-- The function `u(z) = |P(z)|² / (1 + |z|²)^N`. -/
def density (N : ℕ) (P : ℂ[X]) (z : ℂ) : ℝ := ‖P.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ N

/-- The inner product `⟨P, Q⟩_N = (N + 1) ∫ P Q̄ / (1 + |z|²)^N dm` of `𝒫_N`. -/
def polyInner (N : ℕ) (P Q : ℂ[X]) : ℂ :=
  (N + 1) * ∫ z, P.eval z * conj (Q.eval z) / ((1 + ‖z‖ ^ 2) ^ N : ℝ) ∂chordalMeasure

/-- The norm `‖P‖_N` of `𝒫_N`. -/
def polyNorm (N : ℕ) (P : ℂ[X]) : ℝ := √((N + 1) * ∫ z, density N P z ∂chordalMeasure)

/-- The reproducing kernel `k_N(·, a) = (1 + ā z)^N` of `𝒫_N`. -/
def reprKernel (N : ℕ) (a : ℂ) : ℂ[X] := (1 + C (conj a) * X) ^ N

/-- The normalized reproducing kernel `κ_{N,a} = (1 + ā z)^N / (1 + |a|²)^(N/2)`. -/
def normKernel (N : ℕ) (a : ℂ) : ℂ[X] := C ((√(1 + ‖a‖ ^ 2) ^ N : ℝ) : ℂ)⁻¹ * reprKernel N a

/-- The concentration `C_{N,Ω}(P)`. -/
def concentration (N : ℕ) (Ω : Set ℂ) (P : ℂ[X]) : ℝ :=
  ((N + 1) * ∫ z in Ω, density N P z ∂chordalMeasure) / polyNorm N P ^ 2

/-- The closed disc of centre `0` and measure `ℓ ∈ [0, 1]`. For `ℓ = 1` it is the plane. With
`ℓ = m(Ω)` it is the disc `Ω*` of the paper. -/
def centredDisc (ℓ : ℝ) : Set ℂ := {z | chordalDist z 0 ^ 2 ≤ ℓ}

/-- The distance `D_N(P)` of `P` to the set of the functions `e^{iθ} κ_{N,a}`. The paper writes a
minimum; it is an infimum (for `P = z^N` it is not attained). -/
def kernelDist (N : ℕ) (P : ℂ[X]) : ℝ :=
  ⨅ p : ℂ × ℝ, polyNorm N (P - C (Complex.exp (p.2 * Complex.I)) * normKernel N p.1)

/-- The combined deficit `δ_N(P, Ω) = 1 - C_{N,Ω}(P) / C_{N,Ω*}(1)`. -/
def deficit (N : ℕ) (P : ℂ[X]) (Ω : Set ℂ) : ℝ :=
  1 - concentration N Ω P / concentration N (centredDisc (chordalMeasure.real Ω)) 1

/-- The closed disc `𝒟_r(z)` of the distance `d = chordalDist / √π`. -/
def chordalDisc (z : ℂ) (r : ℝ) : Set ℂ := {w | chordalDist z w / √Real.pi ≤ r}

/-- The distance `𝒜_ν(A, B) = (ν(A \ B) + ν(B \ A)) / ν(A)` of two sets of the same measure. -/
def setDist (ν : Measure ℂ) (A B : Set ℂ) : ℝ := (ν.real (A \ B) + ν.real (B \ A)) / ν.real A

/-- The Fraenkel asymmetry `𝒜_m(Ω)`: the distance of `Ω` to the discs of the same measure. -/
def asymmetry (Ω : Set ℂ) : ℝ :=
  sInf {x | ∃ z r, chordalMeasure (chordalDisc z r) = chordalMeasure Ω ∧
    x = setDist chordalMeasure Ω (chordalDisc z r)}

/-- The generalized Wehrl entropy `S_{N,Φ}(P) = -(N + 1) ∫ Φ(|P̂|² / (1 + |z|²)^N) dm`, where
`P̂ = P / ‖P‖_N`. -/
def wehrlEntropy (N : ℕ) (Φ : ℝ → ℝ) (P : ℂ[X]) : ℝ :=
  -((N + 1) * ∫ z, Φ (density N P z / polyNorm N P ^ 2) ∂chordalMeasure)

/-- The supremum `T` of `u`. -/
def supDensity (N : ℕ) (P : ℂ[X]) : ℝ := ⨆ z, density N P z

/-- The distribution function `μ(t) = m({u > t})`. -/
def superlevel (N : ℕ) (P : ℂ[X]) (t : ℝ) : ℝ := chordalMeasure.real {z | t < density N P z}

/-- The distribution function `μ₀(t) = 1 - t^(1/N)` of the constant `1`. -/
def modelSuperlevel (N : ℕ) (t : ℝ) : ℝ := 1 - t ^ (1 / (N : ℝ))

/-- `t*` satisfies (27): `μ ≥ μ₀` on `(0, t*]` and `μ ≤ μ₀` on `[t*, T]`, with `0 < t* < T`. -/
structure IsCrossingPoint (N : ℕ) (P : ℂ[X]) (ts : ℝ) : Prop where
  mem_Ioo : ts ∈ Ioo 0 (supDensity N P)
  le_of_le : ∀ t ∈ Ioc 0 ts, modelSuperlevel N t ≤ superlevel N P t
  le_of_ge : ∀ t ∈ Icc ts (supDensity N P), superlevel N P t ≤ modelSuperlevel N t

/-- `Φ` is an admissible function for the generalized entropy: continuous and convex on `[0, 1]`,
with `Φ(0) = 0`, and not linear. -/
structure IsEntropyFunction (Φ : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Icc 0 1) Φ
  continuousOn : ContinuousOn Φ (Icc 0 1)
  map_zero : Φ 0 = 0
  not_linear : ¬ ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, Φ t = c * t

/-! ### Operators on `𝒫_N` -/

/-- The space `𝒫_N` of the polynomials of degree at most `N`. -/
abbrev PolySpace (N : ℕ) : Type := Polynomial.degreeLE ℂ (N : WithBot ℕ)

/-- `𝒫_N` has finite dimension. -/
instance finite_polySpace (N : ℕ) : Module.Finite ℂ (PolySpace N) := by
  classical
  exact Module.Finite.iff_fg.2 ⟨_, Polynomial.degreeLE_eq_span_X_pow.symm⟩

/-- `ρ` is positive semidefinite, for the inner product of `𝒫_N`, and has trace `1`. -/
structure IsDensityOperator (N : ℕ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) : Prop where
  re_nonneg : ∀ q : PolySpace N, 0 ≤ (polyInner N (ρ q) q).re
  im_eq_zero : ∀ q : PolySpace N, (polyInner N (ρ q) q).im = 0
  trace_eq_one : LinearMap.trace ℂ (PolySpace N) ρ = 1

/-- The normalized reproducing kernel, as an element of `𝒫_N`. -/
def normKernelMem (N : ℕ) (a : ℂ) : PolySpace N :=
  ⟨normKernel N a, by
    rw [Polynomial.mem_degreeLE, ← Polynomial.natDegree_le_iff_degree_le, normKernel, reprKernel]
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le N ?_ |>.trans_eq (mul_one N))
    rw [add_comm, ← C_1]
    exact natDegree_linear_le⟩

/-- The function `u(z) = ⟨κ_{N,z}, ρ κ_{N,z}⟩_N`. -/
def opDensity (N : ℕ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) (z : ℂ) : ℝ :=
  (polyInner N (normKernelMem N z) (ρ (normKernelMem N z))).re

/-- The projection `Π_{κ_{N,a}}(q) = q(a) / (1 + |a|²)^(N/2) κ_{N,a}` on a normalized reproducing
kernel. The operator `Π_1` is the case `a = 0`. -/
def kernelProj (N : ℕ) (a : ℂ) : PolySpace N →ₗ[ℂ] PolySpace N :=
  (((√(1 + ‖a‖ ^ 2) ^ N : ℝ) : ℂ)⁻¹ • (Polynomial.leval a).comp
    (Polynomial.degreeLE ℂ (N : WithBot ℕ)).subtype).smulRight (normKernelMem N a)

/-- The concentration `C_{N,Ω}[ρ] = ∫_Ω u dm / ∫_ℂ u dm`. -/
def opConcentration (N : ℕ) (Ω : Set ℂ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) : ℝ :=
  (∫ z in Ω, opDensity N ρ z ∂chordalMeasure) / ∫ z, opDensity N ρ z ∂chordalMeasure

/-- The entropy `S_{N,Φ}[ρ] = -(N + 1) ∫ Φ(u) dm`. -/
def opWehrlEntropy (N : ℕ) (Φ : ℝ → ℝ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) : ℝ :=
  -((N + 1) * ∫ z, Φ (opDensity N ρ z) ∂chordalMeasure)

/-- The deficit `δ_N[ρ, Ω] = 1 - C_{N,Ω}[ρ] / C_{N,Ω*}[Π_1]`. -/
def opDeficit (N : ℕ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) (Ω : Set ℂ) : ℝ :=
  1 - opConcentration N Ω ρ /
    opConcentration N (centredDisc (chordalMeasure.real Ω)) (kernelProj N 0)

/-- The Schatten norm `(∑ |λ|^p)^(1/p)` of a self-adjoint operator; the sum is over the eigenvalues
with their multiplicities, that is, over the roots of the characteristic polynomial. -/
def schattenNorm {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Module.Free ℂ V]
    (p : ℝ) (A : V →ₗ[ℂ] V) : ℝ :=
  (A.charpoly.roots.map fun x ↦ ‖x‖ ^ p).sum ^ (1 / p)

/-- The distance `D_N[ρ]`, in the trace norm, to the projections on the normalized reproducing
kernels. It is an infimum, not always a minimum. -/
def opKernelDist (N : ℕ) (ρ : PolySpace N →ₗ[ℂ] PolySpace N) : ℝ :=
  ⨅ a : ℂ, schattenNorm 1 (ρ - kernelProj N a)

/-! ### The Bargmann-Fock space -/

/-- The function `|f(z)|² e^{-π|z|²}`. -/
def fockDensity (f : ℂ → ℂ) (z : ℂ) : ℝ := ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)

/-- `f` belongs to the Bargmann-Fock space `ℱ²`. -/
structure MemFock (f : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ f
  integrable : Integrable (fockDensity f)

/-- The norm of `ℱ²`. -/
def fockNorm (f : ℂ → ℂ) : ℝ := √(∫ z, fockDensity f z)

/-- The normalized reproducing kernel `κ_a(z) = e^{-π|a|²/2} e^{π ā z}` of `ℱ²`. -/
def fockKernel (a z : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * ‖a‖ ^ 2 / 2 : ℝ)) * Complex.exp (Real.pi * conj a * z)

/-- The distance `D(f)` of `f` to the functions `e^{iθ} κ_a`. -/
def fockKernelDist (f : ℂ → ℂ) : ℝ :=
  ⨅ p : ℂ × ℝ, fockNorm fun z ↦ f z - Complex.exp (p.2 * Complex.I) * fockKernel p.1 z

/-- The concentration `C_Ω(f)` in `ℱ²`. -/
def fockConcentration (Ω : Set ℂ) (f : ℂ → ℂ) : ℝ := (∫ z in Ω, fockDensity f z) / fockNorm f ^ 2

/-- The closed Euclidean disc of centre `0` and area `ℓ`. -/
def planeDisc (ℓ : ℝ) : Set ℂ := {z | Real.pi * ‖z‖ ^ 2 ≤ ℓ}

/-- The deficit `δ(f, Ω) = 1 - C_Ω(f) / C_{Ω*}(1)` in `ℱ²`. -/
def fockDeficit (f : ℂ → ℂ) (Ω : Set ℂ) : ℝ :=
  1 - fockConcentration Ω f / fockConcentration (planeDisc (volume.real Ω)) fun _ ↦ 1

/-- The Fraenkel asymmetry `𝒜(Ω)` for the Lebesgue measure and the Euclidean discs. -/
def lebAsymmetry (Ω : Set ℂ) : ℝ :=
  sInf {x | ∃ z ρ, volume (Metric.closedBall z ρ) = volume Ω ∧
    x = 2 * volume.real (Ω \ Metric.closedBall z ρ) / volume.real Ω}

/-- The entropy `S_Φ(f) = -∫ Φ(|f(z)|² e^{-π|z|²}) dz`. -/
def fockWehrlEntropy (Φ : ℝ → ℝ) (f : ℂ → ℂ) : ℝ := -∫ z, Φ (fockDensity f z)

/-- The rescaled polynomial `P^N(z) = P(√(N/π) z)`. -/
def rescale (N : ℕ) (P : ℂ[X]) : ℂ[X] := P.comp (C ((√(N / Real.pi) : ℝ) : ℂ) * X)

/-- The rescaled set `Ω^N = √(π/N) Ω`. -/
def rescaleSet (N : ℕ) (Ω : Set ℂ) : Set ℂ := (fun z : ℂ ↦ ((√(Real.pi / N) : ℝ) : ℂ) * z) '' Ω

/-! ### Localization operators and rearrangements on the sphere -/

/-- The function `L_Ω[p](z) = (N + 1) ∫_Ω (1 + z w̄)^N / (1 + |w|²)^N p(w) dm(w)`. -/
def localizationFun (N : ℕ) (Ω : Set ℂ) (p : ℂ[X]) (z : ℂ) : ℂ :=
  (N + 1) * ∫ w in Ω, (1 + z * conj w) ^ N / ((1 + ‖w‖ ^ 2) ^ N : ℝ) * p.eval w ∂chordalMeasure

/-- `A` is the localization operator `L_Ω` of `𝒫_N`. The operator exists and is unique, see
`exists_isLocalizationOp`. -/
def IsLocalizationOp (N : ℕ) (Ω : Set ℂ) (A : PolySpace N →ₗ[ℂ] PolySpace N) : Prop :=
  ∀ (p : PolySpace N) (z : ℂ), (A p : ℂ[X]).eval z = localizationFun N Ω p z

/-- The norm of an operator of `𝒫_N`: the supremum of `‖A p‖_N / ‖p‖_N` (the value is `0` for
`p = 0`). -/
def opNorm (N : ℕ) (A : PolySpace N →ₗ[ℂ] PolySpace N) : ℝ :=
  ⨆ p : PolySpace N, polyNorm N (A p) / polyNorm N p

/-- `fs` is a symmetric decreasing rearrangement of `f` on the sphere `𝕊^n`, with pole `e`: it
decreases with the distance to `e`, and it has the same distribution function as `f`. -/
structure IsSymmRearrangement {n : ℕ} (e : Sph n) (f fs : Sph n → ℝ≥0∞) : Prop where
  measurable : Measurable fs
  anti : ∀ x y, dist x e ≤ dist y e → fs y ≤ fs x
  measure_eq : ∀ t, normSphereMeasure n {x | t < fs x} = normSphereMeasure n {x | t < f x}

end ConcStab
