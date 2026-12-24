# rv3: Entropy, Fock/*, Sharpness (blueprint G, I, J), errata 13-18 and 25

Method: the statements read against pp. 1-5 and 16-28 of the PDF; proofs redone by hand; numerics in `scratch/rv3/num.py`, `num2.py`; Lean test `scratch/rv3/T.lean`. The five files elaborate without errors.

## Verdict
| Module | Statements | Written proof |
|---|---|---|
| G / `Entropy` | true; two unused hypotheses (3) | correct, complete; names to fix (7) |
| I1 / `Fock/Basic` | true, faithful | too short for the kernel facts, but all of them can be copied (2) |
| I2 / `Fock/Limits` | true, faithful; unused `hΩ` in three theorems (4) | correct |
| I3 / `Fock/Main` | true; `hfin` not needed in Cor. 4.2 (5) | correct; one shared lemma to extract (8) |
| J / `Sharpness` | true, faithful; unused `h0` in one theorem (6) | J2, bound of `D_N`: not a proof (1). The rest is correct |

No blocker: no statement is false.

## Majors
1. **J2, `proposition5_1`, lower bound of `D_N`: the proof is not complete** ("with the right `a`; any correct route is fine"; the bounds for `r ≥ 1` are garbled). Replace by this proof, for all `r ≥ 0` at once, no cases `r ≤ 1`, `r ≥ 1`:
   Let `e = ε²/N ≤ 1`, `X = N r²`. Then `εr = √(eX)`, and `(1+r²)^N ≥ 1+X+X²/4`, as `(N-1)/(2N) ≥ 1/4`. Claim: `(1+√(eX))² ≤ (1+e)(1-e²/256)(1+X+X²/4)`.
   Since `(1+e)(1+X)-(1+√(eX))² = (√X-√e)²`, the claim is `(√X-√e)² + (1+e)X²/4 ≥ (e²/256)(1+e)(1+X+X²/4)`.
   If `X ≥ e/4`: `e² ≤ 16X²`, `e²X ≤ 4X²`, `e²X² ≤ X²`, so `(e²/256)(1+X+X²/4) ≤ X²(1/16+1/64+1/1024) ≤ X²/4`.
   If `X < e/4`: `(√X-√e)² ≥ e/4`, and the right side is `≤ (e²/256)·2·(1+1/4+1/64) ≤ e/64`.
   Hence `1-T ≥ ε⁴/(256N²)`, and `D² ≥ 1-T` gives `D ≥ ε²/(16N)`: `c = 1/16`. (Checked on a grid.)
2. **I1: the source to copy is incomplete.** `FockNorm.lean` has no pointwise bound and no reproducing formula, and the document proves neither. They are in `MZFock/FockHilbert.lean`: `enorm_sq_le` (for `fockDensity_le`), `integral_mul_conj_fockKernel` (`⟨f, k_w⟩ = f(w)`, for `fockKernelDist_sq` and the norm of `κ_a`), `integral_monomialFock_mul_conj` (orthogonality, needed in `lemma4_1` for `P ≠ Q`). Fix: name this file and these three theorems in I1 and I2, and say that `fockSq` is in `MZFock/Defs.lean`.
   Needed with them: `Defs`, `enorm_add_sq_le` (`SampleSum`), `lowerGamma` and `fockKernel_self` (`IncompleteGamma`), `FockNorm`. Keep the namespace `MZFock`: `MemFock`, `fockKernel` (two arguments there) and `normKernel` exist in both projects. The weight is the same, `e^{-π|z|²}`.

## Minors: unused or removable hypotheses (an implementer must stop on an unused one)
3. `IsEntropyFunction.integral_comp_eq`: `[SFinite ν]` and `hu : Measurable u` are not needed. `lintegral_comp_eq_lintegral_meas_lt_mul` in Mathlib holds for every measure and `AEMeasurable u`, which `hui` gives. Use it with `g₁ = (λ-Φ')1_{(0,1/2)}` and `g₂ = (Φ'-λ)1_{(1/2,1)}`. Fix: remove both; docstring "on any measure space".
4. `tendsto_mul_chordalMeasure_rescaleSet`, `lemma4_2`, `lemma4_3`: `hΩ : MeasurableSet Ω` is not needed. For the first one a full proof without it, from `integral_rescale`, compiles in `scratch/rv3/T.lean`; the other two use the same formula. Fix: remove `hΩ` in the three (keep it in `lemma4_2_asymmetry`). In `lemma4_3`, `h1` can also go (for `P = 0` both sides are `0`); optional.
5. `corollary4_2`: `hfin` follows from the integrability of `Φ(u_f)`, so the theorem can be stated without it, nearer to the paper. Proof: with `λ = Φ'(1/2)` and `s = min(ts, 1/2)`, `|{u_f>t}| ≥ log(1/t)` on `(0,s)`, so `∫₀^{1/2}|Φ'-λ|log(1/t)dt ≤ ∫₀^s|Φ'-λ||{u_f>t}|dt + log(1/s)∫_s^{1/2}|Φ'-λ| < ∞`; by the layer cake this is `∫|G(min(e^{-π|z|²},1/2))|dz`. Fix: remove `hfin`, add these lines to I3. In `lemma4_4` `hfin` is needed.
6. `measure_factor_sharp`: `h0 : 0 ≤ c` is not used: the proof needs only `1-c/2 > 1/2`. Fix: remove it. `asymmetry_exponent_sharp`: `hN` can be removed (for `N = 0` the deficit is `0` and the asymmetry of `Ω_η` is positive) if `deficit ≥ 0` is read from the explicit integral, not from (1). `entropy_exponent_sharp`: `h0` is used, keep it.

## Minors: documents
7. G1: `ConvexOn.hasDerivWithinAt_Ioi` does not exist. Use `ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior`, `ConvexOn.monotoneOn_rightDeriv`, `intervalIntegral.integrableOn_deriv_right_of_nonneg` (for `-G` on `[0,1/2]`, `G` on `[1/2,1]`) and `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`: they work on the closed interval, the limit `η → 0` is not needed.
   The name `ConcStab.slope` hides Mathlib's `slope`, which occurs in the convexity lemmas; rename it `rightSlope` before the freeze.
8. I3: the limit `(N+1)μ_N(t) → |{u>t}|` for a.e. `t`, with the bound `C log(C/t)`, is used in `lemma4_4` and in `exists_fock_crossing`: make it a lemma of `Fock/Limits`. The level sets are null for all but countably many `t` because `u` is integrable; real analyticity is not needed. The same bound for `u` and `∫|Φ'|log(C/t) < ∞` give the integrability in `lemma4_4` without the `G(Cx)` step.
   `exists_fock_crossing` needs also the constant of E3 (C5 has it as a hypothesis): say it.
9. J2, entropy: correct. A shorter way without the Taylor series of `log`: the circle mean of `|1+w|²log|1+w|²` is `≥ 2r²-r⁴` for all `r`. For `r ≤ 1` average `(1+a)log(1+a) ≥ a+a²/2-a³/6`, `a = |1+w|²-1`: the mean is `≥ 2r²-r⁴/2-r⁶/6`. For `r ≥ 1` use Jensen: `(1+r²)log(1+r²) ≥ 2r²-r⁴`. Then `C ≥ c_ε⁻¹(2ε²/(N(N+1)) - 2ε⁴/((N-1)N(N+1)))`, and `c' = 5` is enough.
10. J4: `sup u ≤ 1-ε²` holds for all `ε² ≤ 1/3`, for every `N ≥ 2` (not "depending on `N`"): `2ε√C(N,2) ≤ √2·εN ≤ √(1-ε²)N`. Write the tail: `1-c₂ = (N+1)C(N,2)∫_{1/2}^1x²(1-x)^{N-2}dx ≤ N(N+1)2^{-N}`, `c₀ ≥ 7/8`, so `1-c₂/c₀ ≤ 2N(N+1)2^{-N}`.
11. J5: correct; `η ≤ ℓ` must be added. Shorter than the caps: if `z` and `-z` are in the disc of centre `a`, the sum of the two inequalities is `|z|²+|a|² ≤ ℓ(1+|a|²)(1+|z|²)`, i.e. `x-ℓ ≤ |a|²(ℓ-(1-x)) ≤ 0`, false for `ℓ < x ≤ 1/2`.
12. `Fock/Main.lean`, header: "it is always less than `+∞` or equal to it" says nothing; delete it.
13. I2 `lemma4_1`: the paper uses dominated convergence, the document uses coefficients; give the reason (it follows from `polyInner_eq_sum`). README: I needs also A and C, G needs also B.

## Statements checked
- `le_integral_slope_mul`: the cases `ts = 1`, `b ≤ ts`, `ts ≤ a`, `a < ts < b`, also for `δ < 0`. `exists_one_sub_famSup_le`: also for constant `u` (`T = 1/(N+1)`).
- `integral_rescale` for non-integrable `F` and non-measurable `Ω`: both sides change in the same way. Small `N` (degree `> N`, `N = 0`) gives junk values, which do not matter for limits.
- `lemma4_2_asymmetry`: both bounds correct; `h0`, `hfin` needed. `corollary4_1*`: `volume Ω ≠ ⊤` needed for the asymmetry (`volume.real = 0`). `1+V ≤ 2e^{V/2}` is right.
- `corollary4_2`: the integrability of `Φ(u_f)` is needed (otherwise the Bochner integral is `0`).
- Numerics: `P = 1+1.3z` normalized, `Ω` = two discs, `N = 5,…,1000`: concentration `0.5498 → 0.5497`, sup `0.9465 → 0.9464`, entropy `1.0746 → 1.0756`, `(1-m)^{N+1}` `0.1496 → 0.1464`, asymmetry `0.808 → 0.823` (value at `N = 1000`, then the limit). One crossing of `|{u>t}|` and `log(1/t)` for `zⁿ`, `n = 1, 2, 5`.
- Prop. 5.1, `N = 2,…,60`: `(1-T)N²/ε⁴ → (N-1)/(2N)` and `(S-S(1))N²/ε⁴ → 1/2`, as printed in (41), (42).

## Errata
- 13, 14, 15, 16, 17, 18, 25: confirmed in the PDF (pp. 20-21; 3, 21, 23, 24; 23; 25; 25; 25; 24). 16: the integrand needs the absolute value of the bracket. 17: for Cor. 4.2 it is enough that `S_Φ(f) < ∞` (5).
- 25: numerically the factor `K^{3/2}/m(Ω^N)` is `36, 131, 799, 9116` for `N = 5, 20, 100, 1000`; the refined factor tends to `e^V(1+1/V)`. The proof of the refined form in F5 is consistent. The factor `√u₀` is necessary for the printed `e^{3|Ω|/2}/|Ω|`: with `2ε` one gets only `e^{3V/2}(1+1/V)`.
- **Missing, to add:**
  a. p. 25, Section 5: the sharpness of the exponent in **Prop. 1.1** cannot be inherited from the Fock space, for the reason of 25 (the factor `1/m(Ω^N)` grows like `N`). `asymmetry_exponent_sharp` is the repair.
  b. p. 24, proof of Lemma 4.3: the functions *decrease* with `N`, so monotonicity alone does not allow to interchange the limit and the supremum; uniform decay at infinity (Dini) is needed.
  c. p. 25, proof of Lemma 4.4: in `u_N` after the change of variables `P^N(z)` must be `P(z)`; `S_{N,Φ}(P_N)` is `S_{N,Φ}(P^N)`.
  d. p. 27: `ι_M(ε)` diverges for `M = 1`; "M ≥ 1" must be "M ≥ 2" (only `M = N, N+1 ≥ 2` is used). The bound of `C_{2,ε}` must be for `|C_{2,ε}|`.
  e. p. 22, Lemma 4.2: the second limit needs `|Ω| > 0`.

## Not checked
The proofs of blueprints A-F and H, on which G, I, J depend (only the interfaces, and F5 for erratum 25); (3), (5), (6) were checked by hand, not in Lean; that the MZFock files compile with toolkit v0.4.0 (they use v0.3.0, same Lean version).
