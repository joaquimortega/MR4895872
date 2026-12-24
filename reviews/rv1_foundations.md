# rv1 — Defs, Basic (A), Profile (C), Concentration (E), Main (H2), errata 1-13, 22-24

## Verdicts
| Module | Verdict |
|---|---|
| `Defs.lean` | OK. No false, junk or unfaithful definition found |
| `Basic.lean` + A | OK. Two or three shared helpers are missing (1) |
| `Profile.lean` + C | OK. Proofs correct, also with jumps |
| `Concentration.lean` + E | OK. One unused hypothesis (3) |
| `Main.lean` + H2 | OK. `concentration_le` has two hypotheses to drop (2); proof of `lemma2_5` not written (4) |
| Errata 1-13, 22-24 | Correct, except the wording of 7 and page/misprint details of 5; seven errata are missing (8) |

No blocker, no major.

## Findings
1. **Basic, missing helpers** (minor, interface). E7, H2 (normalization in `concentration_le`), K1, K2, M2, M3 all need the following facts, and no statement gives them; each module would prove them again. Add to `Basic.lean`:
   - `polyInner_self (N) (P) : polyInner N P P = ((polyNorm N P ^ 2 : ℝ) : ℂ)` (no degree hypothesis; checked in Lean, proof in `scratch/rv1/check2.lean`);
   - `polyNorm_eq_zero_iff (hP : P.natDegree ≤ N) : polyNorm N P = 0 ↔ P = 0`;
   - `polyNorm_sub_sq (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N) : polyNorm N (P - Q) ^ 2 = polyNorm N P ^ 2 + polyNorm N Q ^ 2 - 2 * (polyInner N P Q).re`.
2. **`Main.concentration_le`** (minor). `h0 : P ≠ 0` and `hΩ : 0 < m(Ω)` are not needed: in both cases the left side is `0` and the right side is `≥ 0` (checked in Lean, `scratch/rv1/names.lean`). `IsLocalization.opNorm_le` has neither hypothesis and its proof (M3) quotes (1) for all `p` and all `Ω`. Fix: drop both.
3. **`IsNormalizedFamily.famDeficit_nonneg`** (minor). `hN` is not needed (`N = 0`: `u = 1`, the deficit is `0`), nor `hΩ` (`m(Ω) = 0`: the value is `1`, by `0/0 = 0`). Fix: drop `hN` or leave it with a remark; keep `hΩ`, because without it the statement is only a junk value.
   In the same way `T < 1` implies `N ≠ 0`, so `hN` is redundant in `exists_crossing_le`, `lemma2_3`, `lemma2_3_bound`, `lemma2_4`, `lemma2_5`. `ht` is not used in `integral_sub_eq`. `MeasurableSet Ω` is not used in `theorem1_1`. `IsProfile.nonneg` follows from `antitone` and `eq_zero` (checked in Lean). `IsSymmRearrangement.measurable` follows from `anti`. All harmless; keep those that follow the paper.
4. **H2, `lemma2_5`** (minor). No proof is given. Add: "`ts = crossing` (it is a crossing point, uniqueness), then E3".
   `proposition1_1_refined` is not mentioned either: it is F5 with `famDeficit_single`; `proposition1_1` is F6.
5. **E2** (minor). The paper solves (6) at `t = t*` and gets `t* ≤ C₀/(1+C₀)`; the document uses (★) and gives no reason. Add: "(★) serves also for Lemma 2.5; the formula of the paper is correct, but not needed".
6. **C5 (iii)** (minor). The paper uses that `H(s) = ∫_s^1(μ₀-μ)` is concave. Add the reason for the change: `μ` can jump, so the monotone function `ψ-1` replaces `μ₀'-μ' ≥ 0`.
7. **`lemma2_4`** (minor). The paper says `t₀ ∈ (0,1)`; the file has `t₀ ∈ (0,T)`. The restriction is right (for `t₀ ≥ T`, (28) contains `0/0`), but it is not in the NOTEBOOK. Add it to the errata.

## 8. Errata
Checked against the PDF, pp. 1-21 as page images: 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 22, 24 are correct. 23 (p. 31) checked on the extracted text: correct.
- **7 is not exact.** Case 2 is printed correctly (`t₀ ≥ t*`, `s₀ ≤ s*`). Only Case 1 is wrong: it prints `t₀ > t*` and must be `t₀ < t*` (`s₀ > s*` is right). "Arguing as in the previous case" there shows that the order of the cases was changed.
- **5**: `1+2ε²/t₀` is on p. 11, not p. 10; `ζσ)` is on p. 9 and is repeated in 24.

Missing:
- a. **p. 5 and p. 19**: "`T = 1` only when `P` is a unimodular constant times a normalized reproducing kernel" is false for `P = z^N` (`T = 1`, not attained). Same cause as 9.
- b. **p. 8**, after (16): "`E_s ⊂ E_{s'}` for `s < s'`" is false: `∂_s r_s` has the sign of `h`, and `h` has mean `0` on circles. Not used.
- c. **p. 7**, the display "If `N ≥ 4`": `N²∑ C(N-2,n-4)|z|^{2(n-2)}` needs a constant (`n²/((n-2)(n-3)) = 8` at `n = 4`). As printed it is false for every fixed `C` when `N` is large (with `N|z|² = X`, the difference of the two sides grows like `X e^X`; confirmed numerically). The final bound of `|Q''|²` is correct.
- d. **p. 10**, `M'(0)`: the factor is not `(1+r₀²)^{-(N+2)}`. It is `B/(N A (1+r₀²)^{N+1})`, `A = (t-ε²)/(T-ε²)`, as in D2. Not important, since the integral is `0`.
- e. **p. 15**, end of Lemma 2.5: `C = min{c₁(T₂-T₁), …}` must be `c₁(T₂-T₁)/2`, because the bound has `1/(N+1)` and the claim `1/N`.
- f. **p. 13**, Lemma 2.4: `t₀ < T` is needed (7 above).
- g. Misprints: p. 5 `μ₀(T)` for `μ₀(t)`; p. 14, Case 2, `dt` for `ds`.

## What was checked, and how
- *Defs*: every definition against the paper; junk values at `m(Ω) ∈ {0,1}`, `P = 0`, `N = 0`, degree `> N`, empty infima, unbounded suprema; the parsing of `C (…)⁻¹` and `√(…) ^ N` in `normKernel`, `rescale` (printed with parentheses). The formulas of Sections 4, 6, 7 were compared with the extracted text of the PDF, not with the page images.
- *A, C, E, H2*: every step redone by hand, with the constants. C4: monotonicity of `ρ`, `rightMass = D(s*)`, both cases, `t* = 1`. C5: the three cases and `t* = T`. E1-E3: `(★)` and the choice of `T₁, T₂, T₃`.
- *Library names* quoted in A: the ones with a `#check` in `scratch/rv1/names.lean` exist; the other toolkit names were seen in the sources.
- *Numerics* (250 random families, `N ≤ 8`, `k ≤ 3`, and constant `u`; grid 1200 × 240): Lemma 2.4 for `σ ∈ (0.01, 0.97)`, monotonicity of `ψ`, positivity of `N·rightMass/(1-T)` (minimum 0.25), the estimate C5: no violation beyond the error of the grid. (14) fails for `N = 3, 5, 20` with ratio `2(N-1)/N`.

Not checked: the proofs of B, D, F, G, H1, I-M, on which E and H2 depend (Lemma 2.1, the isoperimetric step, uniqueness in H5, Prop. 1.1, Theorem 1.2); only their statements were read, for the interfaces. Errata 14-21 and 25.
