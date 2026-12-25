# Blueprint of MR4895872
Paper: M. Á. García-Ferrero, J. Ortega-Cerdà, *Stability of the concentration inequality on polynomials*, CMP 406 (2025) 112. The PDF is authoritative. Statements: the Lean files of `ConcStab/`. Each document gives the proofs, and in "Implementation notes" what is different in the Lean proofs. `ChordalDiscs`, below `Basic`, has the facts on the chordal measure and the discs.

| Doc | Lean files | Paper | Needs |
|---|---|---|---|
| A | `Basic` | Sect. 1, 2 | - |
| B | `Isoperimetry` | Lemma 2.2, (26) | A, C, `Monotonicity/` |
| C | `Profile` | Lemmas 2.2-2.4, Theorem 1.2 (key estimate) | - |
| D | `HarmonicEstimates`, `RadialTaylor`, `LevelSetBound` | Lemma 2.1 | A |
| E | `Concentration` | Lemmas 2.3, 2.5, 3.1, Theorem 1.1 | A-D |
| F | `Asymmetry` | Prop. 1.1 | A, E |
| G | `Entropy` | Theorem 1.2 | A, B, C, E |
| H | `Rigidity`, `Main` | Lemma 2.3 (uniqueness), main results | all above |
| I | `Fock/*` | Sect. 4 | A, C, E-H |
| J | `Sharpness` | Sect. 5 | A, E, H |
| K | `PolySpaceInner`, `Operators` | Sect. 6 | A, E-G |
| L | `Riesz/*` | Theorem 7.1 | - |
| M | `Localization` | Sect. 7 | A, E, K, L |

All results are proved for families `P_1,…,P_k`, `∑‖P_j‖² = 1`; one polynomial is `k = 1` and Section 6 is the general case. No hypothesis is taken from the literature. Not formalized: the remark that Theorems 6.1 and 6.2 give the analogues for operators in the Fock space.
