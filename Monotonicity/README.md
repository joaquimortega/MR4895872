# Files of another project

These files are copied, without changes, from the formalization of A. Kulikov, F. Nicola, J. Ortega-Cerdà, P. Tilli, *A monotonicity theorem for subharmonic functions on manifolds*, Adv. Math. 479 (2025), 110423
(repository `joaquimortega/MR4929479`, commit `d5270f73`, Apache-2.0). Only the part needed for the sphere is here: the isoperimetric inequality of the sphere and the comparison theorem for the distribution function of a
function with `Δu ≥ -c`. They are used in the proof of Lemma 2.2.

The only change: in `Geometry/Morse.lean` the word `private` is removed from `regularSet`, `levelGrad`, `regularSet_subset`, `isOpen_regularSet`, `continuousOn_norm_mgradient`, `measurableSet_regularSet_inter_preimage`,
`lintegral_comp_mul_sq_enorm_mgradient`, `ae_levelGrad_le_of_lt` and `hasSmoothBoundary_superlevel`; `ConcStab/Rigidity/` uses them (Lemma 2.3, uniqueness).
