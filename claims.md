# From the paper to the Lean statements

Names are relative to `Halfspace.Noise` except for `NoiseChallenge` at the root. Files are relative to `lean/Noise`. A name that begins with `Half/` is in the library of the earlier paper on ties and large coefficients, copied to `lean/Half`; its names are relative to `Halfspace`.

**Verification.** The main theorems are proved in Lean with only `propext`, `Classical.choice` and `Quot.sound`. A clean build of the 276 modules took 1,437 seconds on one core. The two independent statements and their proof dependencies produced a 661,580,551-byte export. On two runs nanoda 0.4.31 checked 70,040 declarations without errors. The con-leche checker bundled with Lean 4.37.0-rc2 accepted 67,695 declarations in verified mode and matched both statements. In trusted mode it rejected the control with 3/π in place of 2/π at the first target, `NoiseChallenge.verifiedNearOne`.

Several statements of the paper have no Lean statement of the same form. The rows below identify the formal versions and the consequences used in the proof.

## Theorems

| Statement | Lean | File |
|---|---|---|
| Definitions of S_r, halfspace with a value on ties | `walsh`, `coeff`, `stab`, `threshold` | Defs |
| S_r(f) = 1 − 2 NS(f) | `stab_eq_noise`, `stab_eq_one_sub_twice`, `threshold_boolean` | KernelProbability |
| Theorem 1.1 | `noise_near_one`, with the statement `NearOneGoal` | Final, NearMain |
| Theorem 1.2 | `regular_noise`, with the statement `FullGoal` | Final, Defs |
| Theorems 1.1 and 1.2, stated again with mathlib only | `NoiseChallenge.nearOne`, `NoiseChallenge.full`; proofs `NoiseChallenge.verifiedNearOne`, `NoiseChallenge.verifiedFull`; `near_exact`, `full_exact` | FinalChallenge, FinalCheck, FinalControls |
| False with r = 1 admitted, or with 3/π for 2/π | `reject_near_one`, `reject_near_three`, `reject_full_one`, `reject_full_three` | FinalControls |
| Theorem 1.3(i) | `homogeneous_estimate` | AssembleSquare |
| Theorem 1.3(ii) | `regular_noise_compact`, second statement `NoiseChallenge.verified` | AssembleCompact, AssembleCheck |
| (1.4), input | `Half/ZMain: regular_halfspaces_3000` | |
| Optimality of the constant | not formal here; limit for majorities, cited (Gopi, Proposition 5; Liew and Schlesinger) | |

## Section 2

| Statement | Lean | File |
|---|---|---|
| (2.1) and the rules for T | `T_expand`, `T_adj`, `T_comp`, `stab_eq_kernel`, `stab_sq`, `stab_square_bound` | Kernel |
| Lemma 2.1 | `threshold_lift`, `stab_lift_le`, `threshold_shift` | KernelThreshold, KernelLift |
| (2.2) | `Half/XaThreshold: X.mean_error`, used in `chow_mean` | Rotate |
| Lemma 2.2 | `tilted_damping`, `tilted_abs_cauchy`, `sparse_cauchy`, `end_estimates` | EndDamping, EndEstimates |
| Proposition 2.3 | `stein_comparison`, `stein_corrected`; steps `stein_solution`, `stein_regularity`, `barrier_le`, `stein_curvature`, `SteinTest.third_lip`, `trapezoid_remainder`, `corrected_difference`, `stein_hermite` | Stein* |

## Section 3

| Statement | Lean | File |
|---|---|---|
| Gaussian formulas for H | `gauss_derivatives`, `gauss_convolution`, `gauss_norm` | Gauss* |
| Lemma 3.1 | `sqrt_W_close`, `direction_close`, `direction_bound`, `direction_fourth`, `disagreement` | RotateChow, RotateMoments |
| Lemma 3.2 | `conditional_replacement`; crude version `conditional_short` | ResampleBound |
| Proposition 3.3, four lines | `main_estimate`, `third_estimate`, `fourth_estimate`, `square_estimate` | AssembleFirst, AssembleCross |
| (3.2) and the fourth moments | `gauss_coefficients` | GaussCoefficients |
| (3.3) | `gauss_shift` | GaussShift |
| Γ = 0 | `cancel_fourth` | AssembleCancel |
| Proof of 1.3(ii), small thresholds | `homogeneous_compact` | AssembleHomogeneous |
| Proof of 1.3(ii), other thresholds | `affine_sign_mean`, `affine_estimate`, `large_threshold_compact` | AssembleShift, AssembleAffine |

## Section 4

| Statement | Lean | File |
|---|---|---|
| Proposition 4.1 | `near_rigid` | NearMain |
| Lemma 4.2 (i) | `end_disagreement`, `mask_bound` | EndFlip, NearWalsh |
| Lemma 4.2 (ii), (iii) | `maskDir_norm`, `maskDir_small`, `maskDir_test` | NearWalsh |
| Lemma 4.3 | `affine_chow_bound` | EndAffine |
| Lemma 4.4 | `sparse_loss`, `R4_lower`, `sparseCF_lower`, `sparse_moment` | EndLoss, EndMask |
| (4.3), (4.4), (4.5) | `head_bound`, `rest_window`, `rest_regular` | NearHead |
| Choice of H and the two bounds for a large weight | `choose_head`, `window_half`, `slope_mean`, `large_bound` | NearHead, NearMain |
| (4.6) | `small_bound` | NearMain |
| Corollary 4.5 | `peres_sharp` | NearMain |
| The sequence (4.7) | `near_one_rigidity`, `EndSeq` | NearMain, EndSpec |
| Lemma 4.6 | `EndSeq.split_bounds` | EndSplit |

## Section 5

Names relative to `Smoothing`, unless in `EndSpec`.

| Statement | Lean | File |
|---|---|---|
| The cutoff and (5.1) | `cut`, `k_mass`, `k_moment`, `tail`, `moment` | SmoothCut, SmoothMoments |
| (5.2) | `EndSeq.decomp` | EndSpec |
| Proposition 5.1, (5.3), (5.4) | `Halfspace.Noise.end_smooth`, `expansion`, `main_saving`, `main_light` | SmoothMain, SmoothBounds, SmoothSaving |
| (5.5) | `mask_bounds` | SmoothMask |
| Lemma 5.2 | `slice_bounds`, `slice_loss` | SmoothBand, SmoothSlice |
| (5.6) | `unflipped_comparison` | SmoothAverage |
| Lemma 5.3 and (5.7) | `averaged_spectrum`; steps `spec_first`, `wave_parts`, `avg_decay`, `peak_limit`, `wave_limit`, `avg_limit` | SmoothESpectrum, SmoothWing, SmoothEWave, SmoothEDecay |
| The correction for the variance | `signed_formula`, `signed_bound`, `covariance_comparison` | SmoothSigned, SmoothCovariance |
| The flipped bits | `flipped_comparison` | SmoothEFlipped |
| The Gaussian value | `gaussian_comparison`, `normalF_bound` | SmoothEGaussian |

## Section 6

| Statement | Lean | File |
|---|---|---|
| (6.1) | `Cross.res_moment` (weights 1 and a linear form, as used); `EndSeq.res_tilted` | CrossConc, EndConcentration |
| Proposition 6.1 | `Cross.cross_bound`, `end_cross` | CrossFinal |
| Lemma 6.2 | `Cross.T_cos`, `Cross.T_sin`, `Cross.modP_error`, `Cross.angW_sq` | CrossProd |
| Proposition 6.3 | `end_projections`; steps `Cross.gram_upper`, `Cross.energy_lower` | CrossProj, CrossGram |

## Section 7

Names relative to `Round`.

| Statement | Lean | File |
|---|---|---|
| Transform of x D₁ | `weighted_spectrum` | RoundSpectrum |
| A counterexample sequence forces resonance | `Inputs.resonant` | RoundSelect |
| Proposition 7.1, interval bound, tail and separation | `band`, `band_tail`, `part_tail`, `exists_sep`, `Inputs.select`; steps `peak_of_resonant`, `Peak.extract`, `Data.light`, `Data.le_one` | RoundBand, RoundNonres, RoundSelect, RoundSep, RoundPeak, RoundData |
| Proposition 7.2, moving slices for constants, absolute values and linear tests with fixed bits, exponential moments on every slice, continuous tests of linear growth and approximation as used | `WeakLat.slice_moment`, `WeakLat.slice_on`, `slice_dep`, `good_continuous`, `good_approx` | RoundLat, RoundSlices, RoundDep, RoundContinuous |
| Proposition 7.2, change of k | `WeakLat.modify`, `WeakLat.flip` | RoundModify, RoundShift |
| Summation over the slices | `Dominated.sum`, `sum_slices` | RoundDom, RoundSum |

## Section 8

Names relative to `Round`.

| Statement | Lean | File |
|---|---|---|
| Lemma 8.1 | `saw_open`, `midpoint`, `weighted_sum` | RoundSaw, RoundWeighted |
| Proposition 8.2, consequence of (8.1) for a sequence of counterexamples only. For every ε > 0, eventually 1/2 − E s(V)² plus the sum of zero, one or two squared projections is at most ε | `Data.inequality`, `Data.no_test`, `Data.one_test`, `Data.two_test`, `Data.res_limit` | RoundInequality, RoundResidual |
| Proposition 8.3 | `regular_cases`, `Data.extract`. The alternative `HalfData` is case (ii), `PairData` case (i) | RoundRegular, RoundSpec, RoundExtract |
| Proposition 8.3, even parity and small norm, consequence of (8.2) for counterexamples | `Short.stable`; steps `Short.projection`, `Short.deficit`, `Short.almost`, `Short.nz` | RoundStable, RoundShort |
| Proposition 8.3, σ² > 1/2 or odd parity, (8.3) | `long_cases` | RoundLong |
| Proposition 8.3, change of parity | `Data.shift`, `sd_shift` | RoundShift |
| Proposition 8.3, upper bounds on E s(V)² used in the contradiction | `PairForm.deficit_bound`, `Many.deficit_upper` | RoundPairData, RoundManyTie |
| Lemma 8.4 | `Half/Szarek: pair_lower`, `cond_lower` | |
| Case (i), including the summed errors in both replacements. Lean uses the eventual lower bound 1/10 for the second normalized projection | `Many.smooth_diff`, `PairForm.diff_zero`, `Dominated.negligible`, `pair_case`; steps `PairData.extract`, `PairForm.z_ref`, `PairForm.y_ref`, `PairForm.z_limit`, `PairForm.b_ne`, `PairForm.y_lower` | RoundDom, RoundManySmooth, RoundPair, RoundPairData, RoundPairRef, RoundPairFlip, RoundPairTie |
| Case (ii). Lean uses the eventual lower bound 1/20 for the normalized projection | `many_halves`; steps `Many.choose_test`, `Many.ref_zero`, `Many.parity_lower`, `Many.ties_exist`, `Many.test_lower` | RoundMany, RoundManySmooth, RoundManyTie |
| End of the proof | `end_rounding_of_cases`; `end_rounding`, `near_of_endpoint`, `full_of_near` (outside the Round namespace) | RoundSpec, Final, NearMain |

## Not formal

The continuity observation about zero on ties in Section 1.1, the accounts of earlier results and priority, the limit for majorities and the deduction of Proposition 4.1 from Shmalo’s theorems are outside this formalization. Proposition 7.2 in its full generality for compact families with a polynomial envelope and the illustrative example after Proposition 8.2 are not separate Lean statements.
