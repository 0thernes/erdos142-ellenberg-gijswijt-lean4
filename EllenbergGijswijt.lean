module

public import EllenbergGijswijt.PrimeField
public import EllenbergGijswijt.SliceRank
public import EllenbergGijswijt.PolynomialSlice
public import EllenbergGijswijt.ChernoffBound
public import EllenbergGijswijt.TorusVolumeDecay
public import EllenbergGijswijt.NonVacuity

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`EllenbergGijswijt.lean` — Top-level umbrella module for the first zero-Mathlib,
pure-kernel Lean 4.35.0 formalization of:
  1. Tao's Slice-Rank Lemma over arbitrary prime fields `𝔽_p` (`tao_slice_rank_lemma`)
  2. Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans Tri-Colored Sum-Free Bound (`tricolored_sumfree_bound`)
  3. Ellenberg–Gijswijt (2017, *Annals of Math.*, Thm 4) for ALL primes `p` and ALL `n` (`ellenberg_gijswijt_linear_eq`, `ellenberg_gijswijt_3ap_bound`)
  4. Sharp rational exponential bounds for `p = 3` (`2.755105^n`), `p = 5, 7, 11, 13`, and uniform strict exponential decay `≤ 3 · (0.976 · p)^n` for ALL odd primes `p ≥ 3`
  5. All-dimension exponential decay of discrete torus midpoint-reducible volume `v_d ≤ 3 · (2755105 / 3000000)^d` (`torus_reducible_volume_exp_decay`)
-/
