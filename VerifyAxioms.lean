module

public import EllenbergGijswijt
public import PalomarSolution

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`VerifyAxioms.lean` — Exhaustive `#print axioms` audit of all 4 compared
`PalomarEllenbergGijswijt.*` declarations and all 19 companion `EllenbergGijswijt.*`
declarations. Target: ZERO `sorryAx`, ZERO `native_decide`/`ofReduceBool`, ZERO custom
axioms (every declaration strictly within Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`).
-/

-- Four compared PalomarSolution declarations
#print axioms PalomarEllenbergGijswijt.target_tricolored_sumfree
#print axioms PalomarEllenbergGijswijt.target_capset_f3_exp
#print axioms PalomarEllenbergGijswijt.target_all_primes_uniform_decay
#print axioms PalomarEllenbergGijswijt.target_torus_reducible_exp_decay

-- Nineteen companion EllenbergGijswijt declarations
#print axioms EllenbergGijswijt.fPow_pred_eq_one
#print axioms EllenbergGijswijt.tao_slice_rank_lemma
#print axioms EllenbergGijswijt.tricolored_sumfree_bound
#print axioms EllenbergGijswijt.ellenberg_gijswijt_linear_eq
#print axioms EllenbergGijswijt.ellenberg_gijswijt_3ap_bound
#print axioms EllenbergGijswijt.capset_f3_exponential_bound
#print axioms EllenbergGijswijt.capset_f5_exponential_bound
#print axioms EllenbergGijswijt.capset_f7_exponential_bound
#print axioms EllenbergGijswijt.capset_f11_exponential_bound
#print axioms EllenbergGijswijt.capset_f13_exponential_bound
#print axioms EllenbergGijswijt.ellenberg_gijswijt_all_primes_uniform_decay
#print axioms EllenbergGijswijt.reducible_iff_capSet_f3
#print axioms EllenbergGijswijt.torus_coset_cap_bound
#print axioms EllenbergGijswijt.torus_reducible_volume_exp_decay
#print axioms EllenbergGijswijt.capF3_1_nonvacuous
#print axioms EllenbergGijswijt.capF3_2_nonvacuous
#print axioms EllenbergGijswijt.adversarial_line_not_3ap_free
#print axioms EllenbergGijswijt.adversarial_line_not_reducible
#print axioms EllenbergGijswijt.mCount_f3_exact
