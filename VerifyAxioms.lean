module

public import EllenbergGijswijt

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`VerifyAxioms.lean` — Exhaustive `#print axioms` audit of every headline theorem
in `EllenbergGijswijt`. Target: ZERO `sorryAx`, ZERO `native_decide`/`_native`,
ZERO custom axioms, and **ZERO `Classical.choice`** (strictly `⊆ [propext, Quot.sound]`!).
-/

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
