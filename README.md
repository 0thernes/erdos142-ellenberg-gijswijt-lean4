# Zero-Mathlib, Choice-Free Lean 4 Formalization of Generalized Ellenberg–Gijswijt Across All Primes and Discrete Torus Midpoint-Reducible Volume Decay

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **License:** Apache-2.0 (`Copyright (c) 2026 Alexander Stephen Donahue`)
- **Toolchain:** Lean `4.35.0` (zero Mathlib, zero external dependencies, Palomar-ready `module` layout)
- **Epistemic Status:** Unrefereed preprint & machine-checked formalization; no external DOI minted. **Erdős Problem #142 remains open.**

## Headline Results (All 6-Kernel Verified, Choice-Free)

1. **Tao's Slice-Rank Lemma (`EllenbergGijswijt.tao_slice_rank_lemma`):** Constructive finite-field Gaussian elimination over $\mathbb{F}_p$ (`Fin p`, Fermat inversion `fPow_pred_eq_one`), proving $M \le r_1 + r_2 + r_3$ for every diagonal $3$-tensor.
2. **Tricolored Sum-Free & Generalized Ellenberg–Gijswijt (`tricolored_sumfree_bound`, `ellenberg_gijswijt_linear_eq`, `ellenberg_gijswijt_3ap_bound`):** Valid for **every** prime $p$ and **every** dimension $n \in \mathbb{N}$: $M \le 3 \cdot m_p(n, \lfloor (p-1)n/3 \rfloor)$.
3. **Pure-`Nat` Rational Chernoff Engine & Unconditional All-Prime Decay (`capset_f{3,5,7,11,13}_exponential_bound`, `ellenberg_gijswijt_all_primes_uniform_decay`):**
   - $p = 3$: $|A| \le 3 \cdot 2.755105^n$ (exact integer cube inequality for all $n \in \mathbb{N}$).
   - $p = 5$: $|A| \le 3 \cdot 4.461578^n$; $p = 7$: $6.156205^n$; $p = 11$: $9.533686^n$; $p = 13$: $11.219909^n$.
   - **ALL odd primes $p \ge 3$:** $|A| \le 3 \cdot (0.976\,p)^n$ unconditionally for all $n \in \mathbb{N}$.
4. **All-Dimension Discrete Torus Midpoint-Reducible Volume Decay (`reducible_iff_capSet_f3`, `torus_coset_cap_bound`, `torus_reducible_volume_exp_decay`):** For every dimension $d \in \mathbb{N}$ and every grid resolution $m \ge 1$, every midpoint-reducible $E \subseteq (\mathbb{Z}/(3m)\mathbb{Z})^d$ obeys $|E| / (3m)^d \le 3 \cdot (2755105 / 3000000)^d < 3 \cdot 0.918369^d$.
5. **Direct Closure of Conditional Lasserre–Cap-Set Gap:** Eliminates the unformalized Ellenberg–Gijswijt hypothesis in `Lasserre3CapSetLinearBarrier.lean` (Erdős #142 Atlas Paper 21), yielding an unconditional exponential separation against $L_3^+(H_3(\mathbb{F}_3^n)) \ge 3^n/6$ for all $n \ge 34$ (and $L_2^{\mathrm{loc}+} \ge 3^{n-1}$ for all $n \ge 26$).

## Exact `#print axioms` Audit (`VerifyAxioms.lean`)

Every exported headline theorem depends strictly on `[propext, Quot.sound]` (or zero axioms)—**zero `Classical.choice`**, zero `sorryAx`, zero `native_decide`, zero custom axioms:
- `EllenbergGijswijt.fPow_pred_eq_one` — `[propext, Quot.sound]`
- `EllenbergGijswijt.tao_slice_rank_lemma` — `[propext, Quot.sound]`
- `EllenbergGijswijt.tricolored_sumfree_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.ellenberg_gijswijt_linear_eq` — `[propext, Quot.sound]`
- `EllenbergGijswijt.ellenberg_gijswijt_3ap_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.capset_f3_exponential_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.capset_f5_exponential_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.capset_f7_exponential_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.capset_f11_exponential_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.capset_f13_exponential_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.ellenberg_gijswijt_all_primes_uniform_decay` — `[propext, Quot.sound]`
- `EllenbergGijswijt.reducible_iff_capSet_f3` — `[propext, Quot.sound]`
- `EllenbergGijswijt.torus_coset_cap_bound` — `[propext, Quot.sound]`
- `EllenbergGijswijt.torus_reducible_volume_exp_decay` — `[propext, Quot.sound]`
- `EllenbergGijswijt.capF3_1_nonvacuous`, `capF3_2_nonvacuous`, `adversarial_line_not_3ap_free`, `adversarial_line_not_reducible`, `mCount_f3_exact` — zero axioms or `[propext, Quot.sound]`

## Independent Verification Commands

```powershell
lake build EllenbergGijswijt PalomarSolution VerifyAxioms
python -B scripts\verify_oracle.py
python -B scripts\tamper_test.py
python -B scripts\verify_six_kernels.py
```

## Six-Kernel Verification Receipts

- `lean 4.35.0`: PASS (0 errors, 0 warnings across proof modules)
- `leanchecker --fresh`: PASS
- `leanchecker-paranoid --fresh`: PASS
- `con-leche --verified`: PASS (`58,403` declarations)
- `con-ron --verified`: PASS (`58,403` declarations)
- `nanoda_bin`: PASS (`59,832` declarations, `0` typechecker errors)
