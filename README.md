# Zero-Mathlib Lean 4 Formalization of Generalized Ellenberg–Gijswijt Across All Primes and Discrete Torus Midpoint-Reducible Volume Decay

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **License:** Apache-2.0 (`Copyright (c) 2026 Alexander Stephen Donahue`)
- **Toolchain:** Lean `4.35.0` (zero Mathlib, zero external dependencies, Palomar-ready `module` layout)
- **Archival Provenance:**
  - Zenodo software + unrefereed preprint archive: Concept DOI [`10.5281/zenodo.25246028`](https://doi.org/10.5281/zenodo.25246028) (v1.0.1 Version DOI [`10.5281/zenodo.25246029`](https://doi.org/10.5281/zenodo.25246029), archiving the GitHub release bundle containing Lean source code, scripts, and unrefereed PDF/LaTeX preprint).
  - Software Heritage snapshot: `swh:1:snp:843756305bf5544cf1c8dbd4c73f4b6ad67b8a5b`
  - OpenAIRE Research Graph: `od______2659::bd01b027d56c7a45a658739c16383cbc`
- **Epistemic Status:** Unrefereed preprint and machine-checked Lean 4 formalization (no peer-reviewed journal DOI). **Erdős Problem #142 remains open.**

## Headline Results

1. **Tao's Slice-Rank Lemma (`EllenbergGijswijt.tao_slice_rank_lemma`):** Constructive finite-field Gaussian elimination over $\mathbb{F}_p$ (`Fin p`, Fermat inversion `fPow_pred_eq_one`), proving $M \le r_1 + r_2 + r_3$ for every diagonal $3$-tensor over any prime field $\mathbb{F}_p$ ($p \ge 2$).
2. **Tricolored Sum-Free Bound (`PalomarEllenbergGijswijt.target_tricolored_sumfree`, `EllenbergGijswijt.tricolored_sumfree_bound`):** Valid for **every** prime $p \ge 2$ (including $p = 2$) and **every** dimension $n \in \mathbb{N}$: $M \le 3 \cdot m_p(n, \lfloor (p-1)n/3 \rfloor)$.
   - *Characteristic-two clarification:* Over $\mathbb{F}_2$, the standard $3$-AP equation $x + y = 2z$ collapses to $x = y$, so forbidding three-term progressions with three distinct points imposes no restriction and allows all $2^n$ points. Accordingly, the compared cap-set exponential decay theorems below explicitly require **odd primes $p \ge 3$**, while the companion linear-equation theorem `EllenbergGijswijt.ellenberg_gijswijt_linear_eq` requires nonzero coefficients $a, b, c \in \mathbb{F}_p^\times$ with $a + b + c \equiv 0 \pmod p$ (which has no solution for $p = 2$).
3. **Pure-`Nat` Rational Chernoff Engine & Unconditional Odd-Prime Cap-Set Decay (`PalomarEllenbergGijswijt.target_capset_f3_exp`, `PalomarEllenbergGijswijt.target_all_primes_uniform_decay`, `EllenbergGijswijt.capset_f{3,5,7,11,13}_exponential_bound`):**
   - $p = 3$: $|A| \le 3 \cdot 2.755105^n$ (exact integer cube inequality for all $n \in \mathbb{N}$).
   - $p = 5$: $|A| \le 3 \cdot 4.461578^n$; $p = 7$: $6.156205^n$; $p = 11$: $9.533686^n$; $p = 13$: $11.219909^n$.
   - **Every odd prime $p \ge 3$:** $|A| \le 3 \cdot (0.976\,p)^n$ unconditionally for all $n \in \mathbb{N}$.
4. **All-Dimension Discrete Torus Midpoint-Reducible Volume Decay (`PalomarEllenbergGijswijt.target_torus_reducible_exp_decay`, `EllenbergGijswijt.reducible_iff_capSet_f3`, `torus_coset_cap_bound`, `torus_reducible_volume_exp_decay`):** For every dimension $d \in \mathbb{N}$ and every grid resolution $m \ge 1$, every midpoint-reducible $E \subseteq (\mathbb{Z}/(3m)\mathbb{Z})^d$ obeys $|E| / (3m)^d \le 3 \cdot (2755105 / 3000000)^d < 3 \cdot 0.918369^d$.
5. **Direct Closure of Conditional Lasserre–Cap-Set Gap:** Eliminates the unformalized Ellenberg–Gijswijt hypothesis in `Lasserre3CapSetLinearBarrier.lean` (Erdős #142 Atlas Paper 21), yielding an unconditional exponential separation against $L_3^+(H_3(\mathbb{F}_3^n)) \ge 3^n/6$ for all $n \ge 34$ (and $L_2^{\mathrm{loc}+} \ge 3^{n-1}$ for all $n \ge 26$).

## Exact `#print axioms` Audit (`VerifyAxioms.lean`) vs. Comparator Allowlist

- **Comparator allowlist (`comparator.json` `permitted_axioms`):** `["propext", "Classical.choice", "Quot.sound"]`.
- **Exact `#print axioms` output of the four compared `PalomarSolution` declarations** (verified live via `lake env lean VerifyAxioms.lean` — zero `sorryAx`, zero `native_decide`/`ofReduceBool`, zero custom axioms):
  - `PalomarEllenbergGijswijt.target_tricolored_sumfree` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarEllenbergGijswijt.target_capset_f3_exp` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarEllenbergGijswijt.target_all_primes_uniform_decay` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarEllenbergGijswijt.target_torus_reducible_exp_decay` — `[propext, Classical.choice, Quot.sound]`
- **Exact `#print axioms` output of the 19 companion `EllenbergGijswijt.*` declarations:**
  - The 14 main theorems (`fPow_pred_eq_one`, `tao_slice_rank_lemma`, `tricolored_sumfree_bound`, `ellenberg_gijswijt_linear_eq`, `ellenberg_gijswijt_3ap_bound`, `capset_f{3,5,7,11,13}_exponential_bound`, `ellenberg_gijswijt_all_primes_uniform_decay`, `reducible_iff_capSet_f3`, `torus_coset_cap_bound`, `torus_reducible_volume_exp_decay`) and `adversarial_line_not_reducible` each depend on `[propext, Classical.choice, Quot.sound]` (due to standard Lean library/tactic lemmas invoking `Classical.choice`; they are **not** claimed choice-free).
  - Four small finite sanity checks do not invoke `Classical.choice`: `capF3_1_nonvacuous` (`[propext]`), `mCount_f3_exact` (`[propext]`), `capF3_2_nonvacuous` (`[propext, Quot.sound]`), and `adversarial_line_not_3ap_free` (`[propext, Quot.sound]`).

## Independent Verification Commands

```powershell
lake build EllenbergGijswijt PalomarSolution VerifyAxioms
lake env lean VerifyAxioms.lean
python -B scripts\verify_oracle.py
python -B scripts\tamper_test.py
python -B scripts\verify_six_kernels.py
```

## Verification Receipts (Local Tool Modes & Separate Palomar Run)

**Local checker suite (6 runs across 4 distinct typechecker implementations):**
- *Lean 4.35.0 C++ kernel (3 runs sharing Lean's kernel implementation):*
  - `lean 4.35.0` (`lake build`): PASS (0 errors, 0 warnings across proof modules)
  - `leanchecker --fresh`: PASS
  - `leanchecker-paranoid --fresh`: PASS
- *Independent external typecheckers (3 distinct implementations):*
  - `con-leche --verified`: PASS (`58,403` declarations)
  - `con-ron --verified`: PASS (`58,403` declarations)
  - `nanoda_bin`: PASS (`59,832` declarations, `0` typechecker errors)

**Palomar sandboxed verification (separate Linux `bwrap` run via `PalomarRegistry/PalomarSubmission`):**
- Replays `lake comparator` against zero-import `PalomarChallenge.lean` and records independent acceptance by Lean's kernel, `con-ron --verified`, and `nanoda_bin`.
