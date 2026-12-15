# Claims Registry (`01_Ellenberg_Gijswijt_AllPrimes_Lean4`)

| Claim ID | Statement | Status | Evidence Artifact |
|---|---|---|---|
| `P1-C1` | Constructive Fermat inversion (`fPow_pred_eq_one`) & Tao's slice-rank lemma (`tao_slice_rank_lemma`) over all prime fields $\mathbb{F}_p$ | Machine-checked (6 kernels, choice-free) | `EllenbergGijswijt/PrimeField.lean`, `SliceRank.lean`, `VerifyAxioms.lean` |
| `P1-C2` | Tricolored sum-free bound & generalized Ellenberg–Gijswijt ($3$-APs and general $\alpha x+\beta y+\gamma z = 0$) for all primes $p$ and all $n \in \mathbb{N}$ | Machine-checked (6 kernels, choice-free) | `EllenbergGijswijt/PolynomialSlice.lean`, `PalomarSolution.lean` |
| `P1-C3` | Sharp 6-digit Chernoff rational certificates for $p \in \{3,5,7,11,13\}$ (`2.755105` for $p=3$) and unconditional uniform decay $|A| \le 3(0.976p)^n$ for all odd primes $p \ge 3$ | Machine-checked (6 kernels, choice-free) + Python oracle | `EllenbergGijswijt/ChernoffBound.lean`, `scripts/verify_oracle.py` |
| `P1-C4` | Equivalence of midpoint-reducibility and cap sets on $(\mathbb{Z}/3\mathbb{Z})^d$ and exponential volume decay $|E|/(3m)^d \le 3 \cdot (2755105/3000000)^d$ on $(\mathbb{Z}/(3m)\mathbb{Z})^d$ for all $d \in \mathbb{N}, m \ge 1$ | Machine-checked (6 kernels, choice-free) + 512-subset differential oracle | `EllenbergGijswijt/TorusVolumeDecay.lean`, `scripts/verify_oracle.py` |
| `P1-C5` | Eliminates conditional Ellenberg–Gijswijt hypothesis in `Lasserre3CapSetLinearBarrier.lean:L23-32`, yielding unconditional separation for $L_3^+$ ($\forall n \ge 34$) and $L_2^{\mathrm{loc}+}$ ($\forall n \ge 26$) | Derived exact arithmetic + Lean `capset_f3_exponential_bound` | `paper/main.tex`, Pillar 4 `audit_results.json` |
| `P1-OPEN` | Erdős Problem #142 asymptotic for $r_k(N)$ | **OPEN** | Not claimed solved. |
