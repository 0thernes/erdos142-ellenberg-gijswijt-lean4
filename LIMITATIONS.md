# Limitations (`01_Ellenberg_Gijswijt_AllPrimes_Lean4`)

1. **Finite-field and discrete-torus scope only:** Proving exponential decay for cap sets in $\mathbb{F}_p^n$ and midpoint-reducible sets in $(\mathbb{Z}/(3m)\mathbb{Z})^d$ does **not** resolve the integer problem $r_k(N)$ (Erdős Problem #142 remains open).
2. **Prime moduli vs. prime powers:** Our constructive field `Fp p := Fin p` covers every prime $p$. General prime-power finite fields $\mathbb{F}_{p^r}$ ($r \ge 2$) are outside the scope of this zero-Mathlib package.
3. **Continuous torus limit:** `torus_reducible_volume_exp_decay` proves the exact uniform bound on every discrete grid $(\mathbb{Z}/(3m)\mathbb{Z})^d$ for all $m \ge 1$. Passing from arbitrary $m \ge 1$ to continuous Lebesgue measure on $(\mathbb{R}/\mathbb{Z})^d$ requires measure theory (not formalized in this zero-Mathlib package).
4. **Uniform constant `0.976`:** The uniform all-prime constant `0.976` proves strict exponential decay for every odd prime $p \ge 3$ with a clean closed-form certificate; sharper asymptotic constants ($c_p / p \to 0.8414\dots$ as $p \to \infty$) are certified individually for $p \in \{3, 5, 7, 11, 13\}$ down to six decimal digits.
5. **Publication status:** Unrefereed preprint and software archive (Zenodo Concept DOI `10.5281/zenodo.25246028`, v1.0.1 Version DOI `10.5281/zenodo.25246029`; no peer-reviewed journal DOI).
