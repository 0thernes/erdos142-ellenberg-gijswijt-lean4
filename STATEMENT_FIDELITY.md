# Statement Fidelity Audit (`01_Ellenberg_Gijswijt_AllPrimes_Lean4`)

Every headline theorem is checked against standard mathematical intent to rule out formalization loopholes (vacuous hypotheses, empty-set trivialities, `Nat` truncation artifacts, or hidden `sorry`/`axiom` stubs):

1. **Non-vacuous `IsPrime p`:** Defined as `2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p` (verified constructively for `p = 3, 5, 7, 11, 13`).
2. **Exact duplicate-free cardinality:** Subsets are represented as `A : List (VecFp p n)` with explicit hypothesis `hnd : A.Nodup`, ensuring `A.length` is the exact set cardinality.
3. **Exact non-degenerate 3-AP condition:** `∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z` forbids every non-trivial three-term arithmetic progression in $\mathbb{F}_p^n$ (equivalently $x, y, z$ not all equal).
4. **Non-vacuity & adversarial witness theorems (`NonVacuity.lean`):**
   - `capF3_1_nonvacuous` & `capF3_2_nonvacuous` exhibit concrete maximal cap sets of sizes $2$ in $\mathbb{F}_3^1$ and $4$ in $\mathbb{F}_3^2$.
   - `adversarial_line_not_3ap_free` & `adversarial_line_not_reducible` prove that a full affine line in $\mathbb{F}_3^1$ is **rejected** by both predicates.
   - `mCount_f3_exact` verifies `mCount 3 1 0 = 1`, `mCount 3 2 1 = 3`, `mCount 3 3 2 = 10`, `mCount 3 4 2 = 15`.
5. **Exact cube inequality without `Nat` division truncation:** All exponential bounds are stated in cleared-denominator multiplicative form `A.length ^ 3 * den ^ (3 * n) ≤ 27 * num ^ (3 * n)`, which is algebraically equivalent over $\mathbb{R}_{\ge 0}$ to $|A| \le 3 \cdot (\mathrm{num}/\mathrm{den})^n$ with zero rounding ambiguity.
6. **Palomar Challenge Parity:** `PalomarSolution.lean` matches every signature in `PalomarChallenge.lean` verbatim (`comparator.json`).
