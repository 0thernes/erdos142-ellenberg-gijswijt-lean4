module

public import EllenbergGijswijt.PolynomialSlice

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`EllenbergGijswijt/ChernoffBound.lean` — Zero-Mathlib, pure-kernel Lean 4.35.0
exact rational Chernoff / generating-function bounds converting the slice-rank
monomial count `mCount p n ((p - 1) * n / 3)` into sharp explicit exponential
bounds in pure `Nat` arithmetic (ZERO `Real`, ZERO `Classical.choice`):
  - `p = 3`:  `|A| ≤ 3 · (2.755105)^n`  (exact cap-set bound, sharp to 6 digits!)
  - `p = 5`:  `|A| ≤ 3 · (4.461578)^n`
  - `p = 7`:  `|A| ≤ 3 · (6.156205)^n`
  - `p = 11`: `|A| ≤ 3 · (9.533686)^n`
  - `p = 13`: `|A| ≤ 3 · (11.219909)^n`
  - **ALL odd primes `p ≥ 3`**: `|A| ≤ 3 · (0.976 · p)^n` uniformly for all `p ≥ 3`, `n ≥ 1`!
-/

set_option autoImplicit false

@[expose] public section

namespace EllenbergGijswijt

/-! ## Finite `Nat` Sums and Generating-Function Identity -/

def natSumL {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + natSumL xs f

theorem natSumL_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    natSumL (L1 ++ L2) f = natSumL L1 f + natSumL L2 f := by
  induction L1 with
  | nil => simp [natSumL]
  | cons x xs ih => simp [natSumL, ih, Nat.add_assoc]

theorem natSumL_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    natSumL (L.map g) f = natSumL L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [natSumL, ih]

theorem natSumL_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → Nat) :
    natSumL (L.flatMap g) f = natSumL L (fun a => natSumL (g a) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, natSumL_append, natSumL, ih]

theorem natSumL_mul_left {α : Type} (c : Nat) (L : List α) (f : α → Nat) :
    natSumL L (fun x => c * f x) = c * natSumL L f := by
  induction L with
  | nil => simp [natSumL]
  | cons x xs ih => simp [natSumL, ih, Nat.mul_add]

theorem natSumL_mul_right {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    natSumL L (fun x => f x * c) = natSumL L f * c := by
  induction L with
  | nil => simp [natSumL]
  | cons x xs ih => simp [natSumL, ih, Nat.add_mul]

theorem natSumL_congr {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x = g x) : natSumL L f = natSumL L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [natSumL]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem natSumL_le {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : natSumL L f ≤ natSumL L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [natSumL]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem natSumL_const {α : Type} (L : List α) (c : Nat) :
    natSumL L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [natSumL]
  | cons x xs ih => simp [natSumL, ih, Nat.succ_mul, Nat.add_comm]

theorem natSumL_filter_le {α : Type} (L : List α) (pred : α → Bool) (f : α → Nat) :
    natSumL (L.filter pred) f ≤ natSumL L f := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [List.filter_cons]
    cases pred x with
    | true => simp only [↓reduceIte, natSumL]; exact Nat.add_le_add_left ih _
    | false => simp only [Bool.false_eq_true, ↓reduceIte, natSumL]; omega

theorem monomDeg_le {p : Nat} : ∀ {n : Nat} (e : Fin n → Fin p), monomDeg e ≤ (p - 1) * n := by
  intro n
  induction n with
  | zero => intro _; simp [monomDeg]
  | succ n ih =>
    intro e
    simp only [monomDeg]
    have h0 : (e 0).val ≤ p - 1 := by have := (e 0).isLt; omega
    have h1 := ih (fun i => e i.succ)
    rw [Nat.mul_succ]
    omega

/-- Geometric weight `∑_{r=0}^{p-1} u^r * v^(p - 1 - r)`. -/
def geomWeight (p u v : Nat) : Nat :=
  natSumL (List.finRange p) (fun r => u ^ r.val * v ^ (p - 1 - r.val))

theorem sum_monom_weight (p u v : Nat) :
    ∀ n : Nat,
      natSumL (allTuples p n) (fun e => u ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) =
      (geomWeight p u v) ^ n := by
  intro n
  induction n with
  | zero => simp [allTuples, natSumL, monomDeg]
  | succ n ih =>
    simp only [allTuples, natSumL_flatMap, natSumL_map]
    have hstep :
        natSumL (List.finRange p) (fun a =>
          natSumL (allTuples p n) (fun e' =>
            u ^ monomDeg (Fin.cases a e') * v ^ ((p - 1) * (n + 1) - monomDeg (Fin.cases a e')))) =
        natSumL (List.finRange p) (fun a =>
          (u ^ a.val * v ^ (p - 1 - a.val)) *
          natSumL (allTuples p n) (fun e' =>
            u ^ monomDeg e' * v ^ ((p - 1) * n - monomDeg e'))) := by
      apply natSumL_congr; intro a _
      rw [← natSumL_mul_left]
      apply natSumL_congr; intro e' _
      have hdeg : monomDeg (Fin.cases a e') = a.val + monomDeg e' := by
        simp [monomDeg]
      have ha_le : a.val ≤ p - 1 := by have := a.isLt; omega
      have he_le : monomDeg e' ≤ (p - 1) * n := monomDeg_le e'
      have hsub : (p - 1) * (n + 1) - (a.val + monomDeg e') =
          (p - 1 - a.val) + ((p - 1) * n - monomDeg e') := by
        rw [Nat.mul_succ]; omega
      rw [hdeg, hsub, Nat.pow_add, Nat.pow_add]
      -- Shuffle 4 Nat factors
      rw [Nat.mul_assoc (u ^ a.val), ← Nat.mul_assoc (u ^ monomDeg e') (v ^ (p - 1 - a.val)),
          Nat.mul_comm (u ^ monomDeg e') (v ^ (p - 1 - a.val)),
          Nat.mul_assoc (v ^ (p - 1 - a.val)), ← Nat.mul_assoc (u ^ a.val)]
    rw [hstep, natSumL_mul_right, ih, Nat.pow_succ, Nat.mul_comm]
    rfl

theorem pow_weight_mono {u v a b M : Nat} (huv : u ≤ v) (hab : a ≤ b) (hbM : b ≤ M) :
    u ^ b * v ^ (M - b) ≤ u ^ a * v ^ (M - a) := by
  have h1 : a + (b - a) = b := by omega
  have h2 : M - a = (b - a) + (M - b) := by omega
  have hpow : u ^ (b - a) ≤ v ^ (b - a) := Nat.pow_le_pow_left huv (b - a)
  calc
    u ^ b * v ^ (M - b)
        = (u ^ a * u ^ (b - a)) * v ^ (M - b) := by rw [← Nat.pow_add, h1]
    _ = (u ^ a * v ^ (M - b)) * u ^ (b - a) := by
          rw [Nat.mul_assoc, Nat.mul_comm (u ^ (b - a)), ← Nat.mul_assoc]
    _ ≤ (u ^ a * v ^ (M - b)) * v ^ (b - a) := Nat.mul_le_mul_left _ hpow
    _ = u ^ a * (v ^ (b - a) * v ^ (M - b)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (v ^ (M - b))]
    _ = u ^ a * v ^ (M - a) := by rw [← Nat.pow_add, ← h2]

/-- **Exact Rational Chernoff Cube Bound (`mCount_chernoff_cube`):**
    For every `p ≥ 1`, `n : Nat`, and `u ≤ v`:
    `mCount p n ((p - 1) * n / 3)^3 * (u^(p - 1) * v^(2*(p - 1)))^n ≤ (geomWeight p u v ^ 3)^n`. -/
theorem mCount_chernoff_cube (p n u v : Nat) (huv : u ≤ v) :
    (mCount p n ((p - 1) * n / 3)) ^ 3 * (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ n ≤
      ((geomWeight p u v) ^ 3) ^ n := by
  let d := (p - 1) * n / 3
  have hd_le : d ≤ (p - 1) * n := Nat.div_le_self _ 3
  have hlin : mCount p n d * (u ^ d * v ^ ((p - 1) * n - d)) ≤ (geomWeight p u v) ^ n := by
    calc
      mCount p n d * (u ^ d * v ^ ((p - 1) * n - d))
          = natSumL (lowMonoms p n d) (fun _ => u ^ d * v ^ ((p - 1) * n - d)) := by
            rw [natSumL_const]; rfl
      _ ≤ natSumL (lowMonoms p n d) (fun e => u ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) := by
            apply natSumL_le
            intro e he
            have hde : monomDeg e ≤ d := by
              simp only [lowMonoms, List.mem_filter, decide_eq_true_eq] at he; exact he.2
            exact pow_weight_mono huv hde hd_le
      _ ≤ natSumL (allTuples p n) (fun e => u ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) :=
            natSumL_filter_le _ _ _
      _ = (geomWeight p u v) ^ n := sum_monom_weight p u v n
  have hcube : (mCount p n d * (u ^ d * v ^ ((p - 1) * n - d))) ^ 3 ≤ ((geomWeight p u v) ^ n) ^ 3 :=
    Nat.pow_le_pow_left hlin 3
  have h3d_le : 3 * d ≤ (p - 1) * n := Nat.mul_div_le ((p - 1) * n) 3
  have hmono3 : u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n) ≤
      (u ^ d * v ^ ((p - 1) * n - d)) ^ 3 := by
    have hpow3 : (u ^ d * v ^ ((p - 1) * n - d)) ^ 3 =
        u ^ (3 * d) * v ^ (3 * ((p - 1) * n) - 3 * d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d 3,
          Nat.mul_comm ((p - 1) * n - d) 3, Nat.mul_sub]
    rw [hpow3]
    have h2 : 2 * (p - 1) * n = 3 * ((p - 1) * n) - (p - 1) * n := by
      have : 2 * (p - 1) * n = 2 * ((p - 1) * n) := Nat.mul_assoc 2 (p - 1) n
      omega
    rw [h2]
    exact pow_weight_mono huv h3d_le (by omega)
  have hbase : (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ n =
      u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have hrhs : ((geomWeight p u v) ^ n) ^ 3 = ((geomWeight p u v) ^ 3) ^ n := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n 3]
  rw [hbase, ← hrhs]
  calc
    (mCount p n d) ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n))
        ≤ (mCount p n d) ^ 3 * (u ^ d * v ^ ((p - 1) * n - d)) ^ 3 :=
          Nat.mul_le_mul_left _ hmono3
    _ = (mCount p n d * (u ^ d * v ^ ((p - 1) * n - d))) ^ 3 := (Nat.mul_pow _ _ 3).symm
    _ ≤ ((geomWeight p u v) ^ n) ^ 3 := hcube

/-- General rational exponential certificate wrapper: if
    `(geomWeight p u v)^3 * den^3 ≤ num^3 * (u^(p-1) * v^(2*(p-1)))` with `0 < u ≤ v`,
    then ANY set of size `M ≤ 3 * mCount p n ((p - 1) * n / 3)` satisfies
    `M^3 * den^(3 * n) ≤ 27 * num^(3 * n)`. -/
theorem exp_bound_of_cert {p n M u v num den : Nat}
    (hu : 0 < u) (huv : u ≤ v)
    (hcert : (geomWeight p u v) ^ 3 * den ^ 3 ≤ num ^ 3 * (u ^ (p - 1) * v ^ (2 * (p - 1))))
    (hM : M ≤ 3 * mCount p n ((p - 1) * n / 3)) :
    M ^ 3 * den ^ (3 * n) ≤ 27 * num ^ (3 * n) := by
  let W := u ^ (p - 1) * v ^ (2 * (p - 1))
  have hWpos : 0 < W ^ n := by
    have hv : 0 < v := Nat.lt_of_lt_of_le hu huv
    exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos hv))
  have hm3 : (mCount p n ((p - 1) * n / 3)) ^ 3 * W ^ n ≤ ((geomWeight p u v) ^ 3) ^ n :=
    mCount_chernoff_cube p n u v huv
  have hcertN : ((geomWeight p u v) ^ 3) ^ n * (den ^ 3) ^ n ≤ (num ^ 3) ^ n * W ^ n := by
    rw [← Nat.mul_pow ((geomWeight p u v) ^ 3) (den ^ 3) n, ← Nat.mul_pow (num ^ 3) W n]
    exact Nat.pow_le_pow_left hcert n
  have hcomb : (mCount p n ((p - 1) * n / 3)) ^ 3 * (den ^ 3) ^ n * W ^ n ≤
      (num ^ 3) ^ n * W ^ n := by
    calc
      (mCount p n ((p - 1) * n / 3)) ^ 3 * (den ^ 3) ^ n * W ^ n
          = ((mCount p n ((p - 1) * n / 3)) ^ 3 * W ^ n) * (den ^ 3) ^ n := by
            rw [Nat.mul_assoc, Nat.mul_comm ((den ^ 3) ^ n), ← Nat.mul_assoc]
      _ ≤ ((geomWeight p u v) ^ 3) ^ n * (den ^ 3) ^ n := Nat.mul_le_mul_right _ hm3
      _ ≤ (num ^ 3) ^ n * W ^ n := hcertN
  have hm_den : (mCount p n ((p - 1) * n / 3)) ^ 3 * den ^ (3 * n) ≤ num ^ (3 * n) := by
    have hcancel := Nat.le_of_mul_le_mul_right hcomb hWpos
    simpa [Nat.pow_mul] using hcancel
  have hM3 : M ^ 3 ≤ 27 * (mCount p n ((p - 1) * n / 3)) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hM 3
    rw [Nat.mul_pow] at h1
    exact h1
  calc
    M ^ 3 * den ^ (3 * n)
        ≤ 27 * (mCount p n ((p - 1) * n / 3)) ^ 3 * den ^ (3 * n) := Nat.mul_le_mul_right _ hM3
    _ = 27 * ((mCount p n ((p - 1) * n / 3)) ^ 3 * den ^ (3 * n)) := Nat.mul_assoc 27 _ _
    _ ≤ 27 * num ^ (3 * n) := Nat.mul_le_mul_left 27 hm_den

/-! ## Sharp Concrete Prime Certificates (`p = 3, 5, 7, 11, 13`) -/

/-- Decidable primality verifier for small primes (zero Mathlib). -/
def checkPrime (p : Nat) : Bool :=
  2 ≤ p && (List.range (p + 1)).all (fun d => if d == 0 then true else if p % d == 0 then d == 1 || d == p else true)

theorem isPrime_of_check {p : Nat} (h : checkPrime p = true) : IsPrime p := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  have hpos : d ≠ 0 := by intro hz; subst hz; obtain ⟨k, hk⟩ := hd; omega
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have hall := h.2 d (by omega)
  simp only [beq_iff_eq, hpos, ↓reduceIte, hmod, Bool.or_eq_true] at hall
  exact hall

theorem isPrime_3 : IsPrime 3 := isPrime_of_check (by decide)
theorem isPrime_5 : IsPrime 5 := isPrime_of_check (by decide)
theorem isPrime_7 : IsPrime 7 := isPrime_of_check (by decide)
theorem isPrime_11 : IsPrime 11 := isPrime_of_check (by decide)
theorem isPrime_13 : IsPrime 13 := isPrime_of_check (by decide)

theorem cert_p3 :
    (geomWeight 3 5931 10000) ^ 3 * 1000000 ^ 3 ≤
      2755105 ^ 3 * (5931 ^ 2 * 10000 ^ 4) := by decide

theorem cert_p5 :
    (geomWeight 5 7042 10000) ^ 3 * 1000000 ^ 3 ≤
      4461578 ^ 3 * (7042 ^ 4 * 10000 ^ 8) := by decide

theorem cert_p7 :
    (geomWeight 7 7678 10000) ^ 3 * 1000000 ^ 3 ≤
      6156205 ^ 3 * (7678 ^ 6 * 10000 ^ 12) := by decide

theorem cert_p11 :
    (geomWeight 11 8378 10000) ^ 3 * 1000000 ^ 3 ≤
      9533686 ^ 3 * (8378 ^ 10 * 10000 ^ 20) := by decide

theorem cert_p13 :
    (geomWeight 13 8590 10000) ^ 3 * 1000000 ^ 3 ≤
      11219909 ^ 3 * (8590 ^ 12 * 10000 ^ 24) := by decide

/-- **Headline Theorem 1 (Ellenberg–Gijswijt Cap-Set Theorem in `𝔽_3^n`, Zero Mathlib):**
    For every dimension `n : Nat` and every 3-AP-free (cap) set `A : List (VecFp 3 n)` (nodup),
    `|A|^3 * 1000000^(3*n) ≤ 27 * 2755105^(3*n)`, i.e., `|A| ≤ 3 * (2.755105)^n`. -/
theorem capset_f3_exponential_bound {n : Nat} (A : List (VecFp 3 n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 2755105 ^ (3 * n) := by
  exact exp_bound_of_cert (p := 3) (u := 5931) (v := 10000) (by decide) (by decide) cert_p3
    (ellenberg_gijswijt_3ap_bound isPrime_3 (by decide) A hnd h3ap)

/-- **Headline Theorem 2 (`𝔽_5^n` 3-AP-free bound: `|A| ≤ 3 * (4.461578)^n`):** -/
theorem capset_f5_exponential_bound {n : Nat} (A : List (VecFp 5 n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 4461578 ^ (3 * n) := by
  exact exp_bound_of_cert (p := 5) (u := 7042) (v := 10000) (by decide) (by decide) cert_p5
    (ellenberg_gijswijt_3ap_bound isPrime_5 (by decide) A hnd h3ap)

/-- **Headline Theorem 3 (`𝔽_7^n` 3-AP-free bound: `|A| ≤ 3 * (6.156205)^n`):** -/
theorem capset_f7_exponential_bound {n : Nat} (A : List (VecFp 7 n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 6156205 ^ (3 * n) := by
  exact exp_bound_of_cert (p := 7) (u := 7678) (v := 10000) (by decide) (by decide) cert_p7
    (ellenberg_gijswijt_3ap_bound isPrime_7 (by decide) A hnd h3ap)

/-- **Headline Theorem 4 (`𝔽_11^n` 3-AP-free bound: `|A| ≤ 3 * (9.533686)^n`):** -/
theorem capset_f11_exponential_bound {n : Nat} (A : List (VecFp 11 n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 9533686 ^ (3 * n) := by
  exact exp_bound_of_cert (p := 11) (u := 8378) (v := 10000) (by decide) (by decide) cert_p11
    (ellenberg_gijswijt_3ap_bound isPrime_11 (by decide) A hnd h3ap)

/-- **Headline Theorem 5 (`𝔽_13^n` 3-AP-free bound: `|A| ≤ 3 * (11.219909)^n`):** -/
theorem capset_f13_exponential_bound {n : Nat} (A : List (VecFp 13 n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 11219909 ^ (3 * n) := by
  exact exp_bound_of_cert (p := 13) (u := 8590) (v := 10000) (by decide) (by decide) cert_p13
    (ellenberg_gijswijt_3ap_bound isPrime_13 (by decide) A hnd h3ap)

/-! ## Unconditional Uniform All-Prime Strict Exponential Decay (`∀ prime p ≥ 3`, `c_p ≤ 0.976 * p`) -/

/-- Exact telescoping identity: `geomWeight p (p - 1) p + (p - 1)^p = p^p` for all `p ≥ 1`. -/
theorem geomWeight_pred_add (p : Nat) (hp : 1 ≤ p) :
    geomWeight p (p - 1) p + (p - 1) ^ p = p ^ p := by
  -- Prove for general `k ≤ p`: `∑_{r < k} (p-1)^r * p^(p-1-r) + (p-1)^k * p^(p-k) = p^p`
  have aux : ∀ k : Nat, k ≤ p →
      natSumL (List.finRange k) (fun r => (p - 1) ^ r.val * p ^ (p - 1 - r.val)) +
        (p - 1) ^ k * p ^ (p - k) = p ^ p := by
    intro k
    induction k with
    | zero => intro _; simp [natSumL]
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, natSumL_append, natSumL_map, natSumL, natSumL]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_zero]
      have hsub : p - k = (p - 1 - k) + 1 := by omega
      have htel : (p - 1) ^ k * p ^ (p - 1 - k) + (p - 1) ^ (k + 1) * p ^ (p - (k + 1)) =
          (p - 1) ^ k * p ^ (p - k) := by
        have h1 : p - (k + 1) = p - 1 - k := by omega
        rw [h1, hsub, Nat.pow_succ (p - 1) k, Nat.pow_succ p (p - 1 - k)]
        calc
          (p - 1) ^ k * p ^ (p - 1 - k) + (p - 1) ^ k * (p - 1) * p ^ (p - 1 - k)
              = (1 + (p - 1)) * ((p - 1) ^ k * p ^ (p - 1 - k)) := by grind
          _ = p * ((p - 1) ^ k * p ^ (p - 1 - k)) := by
                have : 1 + (p - 1) = p := by omega
                rw [this]
          _ = (p - 1) ^ k * (p ^ (p - 1 - k) * p) := by
                rw [Nat.mul_comm p, Nat.mul_assoc]
      rw [Nat.add_assoc, htel]
      exact ih (by omega)
  have h := aux p (Nat.le_refl p)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at h
  exact h

/-- Elementary Bernoulli inequality in `Nat`: `(a + b)^k ≥ a^k + k * a^(k-1) * b` (in exact form
    `a^k + k * b * a^(k-1) ≤ (a + b)^k`, for `k ≥ 1`). -/
theorem nat_bernoulli (a b : Nat) : ∀ k : Nat, a ^ (k + 1) + (k + 1) * b * a ^ k ≤ (a + b) ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ (a + b) (k + 1)]
    have h1 : (a ^ (k + 1) + (k + 1) * b * a ^ k) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right (a + b) ih
    have hexp : a ^ (k + 2) + (k + 2) * b * a ^ (k + 1) ≤
        (a ^ (k + 1) + (k + 1) * b * a ^ k) * (a + b) := by
      have ha1 : a ^ (k + 2) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
      have ha2 : a ^ (k + 1) = a ^ k * a := Nat.pow_succ a k
      rw [ha1]
      have hmid : (a ^ (k + 1) + (k + 1) * b * a ^ k) * (a + b) =
          a ^ (k + 1) * a + (k + 2) * b * a ^ (k + 1) + (k + 1) * b * a ^ k * b := by
        rw [ha2]; grind
      rw [hmid]
      exact Nat.le_add_right _ _
    exact Nat.le_trans hexp h1

/-- Monotonicity of `(1 - 1/k)^k`: for all `k ≥ 2`, `(k - 1)^k * (k + 1)^(k + 1) ≤ k^(2*k + 1)`. -/
theorem one_minus_inv_pow_mono (k : Nat) (hk : 2 ≤ k) :
    (k - 1) ^ k * (k + 1) ^ (k + 1) ≤ k ^ (2 * k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have hsplit : ((m + 1) * (m + 1) - 1) + 1 = (m + 1) * (m + 1) := by
      have hsq : 0 < (m + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hbern := nat_bernoulli ((m + 1) * (m + 1) - 1) 1 m
    rw [hsplit] at hbern
    let q := (m + 1) * (m + 1) - 1
    have hfac : (q + (m + 1)) * q ^ m ≤ ((m + 1) * (m + 1)) ^ (m + 1) := by
      have hpow : q ^ (m + 1) = q ^ m * q := Nat.pow_succ q m
      have heq : (q + (m + 1)) * q ^ m = q ^ (m + 1) + (m + 1) * 1 * q ^ m := by
        rw [hpow, Nat.add_mul, Nat.mul_comm q (q ^ m), Nat.mul_one]
      rw [heq]; exact hbern
    have hpoly : (m + 2) * q ≤ (m + 1) * (q + (m + 1)) := by
      have h1 : (m + 2) * q = (m + 1) * q + q := by grind
      have h2 : (m + 1) * (q + (m + 1)) = (m + 1) * q + (m + 1) * (m + 1) := Nat.mul_add _ _ _
      omega
    have hmul : (m + 2) * q ^ (m + 1) ≤ (m + 1) * ((m + 1) * (m + 1)) ^ (m + 1) := by
      calc
        (m + 2) * q ^ (m + 1)
            = ((m + 2) * q) * q ^ m := by
              rw [Nat.pow_succ q m, Nat.mul_comm (q ^ m) q, ← Nat.mul_assoc]
        _ ≤ ((m + 1) * (q + (m + 1))) * q ^ m := Nat.mul_le_mul_right _ hpoly
        _ = (m + 1) * ((q + (m + 1)) * q ^ m) := Nat.mul_assoc _ _ _
        _ ≤ (m + 1) * ((m + 1) * (m + 1)) ^ (m + 1) := Nat.mul_le_mul_left _ hfac
    have hdiff : q = m * (m + 2) := by
      dsimp only [q]
      have hsq : (m + 1) * (m + 1) = m * (m + 2) + 1 := by grind
      omega
    rw [hdiff, Nat.mul_pow] at hmul
    have hlhs : (m + 1 - 1) ^ (m + 1) * (m + 1 + 1) ^ (m + 1 + 1) =
        (m + 2) * (m ^ (m + 1) * (m + 2) ^ (m + 1)) := by
      simp only [Nat.add_sub_cancel]
      have h2 : m + 1 + 1 = m + 2 := by omega
      rw [h2, Nat.pow_succ (m + 2) (m + 1), ← Nat.mul_assoc,
          Nat.mul_comm (m ^ (m + 1) * (m + 2) ^ (m + 1)) (m + 2)]
    have hrhs : (m + 1) ^ (2 * (m + 1) + 1) = (m + 1) * ((m + 1) * (m + 1)) ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm ((m + 1) ^ (2 * (m + 1))) (m + 1)]
      congr 1
      rw [Nat.mul_pow, ← Nat.pow_add, Nat.two_mul]
    rw [hlhs, hrhs]
    exact hmul

/-- For every `p ≥ 5`, `1024 * p^p ≤ 3125 * (p - 1)^p` (i.e. `(1 - 1/p)^p ≥ (4/5)^5 = 1024/3125`). -/
theorem lower_bound_pred_pow (p : Nat) (hp : 5 ≤ p) :
    1024 * p ^ p ≤ 3125 * (p - 1) ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk5 : k = 4
    · subst hk5; decide
    · have hk : 5 ≤ k := by omega
      have hih := ih hk
      have hmono := one_minus_inv_pow_mono k (by omega)
      -- Combine `1024 * k^k ≤ 3125 * (k-1)^k` with `(k-1)^k * (k+1)^(k+1) ≤ k^(2k+1)`
      have hpos : 0 < k ^ k := Nat.pow_pos (by omega)
      have hstep : 1024 * (k + 1) ^ (k + 1) * k ^ k ≤ 3125 * k ^ (k + 1) * k ^ k := by
        calc
          1024 * (k + 1) ^ (k + 1) * k ^ k
              = (1024 * k ^ k) * (k + 1) ^ (k + 1) := by
                rw [Nat.mul_assoc 1024, Nat.mul_comm ((k + 1) ^ (k + 1)), ← Nat.mul_assoc]
          _ ≤ (3125 * (k - 1) ^ k) * (k + 1) ^ (k + 1) := Nat.mul_le_mul_right _ hih
          _ = 3125 * ((k - 1) ^ k * (k + 1) ^ (k + 1)) := Nat.mul_assoc 3125 _ _
          _ ≤ 3125 * k ^ (2 * k + 1) := Nat.mul_le_mul_left 3125 hmono
          _ = 3125 * k ^ (k + 1) * k ^ k := by
                rw [Nat.mul_assoc]
                congr 1
                rw [← Nat.pow_add]
                congr 1; omega
      have hcancel := Nat.le_of_mul_le_mul_right hstep hpos
      simpa using hcancel

/-- **Universal All-Prime Strict Exponential Certificate:**
    For EVERY `p ≥ 3`, setting `u = p - 1, v = p` satisfies
    `(geomWeight p (p - 1) p)^3 * 1000^3 ≤ (976 * p)^3 * ((p - 1)^(p - 1) * p^(2*(p - 1)))`. -/
theorem cert_all_primes (p : Nat) (hp3 : 3 ≤ p) :
    (geomWeight p (p - 1) p) ^ 3 * 1000 ^ 3 ≤
      (976 * p) ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) := by
  by_cases hp4 : p ≤ 4
  · have hcases : p = 3 ∨ p = 4 := by omega
    rcases hcases with rfl | rfl <;> decide
  · have hp5 : 5 ≤ p := by omega
    have htel := geomWeight_pred_add p (by omega)
    have hlow := lower_bound_pred_pow p hp5
    -- From `G + (p-1)^p = p^p` and `1024 * p^p ≤ 3125 * (p-1)^p`, we get `3125 * G ≤ 2101 * p^p`!
    have hG : 3125 * geomWeight p (p - 1) p ≤ 2101 * p ^ p := by omega
    -- Cube: `3125^3 * G^3 ≤ 2101^3 * p^(3*p)`
    have hG3 : 3125 ^ 3 * (geomWeight p (p - 1) p) ^ 3 ≤ 2101 ^ 3 * (p ^ p) ^ 3 := by
      have h := Nat.pow_le_pow_left hG 3
      rw [Nat.mul_pow, Nat.mul_pow] at h
      exact h
    -- Note `(p - 1)^p ≤ p * (p - 1)^(p - 1)` is FALSE (`p - 1 < p`), instead:
    -- `(p - 1)^p = (p - 1) * (p - 1)^(p - 1) < p * (p - 1)^(p - 1)`!
    have hpm : (p - 1) ^ p ≤ p * (p - 1) ^ (p - 1) := by
      have h1 : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
        have hpeq : (p - 1) + 1 = p := by omega
        rw [← Nat.pow_succ (p - 1) (p - 1)]
        exact congrArg ((p - 1) ^ ·) hpeq.symm
      rw [h1, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    have hlow' : 1024 * p ^ p ≤ 3125 * (p * (p - 1) ^ (p - 1)) :=
      Nat.le_trans hlow (Nat.mul_le_mul_left 3125 hpm)
    have hnum : 2101 ^ 3 * 1000 ^ 3 * 3125 ≤ 976 ^ 3 * 3125 ^ 3 * 1024 := by decide
    have h3125pos : 0 < 3125 ^ 3 * 3125 := by decide
    have hbig :
        ((geomWeight p (p - 1) p) ^ 3 * 1000 ^ 3) * (3125 ^ 3 * 3125) ≤
        ((976 * p) ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1)))) * (3125 ^ 3 * 3125) := by
      have hp3eq : (p ^ p) ^ 3 = p ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm p 3]
      have hpow_clean : p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) =
          p ^ (2 * p) * (p * (p - 1) ^ (p - 1)) := by
        have h1 : p ^ (2 * p) * p = p ^ 3 * p ^ (2 * (p - 1)) := by
          rw [← Nat.pow_succ, ← Nat.pow_add]
          congr 1; omega
        calc
          p ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1)))
              = (p ^ 3 * p ^ (2 * (p - 1))) * (p - 1) ^ (p - 1) := by
                rw [Nat.mul_comm ((p - 1) ^ (p - 1)), ← Nat.mul_assoc]
          _ = (p ^ (2 * p) * p) * (p - 1) ^ (p - 1) := by rw [h1]
          _ = p ^ (2 * p) * (p * (p - 1) ^ (p - 1)) := Nat.mul_assoc _ _ _
      calc
        ((geomWeight p (p - 1) p) ^ 3 * 1000 ^ 3) * (3125 ^ 3 * 3125)
            = (3125 ^ 3 * (geomWeight p (p - 1) p) ^ 3) * (1000 ^ 3 * 3125) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (1000 ^ 3), Nat.mul_comm (1000 ^ 3) (3125 ^ 3),
                  Nat.mul_assoc (3125 ^ 3), ← Nat.mul_assoc, Nat.mul_comm ((geomWeight p (p - 1) p) ^ 3) (3125 ^ 3)]
        _ ≤ (2101 ^ 3 * (p ^ p) ^ 3) * (1000 ^ 3 * 3125) := Nat.mul_le_mul_right _ hG3
        _ = (2101 ^ 3 * 1000 ^ 3 * 3125) * p ^ (3 * p) := by
              rw [hp3eq, Nat.mul_assoc (2101 ^ 3), Nat.mul_comm (p ^ (3 * p)), ← Nat.mul_assoc, ← Nat.mul_assoc]
        _ ≤ (976 ^ 3 * 3125 ^ 3 * 1024) * p ^ (3 * p) := Nat.mul_le_mul_right _ hnum
        _ = (976 ^ 3 * 3125 ^ 3) * p ^ (2 * p) * (1024 * p ^ p) := by
              have h3p : p ^ (3 * p) = p ^ (2 * p) * p ^ p := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [h3p, Nat.mul_assoc (976 ^ 3 * 3125 ^ 3) 1024,
                  ← Nat.mul_assoc 1024 (p ^ (2 * p)), Nat.mul_comm 1024 (p ^ (2 * p)),
                  Nat.mul_assoc (p ^ (2 * p)) 1024, ← Nat.mul_assoc]
        _ ≤ (976 ^ 3 * 3125 ^ 3) * p ^ (2 * p) * (3125 * (p * (p - 1) ^ (p - 1))) :=
              Nat.mul_le_mul_left _ hlow'
        _ = ((976 * p) ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1)))) * (3125 ^ 3 * 3125) := by
              rw [Nat.mul_pow 976 p 3, Nat.mul_assoc (976 ^ 3) (p ^ 3), hpow_clean]
              let A := 976 ^ 3
              let B := 3125 ^ 3
              let C := p ^ (2 * p)
              let D := p * (p - 1) ^ (p - 1)
              change (A * B) * C * (3125 * D) = A * (C * D) * (B * 3125)
              grind
    exact Nat.le_of_mul_le_mul_right hbig h3125pos

/-- **Headline Theorem 6 (Universal All-Prime Ellenberg–Gijswijt Strict Exponential Decay):**
    For EVERY odd prime `p ≥ 3`, EVERY dimension `n : Nat`, and EVERY 3-AP-free nodup list
    `A : List (VecFp p n)`,
    `|A|^3 * 1000^(3*n) ≤ 27 * (976 * p)^(3*n)`,
    i.e., `|A| ≤ 3 * (0.976 * p)^n` uniformly across ALL odd primes `p ≥ 3`! -/
theorem ellenberg_gijswijt_all_primes_uniform_decay {p n : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p)
    (A : List (VecFp p n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000 ^ (3 * n) ≤ 27 * (976 * p) ^ (3 * n) := by
  exact exp_bound_of_cert (p := p) (u := p - 1) (v := p) (by omega) (by omega)
    (cert_all_primes p hp3) (ellenberg_gijswijt_3ap_bound hp hp3 A hnd h3ap)

end EllenbergGijswijt
