module

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`EllenbergGijswijt/PrimeField.lean` — Zero-Mathlib, pure-kernel Lean 4.35.0
prime-field arithmetic `Fp p = Fin p`, Euclid's lemma via constructive Bézout
induction, Fermat's Little Theorem (`fPow_pred_eq_one`), and field inverses
`fInv` with ZERO `Classical.choice`.
-/

set_option autoImplicit false

@[expose] public section

namespace EllenbergGijswijt

/-- Textbook primality predicate on `Nat` (zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Elements of the prime field `𝔽_p` represented as `Fin p`. -/
abbrev Fp (p : Nat) := Fin p

section Arithmetic

variable {p : Nat}

def fZero (hp : 0 < p) : Fp p := ⟨0, hp⟩
def fOne (hp : 1 < p) : Fp p := ⟨1, hp⟩

def fAdd (a b : Fp p) : Fp p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fNeg (a : Fp p) : Fp p :=
  ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fSub (a b : Fp p) : Fp p := fAdd a (fNeg b)

def fMul (a b : Fp p) : Fp p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fPow (hp : 1 < p) (a : Fp p) : Nat → Fp p
  | 0 => fOne hp
  | n + 1 => fMul a (fPow hp a n)

theorem fAdd_comm (a b : Fp p) : fAdd a b = fAdd b a := by
  apply Fin.ext; simp [fAdd, Nat.add_comm]

theorem fAdd_assoc (a b c : Fp p) : fAdd (fAdd a b) c = fAdd a (fAdd b c) := by
  apply Fin.ext
  change ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fAdd_zero (hp : 0 < p) (a : Fp p) : fAdd a (fZero hp) = a := by
  apply Fin.ext; simp [fAdd, fZero, Nat.mod_eq_of_lt a.isLt]

theorem fZero_add (hp : 0 < p) (a : Fp p) : fAdd (fZero hp) a = a := by
  rw [fAdd_comm, fAdd_zero]

theorem fAdd_neg (hp : 0 < p) (a : Fp p) : fAdd a (fNeg a) = fZero hp := by
  apply Fin.ext
  change (a.val + (p - a.val) % p) % p = 0
  rw [Nat.add_mod_mod]
  have h : a.val + (p - a.val) = p := Nat.add_sub_of_le (Nat.le_of_lt a.isLt)
  rw [h, Nat.mod_self]

theorem fNeg_add (hp : 0 < p) (a : Fp p) : fAdd (fNeg a) a = fZero hp := by
  rw [fAdd_comm, fAdd_neg]

theorem fSub_self (hp : 0 < p) (a : Fp p) : fSub a a = fZero hp := fAdd_neg hp a

theorem fSub_add_cancel (hp : 0 < p) (a b : Fp p) : fAdd (fSub a b) b = a := by
  unfold fSub
  rw [fAdd_assoc, fNeg_add hp b, fAdd_zero hp]

theorem fAdd_sub_cancel (hp : 0 < p) (a b : Fp p) : fSub (fAdd a b) b = a := by
  unfold fSub
  rw [fAdd_assoc, fAdd_neg hp b, fAdd_zero hp]

theorem fAdd_left_cancel (hp : 0 < p) {a b c : Fp p} (h : fAdd a b = fAdd a c) : b = c := by
  have h1 : fAdd (fNeg a) (fAdd a b) = fAdd (fNeg a) (fAdd a c) := congrArg (fAdd (fNeg a)) h
  rw [← fAdd_assoc, ← fAdd_assoc, fNeg_add hp a, fZero_add hp, fZero_add hp] at h1
  exact h1

theorem fSub_eq_zero_iff (hp : 0 < p) (a b : Fp p) : fSub a b = fZero hp ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => fAdd x b) h
    rw [fSub_add_cancel hp, fZero_add hp] at h1
    exact h1
  · intro h; subst h; exact fSub_self hp a

theorem fMul_comm (a b : Fp p) : fMul a b = fMul b a := by
  apply Fin.ext; simp [fMul, Nat.mul_comm]

theorem fMul_assoc (a b c : Fp p) : fMul (fMul a b) c = fMul a (fMul b c) := by
  apply Fin.ext
  change ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fMul_one (hp : 1 < p) (a : Fp p) : fMul a (fOne hp) = a := by
  apply Fin.ext; simp [fMul, fOne, Nat.mod_eq_of_lt a.isLt]

theorem fOne_mul (hp : 1 < p) (a : Fp p) : fMul (fOne hp) a = a := by
  rw [fMul_comm, fMul_one]

theorem fMul_zero (hp : 0 < p) (a : Fp p) : fMul a (fZero hp) = fZero hp := by
  apply Fin.ext; simp [fMul, fZero]

theorem fZero_mul (hp : 0 < p) (a : Fp p) : fMul (fZero hp) a = fZero hp := by
  rw [fMul_comm, fMul_zero]

theorem fMul_add (a b c : Fp p) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := by
  apply Fin.ext
  change (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]

theorem fAdd_mul (a b c : Fp p) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fMul_add, fMul_comm c a, fMul_comm c b]

theorem fMul_neg (hp : 0 < p) (a b : Fp p) : fMul a (fNeg b) = fNeg (fMul a b) := by
  apply fAdd_left_cancel hp (a := fMul a b)
  rw [← fMul_add, fAdd_neg hp b, fMul_zero hp, fAdd_neg hp]

theorem fNeg_mul (hp : 0 < p) (a b : Fp p) : fMul (fNeg a) b = fNeg (fMul a b) := by
  rw [fMul_comm, fMul_neg hp, fMul_comm]

theorem fMul_sub (hp : 0 < p) (a b c : Fp p) :
    fMul a (fSub b c) = fSub (fMul a b) (fMul a c) := by
  unfold fSub; rw [fMul_add, fMul_neg hp]

theorem fSub_mul (hp : 0 < p) (a b c : Fp p) :
    fMul (fSub a b) c = fSub (fMul a c) (fMul b c) := by
  unfold fSub; rw [fAdd_mul, fNeg_mul hp]

theorem fNeg_zero (hp : 0 < p) : fNeg (fZero hp) = fZero hp := by
  apply Fin.ext; simp [fNeg, fZero]

theorem fNeg_add_dist (hp : 0 < p) (a b : Fp p) :
    fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  apply fAdd_left_cancel hp (a := fAdd a b)
  rw [fAdd_neg hp]
  symm
  calc
    fAdd (fAdd a b) (fAdd (fNeg a) (fNeg b))
        = fAdd (fAdd a (fNeg a)) (fAdd b (fNeg b)) := by
          rw [fAdd_assoc, ← fAdd_assoc b (fNeg a), fAdd_comm b (fNeg a),
              fAdd_assoc (fNeg a) b, ← fAdd_assoc a (fNeg a)]
    _ = fAdd (fZero hp) (fZero hp) := by rw [fAdd_neg hp, fAdd_neg hp]
    _ = fZero hp := fAdd_zero hp _

theorem fPow_zero (hp : 1 < p) (a : Fp p) : fPow hp a 0 = fOne hp := rfl

theorem fPow_succ (hp : 1 < p) (a : Fp p) (n : Nat) :
    fPow hp a (n + 1) = fMul a (fPow hp a n) := rfl

theorem fPow_add (hp : 1 < p) (a : Fp p) (m n : Nat) :
    fPow hp a (m + n) = fMul (fPow hp a m) (fPow hp a n) := by
  induction m with
  | zero => simp [fPow, fOne_mul]
  | succ m ih =>
    rw [Nat.succ_add, fPow_succ, fPow_succ, ih, fMul_assoc]

theorem fPow_mul_base (hp : 1 < p) (a b : Fp p) (n : Nat) :
    fPow hp (fMul a b) n = fMul (fPow hp a n) (fPow hp b n) := by
  induction n with
  | zero => simp [fPow, fOne_mul]
  | succ n ih =>
    rw [fPow_succ, fPow_succ, fPow_succ, ih]
    rw [fMul_assoc a b, ← fMul_assoc b (fPow hp a n), fMul_comm b (fPow hp a n),
        fMul_assoc (fPow hp a n) b, ← fMul_assoc a]

theorem fZero_pow (hp : 1 < p) (n : Nat) (hn : 0 < n) :
    fPow hp (fZero (Nat.lt_trans Nat.zero_lt_one hp)) n = fZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  cases n with
  | zero => omega
  | succ k => rw [fPow_succ, fZero_mul]

theorem fOne_pow (hp : 1 < p) (n : Nat) : fPow hp (fOne hp) n = fOne hp := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fPow_succ, fOne_mul, ih]

end Arithmetic

/-! ## Constructive Bézout Identity, Euclid's Lemma, and Fermat's Little Theorem -/

/-- Extended Euclidean Bézout identity over `Int` (constructive strong induction). -/
theorem bezout (a b : Nat) :
    ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      simp
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      obtain ⟨u, v, huv⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
        rw [Nat.gcd_comm b (a % b), Nat.gcd_comm a b]
        exact (Nat.gcd_rec b a).symm
      have hdivNat : (a / b) * b + a % b = a := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod a b
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - ((a / b : Nat) : Int) * (b : Int) := by
        have h' : (((a / b) * b + a % b : Nat) : Int) = (a : Int) := congrArg Nat.cast hdivNat
        push_cast at h'
        omega
      refine ⟨v, u - v * ((a / b : Nat) : Int), ?_⟩
      rw [← hgcd, ← huv, hdiv]
      have h1 : v * ((a : Int) - ((a / b : Nat) : Int) * (b : Int)) =
          v * (a : Int) - v * ((a / b : Nat) : Int) * (b : Int) := by
        rw [Int.mul_sub, Int.mul_assoc]
      have h2 : (u - v * ((a / b : Nat) : Int)) * (b : Int) =
          u * (b : Int) - v * ((a / b : Nat) : Int) * (b : Int) := by
        rw [Int.sub_mul]
      omega

/-- Euclid's Lemma: if prime `p ∣ a * b` then `p ∣ a` or `p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd with h1 | hp_eq
  · right
    obtain ⟨u, v, huv⟩ := bezout p a
    rw [h1] at huv
    obtain ⟨k, hk⟩ := h
    have hmul : (u * (b : Int) + v * (k : Int)) * (p : Int) = (b : Int) := by
      have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        have h' : ((a * b : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Nat.cast hk
        simpa using h'
      have h1' : (u * (p : Int) + v * (a : Int)) * (b : Int) = 1 * (b : Int) :=
        congrArg (· * (b : Int)) huv
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, hab, Int.one_mul] at h1'
      have h2' : u * ((p : Int) * (b : Int)) = u * (b : Int) * (p : Int) := by
        rw [Int.mul_comm (p : Int) (b : Int), ← Int.mul_assoc]
      have h3' : v * ((p : Int) * (k : Int)) = v * (k : Int) * (p : Int) := by
        rw [Int.mul_comm (p : Int) (k : Int), ← Int.mul_assoc]
      rw [h2', h3', ← Int.add_mul] at h1'
      exact h1'
    have hmod : ((b : Int) % (p : Int)) = 0 := by
      rw [← hmul]
      exact Int.mul_emod_left _ _
    have hmodNat : b % p = 0 := by
      have : ((b % p : Nat) : Int) = (0 : Int) := by simpa using hmod
      exact Int.ofNat.inj this
    exact Nat.dvd_of_mod_eq_zero hmodNat
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem fMul_eq_zero {p : Nat} (hp : IsPrime p) {a b : Fp p}
    (h : fMul a b = fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) :
    a = fZero (Nat.lt_of_lt_of_le (by decide) hp.1) ∨
    b = fZero (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hval : (a.val * b.val) % p = 0 := congrArg Fin.val h
  have hdvd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hval
  rcases prime_dvd_mul hp hdvd with ha | hb
  · left
    apply Fin.ext
    have hmod : a.val % p = 0 := Nat.mod_eq_zero_of_dvd ha
    rw [Nat.mod_eq_of_lt a.isLt] at hmod
    exact hmod
  · right
    apply Fin.ext
    have hmod : b.val % p = 0 := Nat.mod_eq_zero_of_dvd hb
    rw [Nat.mod_eq_of_lt b.isLt] at hmod
    exact hmod

theorem fMul_left_cancel {p : Nat} (hp : IsPrime p) {a b c : Fp p}
    (ha : a ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1))
    (h : fMul a b = fMul a c) : b = c := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hsub : fMul a (fSub b c) = fZero hp0 := by
    rw [fMul_sub hp0, h, fSub_self hp0]
  rcases fMul_eq_zero hp hsub with h0 | hbc
  · exact absurd h0 ha
  · exact (fSub_eq_zero_iff hp0 b c).mp hbc

/-- List product in `𝔽_p`. -/
def fListProd {p : Nat} (hp : 1 < p) : List (Fp p) → Fp p
  | [] => fOne hp
  | x :: xs => fMul x (fListProd hp xs)

theorem fListProd_map_mul {p : Nat} (hp : 1 < p) (a : Fp p) (xs : List (Fp p)) :
    fListProd hp (xs.map (fMul a)) = fMul (fPow hp a xs.length) (fListProd hp xs) := by
  induction xs with
  | nil => simp [fListProd, fPow, fOne_mul]
  | cons x xs ih =>
    simp only [List.map_cons, fListProd, List.length_cons, fPow_succ, ih]
    rw [fMul_assoc a x, ← fMul_assoc x (fPow hp a xs.length),
        fMul_comm x (fPow hp a xs.length), fMul_assoc (fPow hp a xs.length) x,
        ← fMul_assoc a]

theorem fListProd_erase {p : Nat} (hp : 1 < p) (x : Fp p) (xs : List (Fp p))
    (hx : x ∈ xs) : fListProd hp xs = fMul x (fListProd hp (xs.erase x)) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.erase_cons]
    cases hxy : (y == x) with
    | true =>
      have hyx : y = x := eq_of_beq hxy
      subst hyx
      simp [fListProd]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, fListProd]
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · simp at hxy
        · exact hmem
      rw [ih hx', ← fMul_assoc, fMul_comm y x, fMul_assoc]

theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {x : α}, xs.Nodup → x ∉ xs.erase x := by
  intro xs x hnd
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.erase_cons]
    cases hxy : (y == x) with
    | true =>
      have hyx : y = x := eq_of_beq hxy
      subst hyx
      exact (List.nodup_cons.mp hnd).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      constructor
      · intro h; subst h; simp at hxy
      · exact ih (List.nodup_cons.mp hnd).2

/-- Product of two nodup lists with the same elements is equal in `𝔽_p`. -/
theorem fListProd_eq_of_perm {p : Nat} (hp : 1 < p) :
    ∀ (xs ys : List (Fp p)), xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) →
      fListProd hp xs = fListProd hp ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ hmem
    cases ys with
    | nil => rfl
    | cons y _ =>
      have := (hmem y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    intro ys hndX hndY hmem
    have hxY : x ∈ ys := (hmem x).mp (List.mem_cons_self ..)
    rw [fListProd, fListProd_erase hp x ys hxY]
    congr 1
    have hndX' : xs.Nodup := (List.nodup_cons.mp hndX).2
    have hxNotIn : x ∉ xs := (List.nodup_cons.mp hndX).1
    have hndY' : (ys.erase x).Nodup := hndY.erase x
    apply ih (ys.erase x) hndX' hndY'
    intro z
    constructor
    · intro hz
      have hzx : z ≠ x := fun h => hxNotIn (h ▸ hz)
      have hzY : z ∈ ys := (hmem z).mp (List.mem_cons_of_mem x hz)
      exact (List.mem_erase_of_ne hzx).mpr hzY
    · intro hz
      have hzx : z ≠ x := by
        intro h; subst h
        exact not_mem_erase_of_nodup hndY hz
      have hzY : z ∈ ys := List.mem_of_mem_erase hz
      rcases List.mem_cons.mp ((hmem z).mpr hzY) with rfl | hzs
      · exact absurd rfl hzx
      · exact hzs

theorem fListProd_ne_zero {p : Nat} (hp : IsPrime p) (xs : List (Fp p))
    (h : ∀ x ∈ xs, x ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) :
    fListProd (Nat.lt_of_lt_of_le (by decide) hp.1) xs ≠
      fZero (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  induction xs with
  | nil =>
    intro heq
    have : (1 : Nat) = 0 := congrArg Fin.val heq
    omega
  | cons x xs ih =>
    intro heq
    rcases fMul_eq_zero hp heq with hx0 | hxs0
    · exact h x (List.mem_cons_self ..) hx0
    · exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) hxs0

/-- Nonzero elements of `𝔽_p`: `[1, 2, ..., p - 1]`. -/
def nonzeroList (p : Nat) : List (Fp p) :=
  (List.finRange p).filter (fun x => x.val != 0)

theorem mem_nonzeroList {p : Nat} (x : Fp p) :
    x ∈ nonzeroList p ↔ x.val ≠ 0 := by
  simp [nonzeroList]

theorem nonzeroList_nodup (p : Nat) : (nonzeroList p).Nodup :=
  (List.nodup_finRange p).filter _

theorem nonzeroList_length {p : Nat} (hp : 0 < p) :
    (nonzeroList p).length = p - 1 := by
  cases p with
  | zero => omega
  | succ q =>
    unfold nonzeroList
    rw [List.finRange_succ, List.filter_cons]
    simp only [Fin.val_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.filter_map]
    have hall : (List.finRange q).filter ((fun x : Fp (q + 1) => x.val != 0) ∘ Fin.succ) = List.finRange q := by
      apply List.filter_eq_self.mpr
      intro x _
      simp
    rw [hall, List.length_map, List.length_finRange]
    omega

/-- **Fermat's Little Theorem (Zero-Mathlib, constructive):**
    For every prime `p` and every nonzero `a : Fp p`, `a^(p - 1) = 1`. -/
theorem fPow_pred_eq_one {p : Nat} (hp : IsPrime p) {a : Fp p}
    (ha : a ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) :
    fPow (Nat.lt_of_lt_of_le (by decide) hp.1) a (p - 1) =
      fOne (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  let nz := nonzeroList p
  have hnd : nz.Nodup := nonzeroList_nodup p
  have hlen : nz.length = p - 1 := nonzeroList_length hp0
  have hinj : ∀ x y : Fp p, fMul a x = fMul a y → x = y :=
    fun _ _ h => fMul_left_cancel hp ha h
  have hndMap : (nz.map (fMul a)).Nodup :=
    List.Pairwise.map (f := fMul a) (fun _ _ hne heq => hne (hinj _ _ heq)) hnd
  have hsub : ∀ x ∈ nz.map (fMul a), x ∈ nz := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [mem_nonzeroList] at hx ⊢
    intro h0
    have hzero : fMul a x = fZero hp0 := Fin.ext h0
    rcases fMul_eq_zero hp hzero with ha0 | hx0
    · exact ha ha0
    · exact hx (congrArg Fin.val hx0)
  have hmem : ∀ z : Fp p, z ∈ nz.map (fMul a) ↔ z ∈ nz := by
    intro z
    constructor
    · exact hsub z
    · intro hz
      by_cases hzm : z ∈ nz.map (fMul a)
      · exact hzm
      · exfalso
        have hsub' : ∀ w ∈ nz.map (fMul a), w ∈ nz.erase z := by
          intro w hw
          have hwz : w ≠ z := fun heq => hzm (heq ▸ hw)
          exact (List.mem_erase_of_ne hwz).mpr (hsub w hw)
        have hle : (nz.map (fMul a)).length ≤ (nz.erase z).length := by
          have aux : ∀ (l1 l2 : List (Fp p)), l1.Nodup → (∀ w ∈ l1, w ∈ l2) → l1.length ≤ l2.length := by
            intro l1
            induction l1 with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons u us ih =>
              intro l2 hnd1 hsub1
              have hu2 : u ∈ l2 := hsub1 u (List.mem_cons_self ..)
              have hnd1' := (List.nodup_cons.mp hnd1).2
              have huNot := (List.nodup_cons.mp hnd1).1
              have hsub1' : ∀ w ∈ us, w ∈ l2.erase u := by
                intro w hw
                exact (List.mem_erase_of_ne (fun (h : w = u) => huNot (h ▸ hw))).mpr (hsub1 w (List.mem_cons_of_mem u hw))
              have h1 := ih (l2.erase u) hnd1' hsub1'
              have h2 : (l2.erase u).length + 1 = l2.length := by
                rw [List.length_erase_of_mem hu2]
                have : 0 < l2.length := List.length_pos_of_mem hu2
                omega
              simp only [List.length_cons]
              omega
          exact aux _ _ hndMap hsub'
        rw [List.length_map, List.length_erase_of_mem hz] at hle
        have : 0 < nz.length := List.length_pos_of_mem hz
        omega
  have hprod : fListProd hp1 (nz.map (fMul a)) = fListProd hp1 nz :=
    fListProd_eq_of_perm hp1 _ _ hndMap hnd hmem
  rw [fListProd_map_mul hp1 a nz, hlen] at hprod
  have hnzProd : fListProd hp1 nz ≠ fZero hp0 := by
    apply fListProd_ne_zero hp
    intro x hx h0
    exact (mem_nonzeroList x).mp hx (congrArg Fin.val h0)
  have hmul : fMul (fListProd hp1 nz) (fPow hp1 a (p - 1)) = fMul (fListProd hp1 nz) (fOne hp1) := by
    rw [fMul_comm, hprod, fMul_one hp1]
  exact fMul_left_cancel hp hnzProd hmul

/-- Constructive multiplicative inverse in `𝔽_p`: `a⁻¹ = a^(p - 2)`. -/
def fInv {p : Nat} (hp : 1 < p) (a : Fp p) : Fp p :=
  fPow hp a (p - 2)

theorem fMul_inv {p : Nat} (hp : IsPrime p) {a : Fp p}
    (ha : a ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) :
    fMul a (fInv (Nat.lt_of_lt_of_le (by decide) hp.1) a) =
      fOne (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  unfold fInv
  have hsub : (p - 2) + 1 = p - 1 := by have := hp.1; omega
  rw [← fPow_succ hp1 a (p - 2), hsub]
  exact fPow_pred_eq_one hp ha

theorem fInv_mul {p : Nat} (hp : IsPrime p) {a : Fp p}
    (ha : a ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) :
    fMul (fInv (Nat.lt_of_lt_of_le (by decide) hp.1) a) a =
      fOne (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  rw [fMul_comm]; exact fMul_inv hp ha

/-- Indicator function `1 - x^(p - 1)` equals `1` at `x = 0` and `0` at `x ≠ 0`. -/
theorem indicator_eq_one {p : Nat} (hp : IsPrime p) :
    fSub (fOne (Nat.lt_of_lt_of_le (by decide) hp.1))
      (fPow (Nat.lt_of_lt_of_le (by decide) hp.1)
        (fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) (p - 1)) =
      fOne (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  have hpos : 0 < p - 1 := by have := hp.1; omega
  rw [fZero_pow hp1 (p - 1) hpos]
  unfold fSub
  rw [fNeg_zero hp0, fAdd_zero hp0]

theorem indicator_eq_zero {p : Nat} (hp : IsPrime p) {x : Fp p}
    (hx : x ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) :
    fSub (fOne (Nat.lt_of_lt_of_le (by decide) hp.1))
      (fPow (Nat.lt_of_lt_of_le (by decide) hp.1) x (p - 1)) =
      fZero (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  rw [fPow_pred_eq_one hp hx, fSub_self hp0]

end EllenbergGijswijt
