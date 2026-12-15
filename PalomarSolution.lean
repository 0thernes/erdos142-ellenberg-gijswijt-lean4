module

public import EllenbergGijswijt

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarSolution.lean` — Zero-`sorry` discharge of every target signature in
`PalomarChallenge.lean` via `EllenbergGijswijt`.
-/

set_option autoImplicit false

@[expose] public section

namespace PalomarEllenbergGijswijt

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

abbrev Fp (p : Nat) := Fin p
abbrev VecFp (p n : Nat) := Fin n → Fp p

def fAdd {p : Nat} (a b : Fp p) : Fp p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fMul {p : Nat} (a b : Fp p) : Fp p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def vAdd {p n : Nat} (x y : VecFp p n) : VecFp p n :=
  fun i => fAdd (x i) (y i)

def vScale {p n : Nat} (c : Fp p) (x : VecFp p n) : VecFp p n :=
  fun i => fMul c (x i)

def vZero {p n : Nat} (hp : 0 < p) : VecFp p n :=
  fun _ => ⟨0, hp⟩

def allTuples (p : Nat) : (n : Nat) → List (Fin n → Fin p)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (List.finRange p).flatMap (fun a =>
      (allTuples p n).map (fun v => Fin.cases a v))

def monomDeg {p : Nat} : {n : Nat} → (Fin n → Fin p) → Nat
  | 0, _ => 0
  | _ + 1, e => (e 0).val + monomDeg (fun i => e i.succ)

def mCount (p n d : Nat) : Nat :=
  ((allTuples p n).filter (fun e => decide (monomDeg e ≤ d))).length

abbrev TorusPt (M d : Nat) := Fin d → Fin M

def tAdd {M d : Nat} (hm : 0 < M) (x y : TorusPt M d) : TorusPt M d :=
  fun i => ⟨((x i).val + (y i).val) % M, Nat.mod_lt _ hm⟩

def MidpointFree {M d : Nat} (hm : 0 < M) (B : List (TorusPt M d)) (p : TorusPt M d) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, tAdd hm x y = tAdd hm p p → x = y

def MidpointReducible {M d : Nat} (hm : 0 < M) (E : List (TorusPt M d)) : Prop :=
  ∀ B : List (TorusPt M d), (∀ x ∈ B, x ∈ E) → B ≠ [] → ∃ p ∈ B, MidpointFree hm B p

private theorem allTuples_eq (p : Nat) : ∀ n : Nat, allTuples p n = EllenbergGijswijt.allTuples p n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allTuples, EllenbergGijswijt.allTuples, ih]

private theorem monomDeg_eq {p : Nat} : ∀ {n : Nat} (e : Fin n → Fin p),
    monomDeg e = EllenbergGijswijt.monomDeg e := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro e
    simp only [monomDeg, EllenbergGijswijt.monomDeg, ih]

private theorem mCount_eq (p n d : Nat) : mCount p n d = EllenbergGijswijt.mCount p n d := by
  unfold mCount EllenbergGijswijt.mCount EllenbergGijswijt.lowMonoms
  rw [allTuples_eq]
  congr 1
  have hfn : (fun e : Fin n → Fin p => decide (monomDeg e ≤ d)) =
      (fun e : Fin n → Fin p => decide (EllenbergGijswijt.monomDeg e ≤ d)) := by
    funext e; rw [monomDeg_eq]
  rw [hfn]

theorem target_tricolored_sumfree {p n M : Nat} (hp : IsPrime p)
    (a b c : Fin M → VecFp p n)
    (hdiag : ∀ i : Fin M, vAdd (vAdd (a i) (b i)) (c i) = vZero (Nat.lt_of_lt_of_le Nat.zero_lt_two hp.1))
    (hoff : ∀ i j k : Fin M, ¬(i = j ∧ j = k) →
      vAdd (vAdd (a i) (b j)) (c k) ≠ vZero (Nat.lt_of_lt_of_le Nat.zero_lt_two hp.1)) :
    M ≤ 3 * mCount p n ((p - 1) * n / 3) := by
  rw [mCount_eq]
  exact EllenbergGijswijt.tricolored_sumfree_bound hp a b c hdiag hoff

theorem target_capset_f3_exp {n : Nat} (A : List (VecFp 3 n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000000 ^ (3 * n) ≤ 27 * 2755105 ^ (3 * n) :=
  EllenbergGijswijt.capset_f3_exponential_bound A hnd h3ap

theorem target_all_primes_uniform_decay {p n : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p)
    (A : List (VecFp p n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ^ 3 * 1000 ^ (3 * n) ≤ 27 * (976 * p) ^ (3 * n) :=
  EllenbergGijswijt.ellenberg_gijswijt_all_primes_uniform_decay hp hp3 A hnd h3ap

theorem target_torus_reducible_exp_decay {m d : Nat} (hm : 0 < m)
    (E : List (TorusPt (3 * m) d)) (hnd : E.Nodup)
    (hRed : MidpointReducible (Nat.mul_pos (Nat.succ_pos 2) hm) E) :
    E.length ^ 3 * 3000000 ^ (3 * d) ≤ 27 * 2755105 ^ (3 * d) * (3 * m) ^ (3 * d) :=
  EllenbergGijswijt.torus_reducible_volume_exp_decay hm E hnd hRed

end PalomarEllenbergGijswijt
