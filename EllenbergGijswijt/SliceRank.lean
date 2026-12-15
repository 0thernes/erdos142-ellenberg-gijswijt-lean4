module

public import EllenbergGijswijt.PrimeField

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`EllenbergGijswijt/SliceRank.lean` — Zero-Mathlib, pure-kernel Lean 4.35.0
finite linear algebra over `𝔽_p` and Tao's Slice-Rank Lemma (`tao_slice_rank_lemma`):
every diagonal 3-tensor `T : Fin M → Fin M → Fin M → Fp p` has slice rank `≥ M`.
Constructive proof with ZERO `Classical.choice`.
-/

set_option autoImplicit false

@[expose] public section

namespace EllenbergGijswijt

/-! ## Finite Sums in `𝔽_p` -/

def fSum {p : Nat} (hp : 0 < p) {α : Type} : List α → (α → Fp p) → Fp p
  | [], _ => fZero hp
  | x :: xs, f => fAdd (f x) (fSum hp xs f)

theorem fSum_nil {p : Nat} (hp : 0 < p) {α : Type} (f : α → Fp p) :
    fSum hp ([] : List α) f = fZero hp := rfl

theorem fSum_cons {p : Nat} (hp : 0 < p) {α : Type} (x : α) (xs : List α) (f : α → Fp p) :
    fSum hp (x :: xs) f = fAdd (f x) (fSum hp xs f) := rfl

theorem fSum_congr {p : Nat} (hp : 0 < p) {α : Type} {L : List α} {f g : α → Fp p}
    (h : ∀ x ∈ L, f x = g x) : fSum hp L f = fSum hp L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [fSum_cons, fSum_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem fSum_zero {p : Nat} (hp : 0 < p) {α : Type} {L : List α} {f : α → Fp p}
    (h : ∀ x ∈ L, f x = fZero hp) : fSum hp L f = fZero hp := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [fSum_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy)),
        fAdd_zero hp]

theorem fSum_add {p : Nat} (hp : 0 < p) {α : Type} (L : List α) (f g : α → Fp p) :
    fSum hp L (fun x => fAdd (f x) (g x)) = fAdd (fSum hp L f) (fSum hp L g) := by
  induction L with
  | nil => simp [fSum, fAdd_zero hp]
  | cons x xs ih =>
    rw [fSum_cons, fSum_cons, fSum_cons, ih]
    rw [fAdd_assoc, ← fAdd_assoc (g x) (fSum hp xs f), fAdd_comm (g x) (fSum hp xs f),
        fAdd_assoc (fSum hp xs f) (g x), ← fAdd_assoc (f x)]

theorem fSum_sub {p : Nat} (hp : 0 < p) {α : Type} (L : List α) (f g : α → Fp p) :
    fSum hp L (fun x => fSub (f x) (g x)) = fSub (fSum hp L f) (fSum hp L g) := by
  induction L with
  | nil =>
    simp only [fSum, fSub, fNeg_zero hp, fAdd_zero hp]
  | cons x xs ih =>
    rw [fSum_cons, fSum_cons, fSum_cons, ih]
    unfold fSub
    rw [fNeg_add_dist hp]
    rw [fAdd_assoc, ← fAdd_assoc (fNeg (g x)) (fSum hp xs f),
        fAdd_comm (fNeg (g x)) (fSum hp xs f),
        fAdd_assoc (fSum hp xs f) (fNeg (g x)), ← fAdd_assoc (f x)]

theorem fSum_mul_left {p : Nat} (hp : 0 < p) {α : Type} (c : Fp p) (L : List α) (f : α → Fp p) :
    fSum hp L (fun x => fMul c (f x)) = fMul c (fSum hp L f) := by
  induction L with
  | nil => simp [fSum, fMul_zero hp]
  | cons x xs ih =>
    rw [fSum_cons, fSum_cons, ih, ← fMul_add]

theorem fSum_mul_right {p : Nat} (hp : 0 < p) {α : Type} (L : List α) (f : α → Fp p) (c : Fp p) :
    fSum hp L (fun x => fMul (f x) c) = fMul (fSum hp L f) c := by
  induction L with
  | nil => simp [fSum, fZero_mul hp]
  | cons x xs ih =>
    rw [fSum_cons, fSum_cons, ih, ← fAdd_mul]

theorem fSum_append {p : Nat} (hp : 0 < p) {α : Type} (L1 L2 : List α) (f : α → Fp p) :
    fSum hp (L1 ++ L2) f = fAdd (fSum hp L1 f) (fSum hp L2 f) := by
  induction L1 with
  | nil => simp [fSum, fZero_add hp]
  | cons x xs ih =>
    rw [List.cons_append, fSum_cons, fSum_cons, ih, fAdd_assoc]

theorem fSum_swap {p : Nat} (hp : 0 < p) {α β : Type} (L1 : List α) (L2 : List β)
    (F : α → β → Fp p) :
    fSum hp L1 (fun x => fSum hp L2 (fun y => F x y)) =
    fSum hp L2 (fun y => fSum hp L1 (fun x => F x y)) := by
  induction L1 with
  | nil =>
    simp only [fSum]
    symm
    exact fSum_zero hp (fun _ _ => rfl)
  | cons x xs ih =>
    rw [fSum_cons, ih]
    symm
    have h := fSum_add hp L2 (fun y => F x y) (fun y => fSum hp xs (fun z => F z y))
    simpa [fSum_cons] using h

theorem fSum_erase {p : Nat} (hp : 0 < p) {α : Type} [BEq α] [LawfulBEq α]
    (L : List α) (a : α) (ha : a ∈ L) (f : α → Fp p) :
    fSum hp L f = fAdd (f a) (fSum hp (L.erase a) f) := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.erase_cons]
    cases hxa : (x == a) with
    | true =>
      have h : x = a := eq_of_beq hxa
      subst h
      simp [fSum_cons]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, fSum_cons]
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · simp at hxa
        · exact hmem
      rw [ih ha', ← fAdd_assoc, fAdd_comm (f x) (f a), fAdd_assoc]

theorem fSum_single {p : Nat} (hp : 0 < p) {α : Type} [BEq α] [LawfulBEq α]
    (L : List α) (hnd : L.Nodup) (a : α) (ha : a ∈ L) (f : α → Fp p)
    (hzero : ∀ x ∈ L, x ≠ a → f x = fZero hp) :
    fSum hp L f = f a := by
  rw [fSum_erase hp L a ha f]
  have hz : fSum hp (L.erase a) f = fZero hp := by
    apply fSum_zero hp
    intro x hx
    have hxL : x ∈ L := List.mem_of_mem_erase hx
    have hxa : x ≠ a := fun h => not_mem_erase_of_nodup hnd (h ▸ hx)
    exact hzero x hxL hxa
  rw [hz, fAdd_zero hp]

theorem fSum_filter_eq {p : Nat} (hp : 0 < p) {α : Type}
    (L : List α) (pred : α → Bool) (f : α → Fp p)
    (hzero : ∀ x ∈ L, pred x = false → f x = fZero hp) :
    fSum hp L f = fSum hp (L.filter pred) f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases hpx : pred x with
    | true =>
      simp only [↓reduceIte, fSum_cons]
      rw [ih (fun y hy hp' => hzero y (List.mem_cons_of_mem x hy) hp')]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, fSum_cons]
      rw [hzero x (List.mem_cons_self ..) hpx, fZero_add hp]
      exact ih (fun y hy hp' => hzero y (List.mem_cons_of_mem x hy) hp')

/-! ## Constructive Linear Algebra: Underdetermined Homogeneous Systems -/

/-- **Underdetermined Homogeneous System Lemma over `𝔽_p` (Constructive):**
    Any `m` homogeneous linear equations on a nodup coordinate list `L` with `m < L.length`
    admit a nonzero solution `v : α → Fp p` supported inside `L`. -/
theorem exists_nonzero_kernel_vec {p : Nat} (hp : IsPrime p) {α : Type} [DecidableEq α] :
    ∀ (m : Nat) (L : List α), L.Nodup → m < L.length →
    ∀ (A : Fin m → α → Fp p),
      ∃ v : α → Fp p,
        (∃ x ∈ L, v x ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) ∧
        (∀ x, x ∉ L → v x = fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) ∧
        (∀ r : Fin m, fSum (Nat.lt_of_lt_of_le (by decide) hp.1) L (fun x => fMul (A r x) (v x)) =
          fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  intro m
  induction m with
  | zero =>
    intro L _ hlen _
    cases L with
    | nil => simp at hlen
    | cons x0 xs =>
      refine ⟨fun x => if x = x0 then fOne hp1 else fZero hp0, ?_, ?_, ?_⟩
      · refine ⟨x0, List.mem_cons_self .., ?_⟩
        simp only [↓reduceIte]
        intro h
        have : (1 : Nat) = 0 := congrArg Fin.val h
        omega
      · intro x hx
        have hne : x ≠ x0 := fun h => hx (h ▸ List.mem_cons_self ..)
        simp [hne]
      · intro r; exact Fin.elim0 r
  | succ m ih =>
    intro L hnd hlen A
    let lastRow : α → Fp p := A ⟨m, Nat.lt_succ_self m⟩
    cases hfind : L.find? (fun x => lastRow x != fZero hp0) with
    | none =>
      -- Last row vanishes identically on `L`; apply IH to first `m` rows!
      have hlastZero : ∀ x ∈ L, lastRow x = fZero hp0 := by
        intro x hx
        have h := List.find?_eq_none.mp hfind x hx
        by_cases h0 : lastRow x = fZero hp0
        · exact h0
        · exfalso; exact h (by simp [h0])
      obtain ⟨v, ⟨x1, hx1L, hv1⟩, hsupp, hker⟩ :=
        ih L hnd (Nat.lt_of_succ_lt hlen) (fun r => A ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)
      refine ⟨v, ⟨x1, hx1L, hv1⟩, hsupp, ?_⟩
      intro r
      by_cases hrm : r.val < m
      · exact hker ⟨r.val, hrm⟩
      · have hrlt := r.isLt
        have hr_eq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [hr_eq]
        apply fSum_zero hp0
        intro x hx
        change fMul (lastRow x) (v x) = fZero hp0
        rw [hlastZero x hx, fZero_mul hp0]
    | some x0 =>
      -- Pivot on `x0 ∈ L` with `lastRow x0 ≠ 0`!
      have hx0L : x0 ∈ L := List.mem_of_find?_eq_some hfind
      have hpiv_b := List.find?_some hfind
      have hpiv : lastRow x0 ≠ fZero hp0 := by
        simp only [bne_iff_ne, ne_eq] at hpiv_b
        exact hpiv_b
      let invPiv : Fp p := fInv hp1 (lastRow x0)
      have hinvPiv : fMul (lastRow x0) invPiv = fOne hp1 := fMul_inv hp hpiv
      let L' := L.erase x0
      have hnd' : L'.Nodup := hnd.erase x0
      have hlen' : m < L'.length := by
        have hle := List.length_erase_of_mem hx0L
        have : L'.length = L.length - 1 := hle
        omega
      -- Reduced `m`-row matrix on `L'`
      let A' : Fin m → α → Fp p := fun r x =>
        fSub (A ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩ x)
             (fMul (fMul (A ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩ x0) invPiv) (lastRow x))
      obtain ⟨v', ⟨x1, hx1L', hv'1⟩, hsupp', hker'⟩ := ih L' hnd' hlen' A'
      -- Solve for `v x0` from the last row:
      let Slast : Fp p := fSum hp0 L' (fun x => fMul (lastRow x) (v' x))
      let vx0 : Fp p := fNeg (fMul invPiv Slast)
      let v : α → Fp p := fun x => if x = x0 then vx0 else v' x
      have hx0_not_L' : x0 ∉ L' := not_mem_erase_of_nodup hnd
      have hv_on_L' : ∀ x ∈ L', v x = v' x := by
        intro x hx
        have hne : x ≠ x0 := fun h => hx0_not_L' (h ▸ hx)
        simp [v, hne]
      refine ⟨v, ?_, ?_, ?_⟩
      · refine ⟨x1, List.mem_of_mem_erase hx1L', ?_⟩
        rw [hv_on_L' x1 hx1L']
        exact hv'1
      · intro x hx
        have hne : x ≠ x0 := fun h => hx (h ▸ hx0L)
        have hnotL' : x ∉ L' := fun h => hx (List.mem_of_mem_erase h)
        simp [v, hne, hsupp' x hnotL']
      · intro r
        rw [fSum_erase hp0 L x0 hx0L]
        have hcongr : fSum hp0 L' (fun x => fMul (A r x) (v x)) =
            fSum hp0 L' (fun x => fMul (A r x) (v' x)) :=
          fSum_congr hp0 (fun x hx => by rw [hv_on_L' x hx])
        rw [hcongr]
        simp only [v, ↓reduceIte]
        by_cases hrm : r.val < m
        · let r' : Fin m := ⟨r.val, hrm⟩
          have hr_eq : A r = A ⟨r'.val, Nat.lt_trans r'.isLt (Nat.lt_succ_self m)⟩ := rfl
          have hkr := hker' r'
          -- Expand `hkr`: `∑_{L'} A r x * v' x - (A r x0 * invPiv) * Slast = 0`
          have hexp : fSum hp0 L' (fun x => fMul (A' r' x) (v' x)) =
              fSub (fSum hp0 L' (fun x => fMul (A r x) (v' x)))
                   (fMul (fMul (A r x0) invPiv) Slast) := by
            have h1 : fSum hp0 L' (fun x => fMul (A' r' x) (v' x)) =
                fSum hp0 L' (fun x =>
                  fSub (fMul (A r x) (v' x))
                       (fMul (fMul (A r x0) invPiv) (fMul (lastRow x) (v' x)))) := by
              apply fSum_congr hp0
              intro x _
              simp only [A', r', fSub_mul hp0, fMul_assoc]
            rw [h1, fSum_sub hp0, fSum_mul_left hp0]
          rw [hexp] at hkr
          have hsum_eq : fSum hp0 L' (fun x => fMul (A r x) (v' x)) =
              fMul (fMul (A r x0) invPiv) Slast :=
            (fSub_eq_zero_iff hp0 _ _).mp hkr
          rw [hsum_eq]
          simp only [vx0, fMul_neg hp0, ← fMul_assoc]
          exact fNeg_add hp0 _
        · have hrlt := r.isLt
          have hr_eq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
          rw [hr_eq]
          change fAdd (fMul (lastRow x0) vx0) Slast = fZero hp0
          simp only [vx0, fMul_neg hp0, ← fMul_assoc, hinvPiv, fOne_mul hp1]
          exact fNeg_add hp0 _

/-! ## Maximal-Support Kernel Vector (Zero `Classical.choice`) -/

def supportList {p M : Nat} (hp0 : 0 < p) (v : Fin M → Fp p) : List (Fin M) :=
  (List.finRange M).filter (fun k => v k != fZero hp0)

def zeroList {p M : Nat} (hp0 : 0 < p) (v : Fin M → Fp p) : List (Fin M) :=
  (List.finRange M).filter (fun k => v k == fZero hp0)

theorem support_add_zero_len {p M : Nat} (hp0 : 0 < p) (v : Fin M → Fp p) :
    (supportList hp0 v).length + (zeroList hp0 v).length = M := by
  have aux : ∀ (L : List (Fin M)),
      (L.filter (fun k => v k != fZero hp0)).length +
      (L.filter (fun k => v k == fZero hp0)).length = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases h : (v x == fZero hp0) with
      | true =>
        have hne : (v x != fZero hp0) = false := by simp [bne, h]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        have hne : (v x != fZero hp0) = true := by simp [bne, h]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
  have h := aux (List.finRange M)
  rw [List.length_finRange] at h
  exact h

/-- Any `R` homogeneous equations in `M` variables over `𝔽_p` admit a solution `v`
    whose support has cardinality at least `M - R`. -/
theorem exists_large_support_kernel {p : Nat} (hp : IsPrime p) (R M : Nat)
    (H : Fin R → Fin M → Fp p) :
    ∃ v : Fin M → Fp p,
      (∀ t : Fin R, fSum (Nat.lt_of_lt_of_le (by decide) hp.1) (List.finRange M)
        (fun k => fMul (H t k) (v k)) = fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) ∧
      M ≤ (supportList (Nat.lt_of_lt_of_le (by decide) hp.1) v).length + R := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  -- Strong induction on the number of zero coordinates `d = (zeroList hp0 v).length`
  have step : ∀ (d : Nat) (v : Fin M → Fp p),
      (zeroList hp0 v).length = d →
      (∀ t : Fin R, fSum hp0 (List.finRange M) (fun k => fMul (H t k) (v k)) = fZero hp0) →
      ∃ v' : Fin M → Fp p,
        (∀ t : Fin R, fSum hp0 (List.finRange M) (fun k => fMul (H t k) (v' k)) = fZero hp0) ∧
        M ≤ (supportList hp0 v').length + R := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro v hd hker
      by_cases hdone : M ≤ (supportList hp0 v).length + R
      · exact ⟨v, hker, hdone⟩
      · have htot := support_add_zero_len hp0 v
        have hRlt : R < (zeroList hp0 v).length := by omega
        have hndZ : (zeroList hp0 v).Nodup := (List.nodup_finRange M).filter _
        obtain ⟨w, ⟨k0, hk0Z, hw0⟩, hsuppW, hkerW⟩ :=
          exists_nonzero_kernel_vec hp R (zeroList hp0 v) hndZ hRlt H
        -- Extend `hkerW` to full `List.finRange M`
        have hkerWFull : ∀ t : Fin R,
            fSum hp0 (List.finRange M) (fun k => fMul (H t k) (w k)) = fZero hp0 := by
          intro t
          rw [fSum_filter_eq hp0 (List.finRange M) (fun k => v k == fZero hp0)]
          · exact hkerW t
          · intro k _ hfalse
            have hnotZ : k ∉ zeroList hp0 v := by
              simp [zeroList, hfalse]
            rw [hsuppW k hnotZ, fMul_zero hp0]
        let v1 : Fin M → Fp p := fun k => fAdd (v k) (w k)
        have hker1 : ∀ t : Fin R,
            fSum hp0 (List.finRange M) (fun k => fMul (H t k) (v1 k)) = fZero hp0 := by
          intro t
          have h1 : fSum hp0 (List.finRange M) (fun k => fMul (H t k) (v1 k)) =
              fSum hp0 (List.finRange M) (fun k => fAdd (fMul (H t k) (v k)) (fMul (H t k) (w k))) :=
            fSum_congr hp0 (fun k _ => fMul_add _ _ _)
          rw [h1, fSum_add hp0, hker t, hkerWFull t, fAdd_zero hp0]
        -- Show `zeroList hp0 v1` is strictly shorter than `zeroList hp0 v`!
        have hsubZ : ∀ k ∈ zeroList hp0 v1, k ∈ (zeroList hp0 v).erase k0 := by
          intro k hk
          have hk1 : v1 k = fZero hp0 := by
            simp only [zeroList, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hk
            exact hk
          have hk_ne_k0 : k ≠ k0 := by
            intro heq; subst heq
            have hvk0 : v k = fZero hp0 := by
              simp only [zeroList, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hk0Z
              exact hk0Z
            have hk1' : fAdd (v k) (w k) = fZero hp0 := hk1
            rw [hvk0, fZero_add hp0] at hk1'
            exact hw0 hk1'
          have hkZ : k ∈ zeroList hp0 v := by
            by_cases hkz : k ∈ zeroList hp0 v
            · exact hkz
            · exfalso
              have hwk : w k = fZero hp0 := hsuppW k hkz
              simp only [v1, hwk, fAdd_zero hp0] at hk1
              have : k ∈ zeroList hp0 v := by
                simp [zeroList, hk1]
              exact hkz this
          exact (List.mem_erase_of_ne hk_ne_k0).mpr hkZ
        have hndZ1 : (zeroList hp0 v1).Nodup := (List.nodup_finRange M).filter _
        have hleLen : (zeroList hp0 v1).length ≤ ((zeroList hp0 v).erase k0).length := by
          have aux : ∀ (l1 l2 : List (Fin M)), l1.Nodup → (∀ u ∈ l1, u ∈ l2) → l1.length ≤ l2.length := by
            intro l1
            induction l1 with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons u us ihL =>
              intro l2 hnd1 hsub1
              have hu2 : u ∈ l2 := hsub1 u (List.mem_cons_self ..)
              have hnd1' := (List.nodup_cons.mp hnd1).2
              have huNot := (List.nodup_cons.mp hnd1).1
              have hsub1' : ∀ z ∈ us, z ∈ l2.erase u := fun z hz =>
                (List.mem_erase_of_ne (fun (h : z = u) => huNot (h ▸ hz))).mpr (hsub1 z (List.mem_cons_of_mem u hz))
              have h1 := ihL (l2.erase u) hnd1' hsub1'
              have h2 : (l2.erase u).length + 1 = l2.length := by
                rw [List.length_erase_of_mem hu2]
                have : 0 < l2.length := List.length_pos_of_mem hu2
                omega
              simp only [List.length_cons]
              omega
          exact aux _ _ hndZ1 hsubZ
        have hltD : (zeroList hp0 v1).length < d := by
          rw [List.length_erase_of_mem hk0Z] at hleLen
          have hpos : 0 < (zeroList hp0 v).length := List.length_pos_of_mem hk0Z
          omega
        exact ih (zeroList hp0 v1).length hltD v1 rfl hker1
  exact step (zeroList hp0 (fun _ => fZero hp0)).length (fun _ => fZero hp0) rfl
    (fun t => fSum_zero hp0 (fun k _ => fMul_zero hp0 _))

/-! ## Tao's Slice-Rank Lemma (100% Constructive, Zero Mathlib) -/

/-- **Tao's Slice-Rank Lemma (`tao_slice_rank_lemma`):**
    If a 3-tensor `T : Fin M → Fin M → Fin M → Fp p` is strictly diagonal
    (`T i i i ≠ 0` and `T i j k = 0` unless `i = j ∧ j = k`), and admits a
    slice decomposition into `R1 + R2 + R3` slice-rank-1 terms, then
    `M ≤ R1 + R2 + R3`. -/
theorem tao_slice_rank_lemma {p : Nat} (hp : IsPrime p) {M R1 R2 R3 : Nat}
    (T : Fin M → Fin M → Fin M → Fp p)
    (hdiag_nz : ∀ i : Fin M, T i i i ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1))
    (hdiag_off : ∀ i j k : Fin M, ¬(i = j ∧ j = k) →
      T i j k = fZero (Nat.lt_of_lt_of_le (by decide) hp.1))
    (f1 : Fin R1 → Fin M → Fp p) (G1 : Fin R1 → Fin M → Fin M → Fp p)
    (f2 : Fin R2 → Fin M → Fp p) (G2 : Fin R2 → Fin M → Fin M → Fp p)
    (f3 : Fin R3 → Fin M → Fp p) (G3 : Fin R3 → Fin M → Fin M → Fp p)
    (hdecomp : ∀ i j k : Fin M,
      T i j k =
        fAdd
          (fAdd
            (fSum (Nat.lt_of_lt_of_le (by decide) hp.1) (List.finRange R1)
              (fun r => fMul (f1 r i) (G1 r j k)))
            (fSum (Nat.lt_of_lt_of_le (by decide) hp.1) (List.finRange R2)
              (fun s => fMul (f2 s j) (G2 s i k))))
          (fSum (Nat.lt_of_lt_of_le (by decide) hp.1) (List.finRange R3)
            (fun t => fMul (f3 t k) (G3 t i j)))) :
    M ≤ R1 + R2 + R3 := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  by_cases hle : M ≤ R1 + R2 + R3
  · exact hle
  · exfalso
    -- Step 1: find `v` killing all `R3` slices with `|supp(v)| + R3 ≥ M`
    obtain ⟨v, hv_ker, hv_supp⟩ := exists_large_support_kernel hp R3 M f3
    let Lsupp := supportList hp0 v
    have hndSupp : Lsupp.Nodup := (List.nodup_finRange M).filter _
    have hv_supp' : M ≤ Lsupp.length + R3 := hv_supp
    have hltSupp : R1 + R2 < Lsupp.length := by omega
    -- Step 2: form contracted forms `G1tilde r j = ∑_k G1 r j k * v k` and `f2 s j`
    let G1tilde : Fin R1 → Fin M → Fp p := fun r j =>
      fSum hp0 (List.finRange M) (fun k => fMul (G1 r j k) (v k))
    let mat : Fin (R1 + R2) → Fin M → Fp p := fun idx j =>
      if h : idx.val < R1 then G1tilde ⟨idx.val, h⟩ j
      else f2 ⟨idx.val - R1, by omega⟩ j
    -- Step 3: find nonzero `u` supported in `Lsupp` killing all `R1 + R2` forms
    obtain ⟨u, ⟨i0, hi0Supp, hu0⟩, hsuppU, hu_ker⟩ :=
      exists_nonzero_kernel_vec hp (R1 + R2) Lsupp hndSupp hltSupp mat
    have hvi0 : v i0 ≠ fZero hp0 := by
      simp only [Lsupp, supportList, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne,
        ne_eq] at hi0Supp
      exact hi0Supp
    -- Extend `hu_ker` to full `List.finRange M`
    have hu_G1 : ∀ r : Fin R1,
        fSum hp0 (List.finRange M) (fun j => fMul (G1tilde r j) (u j)) = fZero hp0 := by
      intro r
      rw [fSum_filter_eq hp0 (List.finRange M) (fun k => v k != fZero hp0)]
      · have h := hu_ker ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right R1 R2)⟩
        simpa [mat, r.isLt, Lsupp, supportList] using h
      · intro j _ hfalse
        have hnotS : j ∉ Lsupp := by simp [Lsupp, supportList, hfalse]
        rw [hsuppU j hnotS, fMul_zero hp0]
    have hu_f2 : ∀ s : Fin R2,
        fSum hp0 (List.finRange M) (fun j => fMul (f2 s j) (u j)) = fZero hp0 := by
      intro s
      rw [fSum_filter_eq hp0 (List.finRange M) (fun k => v k != fZero hp0)]
      · have h := hu_ker ⟨R1 + s.val, by omega⟩
        have hnot : ¬(R1 + s.val < R1) := by omega
        have hsub : R1 + s.val - R1 = s.val := by omega
        simpa [mat, hnot, hsub, Lsupp, supportList] using h
      · intro j _ hfalse
        have hnotS : j ∉ Lsupp := by simp [Lsupp, supportList, hfalse]
        rw [hsuppU j hnotS, fMul_zero hp0]
    -- Step 4: Evaluate `S := ∑_j (∑_k T i0 j k * v k) * u j` in two ways!
    let B : Fin M → Fp p := fun j =>
      fSum hp0 (List.finRange M) (fun k => fMul (T i0 j k) (v k))
    -- Way A (diagonal): `B j = 0` for `j ≠ i0`, and `B i0 = T i0 i0 i0 * v i0`
    have hB_diag : ∀ j : Fin M, j ≠ i0 → B j = fZero hp0 := by
      intro j hne
      apply fSum_zero hp0
      intro k _
      have hoff : ¬(i0 = j ∧ j = k) := fun h => hne h.1.symm
      rw [hdiag_off i0 j k hoff, fZero_mul hp0]
    have hB_i0 : B i0 = fMul (T i0 i0 i0) (v i0) := by
      apply fSum_single hp0 (List.finRange M) (List.nodup_finRange M) i0 (List.mem_finRange i0)
      intro k _ hne
      have hoff : ¬(i0 = i0 ∧ i0 = k) := fun h => hne h.2.symm
      rw [hdiag_off i0 i0 k hoff, fZero_mul hp0]
    have hWayA : fSum hp0 (List.finRange M) (fun j => fMul (B j) (u j)) =
        fMul (fMul (T i0 i0 i0) (v i0)) (u i0) := by
      rw [fSum_single hp0 (List.finRange M) (List.nodup_finRange M) i0 (List.mem_finRange i0)]
      · rw [hB_i0]
      · intro j _ hne
        rw [hB_diag j hne, fZero_mul hp0]
    -- Way B (slice decomposition): `B j = ∑_r f1 r i0 * G1tilde r j + ∑_s f2 s j * (∑_k G2 s i0 k * v k)`
    have hB_slice : ∀ j : Fin M,
        B j = fAdd
          (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1tilde r j)))
          (fSum hp0 (List.finRange R2) (fun s =>
            fMul (f2 s j) (fSum hp0 (List.finRange M) (fun k => fMul (G2 s i0 k) (v k))))) := by
      intro j
      unfold B
      have h1 : fSum hp0 (List.finRange M) (fun k => fMul (T i0 j k) (v k)) =
          fAdd
            (fAdd
              (fSum hp0 (List.finRange M) (fun k =>
                fMul (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1 r j k))) (v k)))
              (fSum hp0 (List.finRange M) (fun k =>
                fMul (fSum hp0 (List.finRange R2) (fun s => fMul (f2 s j) (G2 s i0 k))) (v k))))
            (fSum hp0 (List.finRange M) (fun k =>
              fMul (fSum hp0 (List.finRange R3) (fun t => fMul (f3 t k) (G3 t i0 j))) (v k))) := by
        calc
          fSum hp0 (List.finRange M) (fun k => fMul (T i0 j k) (v k))
              = fSum hp0 (List.finRange M) (fun k =>
                  fAdd
                    (fAdd
                      (fMul (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1 r j k))) (v k))
                      (fMul (fSum hp0 (List.finRange R2) (fun s => fMul (f2 s j) (G2 s i0 k))) (v k)))
                    (fMul (fSum hp0 (List.finRange R3) (fun t => fMul (f3 t k) (G3 t i0 j))) (v k))) := by
                apply fSum_congr hp0
                intro k _
                rw [hdecomp i0 j k, fAdd_mul, fAdd_mul]
          _ = _ := by rw [fSum_add hp0, fSum_add hp0]
      rw [h1]
      -- Third term vanishes because `v` kills every `f3 t`!
      have hterm3 : fSum hp0 (List.finRange M) (fun k =>
          fMul (fSum hp0 (List.finRange R3) (fun t => fMul (f3 t k) (G3 t i0 j))) (v k)) = fZero hp0 := by
        have ha : fSum hp0 (List.finRange M) (fun k =>
            fMul (fSum hp0 (List.finRange R3) (fun t => fMul (f3 t k) (G3 t i0 j))) (v k)) =
            fSum hp0 (List.finRange M) (fun k =>
              fSum hp0 (List.finRange R3) (fun t => fMul (G3 t i0 j) (fMul (f3 t k) (v k)))) := by
          apply fSum_congr hp0; intro k _
          rw [← fSum_mul_right hp0]
          apply fSum_congr hp0; intro t _
          rw [fMul_comm (f3 t k) (G3 t i0 j), fMul_assoc]
        rw [ha, fSum_swap hp0]
        apply fSum_zero hp0; intro t _
        rw [fSum_mul_left hp0, hv_ker t, fMul_zero hp0]
      rw [hterm3, fAdd_zero hp0]
      congr 1
      · -- Term 1
        have ha : fSum hp0 (List.finRange M) (fun k =>
            fMul (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1 r j k))) (v k)) =
            fSum hp0 (List.finRange M) (fun k =>
              fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (fMul (G1 r j k) (v k)))) := by
          apply fSum_congr hp0; intro k _
          rw [← fSum_mul_right hp0]
          apply fSum_congr hp0; intro r _
          rw [fMul_assoc]
        rw [ha, fSum_swap hp0]
        apply fSum_congr hp0; intro r _
        rw [fSum_mul_left hp0]
      · -- Term 2
        have ha : fSum hp0 (List.finRange M) (fun k =>
            fMul (fSum hp0 (List.finRange R2) (fun s => fMul (f2 s j) (G2 s i0 k))) (v k)) =
            fSum hp0 (List.finRange M) (fun k =>
              fSum hp0 (List.finRange R2) (fun s => fMul (f2 s j) (fMul (G2 s i0 k) (v k)))) := by
          apply fSum_congr hp0; intro k _
          rw [← fSum_mul_right hp0]
          apply fSum_congr hp0; intro s _
          rw [fMul_assoc]
        rw [ha, fSum_swap hp0]
        apply fSum_congr hp0; intro s _
        rw [fSum_mul_left hp0]
    have hWayB : fSum hp0 (List.finRange M) (fun j => fMul (B j) (u j)) = fZero hp0 := by
      have h1 : fSum hp0 (List.finRange M) (fun j => fMul (B j) (u j)) =
          fAdd
            (fSum hp0 (List.finRange M) (fun j =>
              fMul (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1tilde r j))) (u j)))
            (fSum hp0 (List.finRange M) (fun j =>
              fMul (fSum hp0 (List.finRange R2) (fun s =>
                fMul (f2 s j) (fSum hp0 (List.finRange M) (fun k => fMul (G2 s i0 k) (v k))))) (u j))) := by
        calc
          fSum hp0 (List.finRange M) (fun j => fMul (B j) (u j))
              = fSum hp0 (List.finRange M) (fun j =>
                  fAdd
                    (fMul (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1tilde r j))) (u j))
                    (fMul (fSum hp0 (List.finRange R2) (fun s =>
                      fMul (f2 s j) (fSum hp0 (List.finRange M) (fun k => fMul (G2 s i0 k) (v k))))) (u j))) := by
                apply fSum_congr hp0; intro j _
                rw [hB_slice j, fAdd_mul]
          _ = _ := fSum_add hp0 _ _ _
      rw [h1]
      have hz1 : fSum hp0 (List.finRange M) (fun j =>
          fMul (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1tilde r j))) (u j)) = fZero hp0 := by
        have ha : fSum hp0 (List.finRange M) (fun j =>
            fMul (fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (G1tilde r j))) (u j)) =
            fSum hp0 (List.finRange M) (fun j =>
              fSum hp0 (List.finRange R1) (fun r => fMul (f1 r i0) (fMul (G1tilde r j) (u j)))) := by
          apply fSum_congr hp0; intro j _
          rw [← fSum_mul_right hp0]
          apply fSum_congr hp0; intro r _
          rw [fMul_assoc]
        rw [ha, fSum_swap hp0]
        apply fSum_zero hp0; intro r _
        rw [fSum_mul_left hp0, hu_G1 r, fMul_zero hp0]
      have hz2 : fSum hp0 (List.finRange M) (fun j =>
          fMul (fSum hp0 (List.finRange R2) (fun s =>
            fMul (f2 s j) (fSum hp0 (List.finRange M) (fun k => fMul (G2 s i0 k) (v k))))) (u j)) = fZero hp0 := by
        have ha : fSum hp0 (List.finRange M) (fun j =>
            fMul (fSum hp0 (List.finRange R2) (fun s =>
              fMul (f2 s j) (fSum hp0 (List.finRange M) (fun k => fMul (G2 s i0 k) (v k))))) (u j)) =
            fSum hp0 (List.finRange M) (fun j =>
              fSum hp0 (List.finRange R2) (fun s =>
                fMul (fSum hp0 (List.finRange M) (fun k => fMul (G2 s i0 k) (v k))) (fMul (f2 s j) (u j)))) := by
          apply fSum_congr hp0; intro j _
          rw [← fSum_mul_right hp0]
          apply fSum_congr hp0; intro s _
          rw [fMul_comm (f2 s j), fMul_assoc]
        rw [ha, fSum_swap hp0]
        apply fSum_zero hp0; intro s _
        rw [fSum_mul_left hp0, hu_f2 s, fMul_zero hp0]
      rw [hz1, hz2, fAdd_zero hp0]
    -- Contradiction: `T i0 i0 i0 * v i0 * u i0 = 0` in the prime field `𝔽_p`!
    have hprod0 : fMul (fMul (T i0 i0 i0) (v i0)) (u i0) = fZero hp0 := by
      rw [← hWayA, hWayB]
    rcases fMul_eq_zero hp hprod0 with htv0 | hu_z
    · rcases fMul_eq_zero hp htv0 with ht0 | hv0
      · exact hdiag_nz i0 ht0
      · exact hvi0 hv0
    · exact hu0 hu_z

end EllenbergGijswijt
