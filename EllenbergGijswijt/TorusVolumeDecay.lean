module

public import EllenbergGijswijt.ChernoffBound

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`EllenbergGijswijt/TorusVolumeDecay.lean` — Direct Erdős Problem #142 bridge:
First machine-checked, zero-Mathlib proof of **all-dimension exponential decay
of discrete torus midpoint-reducible volume** for EVERY dimension `d : Nat`
and EVERY grid resolution `m ≥ 1`:
  1. `reducible_iff_capSet_f3`: Midpoint-reducibility on `(ℤ/3ℤ)^d` is strictly
     equivalent to 3-AP-freeness (cap-set property) for ALL `d : Nat`.
  2. `torus_coset_cap_bound`: For every `d : Nat`, every `m ≥ 1`, and every
     midpoint-reducible subset `E ⊆ (ℤ/(3m)ℤ)^d`, restricting `E` to each of the
     `m^d` cosets of `m·(ℤ/3ℤ)^d` yields a cap set in `𝔽_3^d`, giving
     `|E| ≤ m^d * 3 * mCount 3 d (2 * d / 3)`.
  3. `torus_reducible_volume_exp_decay`:
     `|E|^3 * 3000000^(3*d) ≤ 27 * 2755105^(3*d) * (3 * m)^(3*d)`,
     i.e. `|E| / (3*m)^d ≤ 3 * (2755105 / 3000000)^d < 3 * (0.918369)^d`!
-/

set_option autoImplicit false

@[expose] public section

namespace EllenbergGijswijt

/-! ## Midpoint-Reducibility on `(ℤ / M ℤ)^d` -/

abbrev TorusPt (M d : Nat) := Fin d → Fin M

def tAdd {M d : Nat} (hm : 0 < M) (x y : TorusPt M d) : TorusPt M d :=
  fun i => ⟨((x i).val + (y i).val) % M, Nat.mod_lt _ hm⟩

/-- A point `p` is midpoint-free in `B ⊆ (ℤ/Mℤ)^d` iff no distinct `x, y ∈ B` satisfy `x + y = 2p`. -/
def MidpointFree {M d : Nat} (hm : 0 < M) (B : List (TorusPt M d)) (p : TorusPt M d) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, tAdd hm x y = tAdd hm p p → x = y

/-- A finite set `E ⊆ (ℤ/Mℤ)^d` is midpoint-reducible iff every nonempty subset `B ⊆ E`
    contains a midpoint-free point. -/
def MidpointReducible {M d : Nat} (hm : 0 < M) (E : List (TorusPt M d)) : Prop :=
  ∀ B : List (TorusPt M d), (∀ x ∈ B, x ∈ E) → B ≠ [] → ∃ p ∈ B, MidpointFree hm B p

theorem f3_mid_symm_nat (a b c : Fin 3)
    (h : (a.val + b.val) % 3 = (c.val + c.val) % 3) :
    (a.val + c.val) % 3 = (b.val + b.val) % 3 ∧
    (b.val + c.val) % 3 = (a.val + a.val) % 3 ∧
    (a = c → a = b) ∧ (b = c → a = b) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hac; apply Fin.ext; have : a.val = c.val := congrArg Fin.val hac; omega
  · intro hbc; apply Fin.ext; have : b.val = c.val := congrArg Fin.val hbc; omega

/-- **Bridge Lemma 1 (`reducible_iff_capSet_f3`):**
    On `(ℤ/3ℤ)^d` (all `d : Nat`), a subset `E` is midpoint-reducible iff it is 3-AP-free! -/
theorem reducible_iff_capSet_f3 {d : Nat} (E : List (VecFp 3 d)) :
    MidpointReducible (by decide : 0 < 3) E ↔
    (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, vAdd x y = vAdd z z → x = y ∧ y = z) := by
  constructor
  · intro hRed x hx y hy z hz hmid
    by_cases hxy : x = y
    · refine ⟨hxy, ?_⟩
      subst hxy
      funext i
      have hi := congrFun hmid i
      have hv : ((x i).val + (x i).val) % 3 = ((z i).val + (z i).val) % 3 := congrArg Fin.val hi
      have h1 := (f3_mid_symm_nat (x i) (x i) (z i) hv).1
      have ha := (x i).isLt; have hc := (z i).isLt
      exact Fin.ext (by omega)
    · exfalso
      let B : List (VecFp 3 d) := [x, y, z]
      have hsub : ∀ q ∈ B, q ∈ E := by
        intro q hq
        simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      obtain ⟨p, hpB, hpFree⟩ := hRed B hsub (by simp [B])
      have hmidT : tAdd (by decide : 0 < 3) x y = tAdd (by decide : 0 < 3) z z := hmid
      have hxzT : tAdd (by decide : 0 < 3) x z = tAdd (by decide : 0 < 3) y y := by
        funext i
        exact Fin.ext (f3_mid_symm_nat (x i) (y i) (z i) (congrArg Fin.val (congrFun hmidT i))).1
      have hyzT : tAdd (by decide : 0 < 3) y z = tAdd (by decide : 0 < 3) x x := by
        funext i
        exact Fin.ext (f3_mid_symm_nat (x i) (y i) (z i) (congrArg Fin.val (congrFun hmidT i))).2.1
      have hxz_ne : x ≠ z := by
        intro h; subst h; apply hxy
        funext i
        exact (f3_mid_symm_nat (x i) (y i) (x i) (congrArg Fin.val (congrFun hmidT i))).2.2.1 rfl
      have hyz_ne : y ≠ z := by
        intro h; subst h; apply hxy
        funext i
        exact (f3_mid_symm_nat (x i) (y i) (y i) (congrArg Fin.val (congrFun hmidT i))).2.2.2 rfl
      simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hpB
      rcases hpB with rfl | rfl | rfl
      · exact hyz_ne (hpFree y (by simp [B]) z (by simp [B]) hyzT)
      · exact hxz_ne (hpFree x (by simp [B]) z (by simp [B]) hxzT)
      · exact hxy (hpFree x (by simp [B]) y (by simp [B]) hmidT)
  · intro hCap B hsub hne
    cases B with
    | nil => exact absurd rfl hne
    | cons p ps =>
      refine ⟨p, List.mem_cons_self .., fun x hx y hy hmid => ?_⟩
      exact (hCap x (hsub x hx) y (hsub y hy) p (hsub p (List.mem_cons_self ..)) hmid).1

/-! ## Coset Decomposition of `(ℤ/(3m)ℤ)^d` into `m^d` Copies of `𝔽_3^d` -/

/-- Embed `𝔽_3^d` into `(ℤ/(3m)ℤ)^d` at residue offset `r : Fin d → Fin m` via `x ↦ r + m * x`. -/
def cosetEmbed {m d : Nat} (_hm : 0 < m) (r : Fin d → Fin m) (u : VecFp 3 d) : TorusPt (3 * m) d :=
  fun i => ⟨(r i).val + m * (u i).val, by
    have hr := (r i).isLt
    have hu := (u i).isLt
    have hmul : m * (u i).val ≤ m * 2 := Nat.mul_le_mul_left m (by omega)
    omega⟩

/-- Extract the residue offset `r : Fin d → Fin m` of a point in `(ℤ/(3m)ℤ)^d`. -/
def cosetRes {m d : Nat} (hm : 0 < m) (x : TorusPt (3 * m) d) : Fin d → Fin m :=
  fun i => ⟨(x i).val % m, Nat.mod_lt _ hm⟩

/-- Extract the quotient coordinate `u : VecFp 3 d` of a point in `(ℤ/(3m)ℤ)^d`. -/
def cosetQuot {m d : Nat} (hm : 0 < m) (x : TorusPt (3 * m) d) : VecFp 3 d :=
  fun i => ⟨(x i).val / m, (Nat.div_lt_iff_lt_mul hm).mpr (x i).isLt⟩

/-- Constructive decidable equality on `Fin d → Fin m` (zero `Classical.choice`). -/
def tupleEqb {m d : Nat} (r1 r2 : Fin d → Fin m) : Bool :=
  (List.finRange d).all (fun i => r1 i == r2 i)

theorem tupleEqb_eq_true {m d : Nat} (r1 r2 : Fin d → Fin m) :
    tupleEqb r1 r2 = true ↔ r1 = r2 := by
  simp only [tupleEqb, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]

theorem tupleEqb_self {m d : Nat} (r : Fin d → Fin m) : tupleEqb r r = true :=
  (tupleEqb_eq_true r r).mpr rfl

theorem tupleEqb_eq_false_of_ne {m d : Nat} {r1 r2 : Fin d → Fin m} (h : r1 ≠ r2) :
    tupleEqb r1 r2 = false := by
  cases hb : tupleEqb r1 r2 with
  | false => rfl
  | true => exact absurd ((tupleEqb_eq_true r1 r2).mp hb) h

theorem cosetEmbed_res_quot {m d : Nat} (hm : 0 < m) (x : TorusPt (3 * m) d) :
    cosetEmbed hm (cosetRes hm x) (cosetQuot hm x) = x := by
  funext i
  apply Fin.ext
  change (x i).val % m + m * ((x i).val / m) = (x i).val
  rw [Nat.add_comm]
  exact Nat.div_add_mod (x i).val m

theorem cosetEmbed_inj {m d : Nat} (hm : 0 < m) (r : Fin d → Fin m) (u v : VecFp 3 d)
    (h : cosetEmbed hm r u = cosetEmbed hm r v) : u = v := by
  funext i
  have hi : (r i).val + m * (u i).val = (r i).val + m * (v i).val := congrArg Fin.val (congrFun h i)
  have hmul : m * (u i).val = m * (v i).val := Nat.add_left_cancel hi
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm hmul)

theorem cosetEmbed_mid_iff {m d : Nat} (hm : 0 < m) (r : Fin d → Fin m) (u v w : VecFp 3 d) :
    tAdd (by omega : 0 < 3 * m) (cosetEmbed hm r u) (cosetEmbed hm r v) =
      tAdd (by omega : 0 < 3 * m) (cosetEmbed hm r w) (cosetEmbed hm r w) ↔
    vAdd u v = vAdd w w := by
  have h3m : 0 < 3 * m := by omega
  constructor
  · intro h
    funext i
    have hi := congrArg Fin.val (congrFun h i)
    change ((r i).val + m * (u i).val + ((r i).val + m * (v i).val)) % (3 * m) =
           ((r i).val + m * (w i).val + ((r i).val + m * (w i).val)) % (3 * m) at hi
    have hL : (r i).val + m * (u i).val + ((r i).val + m * (v i).val) =
        2 * (r i).val + m * ((u i).val + (v i).val) := by
      rw [Nat.mul_add]; omega
    have hR : (r i).val + m * (w i).val + ((r i).val + m * (w i).val) =
        2 * (r i).val + m * ((w i).val + (w i).val) := by
      rw [Nat.mul_add]; omega
    rw [hL, hR] at hi
    -- Since `(2r + m*A) % (3m) = (2r + m*B) % (3m)` and `0 ≤ A, B ≤ 4`, `A % 3 = B % 3`!
    have hmod : (m * ((u i).val + (v i).val)) % (3 * m) = (m * ((w i).val + (w i).val)) % (3 * m) := by
      have hsub : ∀ X Y : Nat, (2 * (r i).val + X) % (3 * m) = (2 * (r i).val + Y) % (3 * m) →
          X % (3 * m) = Y % (3 * m) := by
        intro X Y hxy
        have hxlt := Nat.mod_lt X h3m
        have hylt := Nat.mod_lt Y h3m
        have h1 : (2 * (r i).val + X % (3 * m)) % (3 * m) = (2 * (r i).val + Y % (3 * m)) % (3 * m) := by
          rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact hxy
        have hdiv1 := Nat.div_add_mod (2 * (r i).val + X % (3 * m)) (3 * m)
        have hdiv2 := Nat.div_add_mod (2 * (r i).val + Y % (3 * m)) (3 * m)
        have hq : (2 * (r i).val + X % (3 * m)) / (3 * m) = (2 * (r i).val + Y % (3 * m)) / (3 * m) := by
          by_cases hqe : (2 * (r i).val + X % (3 * m)) / (3 * m) = (2 * (r i).val + Y % (3 * m)) / (3 * m)
          · exact hqe
          · exfalso
            have hlt_or_gt : (2 * (r i).val + X % (3 * m)) / (3 * m) < (2 * (r i).val + Y % (3 * m)) / (3 * m) ∨
                (2 * (r i).val + Y % (3 * m)) / (3 * m) < (2 * (r i).val + X % (3 * m)) / (3 * m) := by omega
            rcases hlt_or_gt with hlt | hgt
            · have hdiff : (3 * m) * ((2 * (r i).val + X % (3 * m)) / (3 * m) + 1) ≤
                  (3 * m) * ((2 * (r i).val + Y % (3 * m)) / (3 * m)) :=
                Nat.mul_le_mul_left (3 * m) hlt
              rw [Nat.mul_succ] at hdiff
              omega
            · have hdiff : (3 * m) * ((2 * (r i).val + Y % (3 * m)) / (3 * m) + 1) ≤
                  (3 * m) * ((2 * (r i).val + X % (3 * m)) / (3 * m)) :=
                Nat.mul_le_mul_left (3 * m) hgt
              rw [Nat.mul_succ] at hdiff
              omega
        rw [hq, h1] at hdiv1
        omega
      exact hsub _ _ hi
    have hmulMod : ∀ K : Nat, (m * K) % (3 * m) = m * (K % 3) := by
      intro K
      rw [Nat.mul_comm 3 m, Nat.mul_mod_mul_left]
    rw [hmulMod, hmulMod] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm hmod)
  · intro h
    funext i
    have hi : ((u i).val + (v i).val) % 3 = ((w i).val + (w i).val) % 3 :=
      congrArg Fin.val (congrFun h i)
    apply Fin.ext
    change ((r i).val + m * (u i).val + ((r i).val + m * (v i).val)) % (3 * m) =
           ((r i).val + m * (w i).val + ((r i).val + m * (w i).val)) % (3 * m)
    have hL : (r i).val + m * (u i).val + ((r i).val + m * (v i).val) =
        2 * (r i).val + m * ((u i).val + (v i).val) := by rw [Nat.mul_add]; omega
    have hR : (r i).val + m * (w i).val + ((r i).val + m * (w i).val) =
        2 * (r i).val + m * ((w i).val + (w i).val) := by rw [Nat.mul_add]; omega
    rw [hL, hR, Nat.add_mod (2 * (r i).val), Nat.add_mod (2 * (r i).val)]
    have hmulMod : ∀ K : Nat, (m * K) % (3 * m) = m * (K % 3) := by
      intro K; rw [Nat.mul_comm 3 m, Nat.mul_mod_mul_left]
    rw [hmulMod, hmulMod, hi]

theorem allTuples_length (p n : Nat) : (allTuples p n).length = p ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allTuples]
    have hflat : ∀ {α β : Type} (L : List α) (g : α → List β) (k : Nat),
        (∀ a ∈ L, (g a).length = k) → (L.flatMap g).length = L.length * k := by
      intro α β L g k hk
      induction L with
      | nil => simp
      | cons a as iha =>
        rw [List.flatMap_cons, List.length_append, hk a (List.mem_cons_self ..),
            iha (fun x hx => hk x (List.mem_cons_of_mem a hx)), List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    rw [hflat _ _ (p ^ n) (fun _ _ => by rw [List.length_map, ih]),
        List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem mem_allTuples (p : Nat) : ∀ {n : Nat} (e : Fin n → Fin p), e ∈ allTuples p n := by
  intro n
  induction n with
  | zero =>
    intro e
    simp only [allTuples, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro e
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    refine ⟨e 0, List.mem_finRange _, fun i => e i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

theorem nodup_allTuples (p : Nat) : ∀ n : Nat, (allTuples p n).Nodup := by
  intro n
  induction n with
  | zero => simp [allTuples]
  | succ n ih =>
    simp only [allTuples]
    have hflatNd : ∀ {α β : Type} (L : List α) (g : α → List β),
        L.Nodup → (∀ a ∈ L, (g a).Nodup) →
        (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ y, y ∈ g a → y ∉ g b) →
        (L.flatMap g).Nodup := by
      intro α β L g hndL hndG hdisj
      induction L with
      | nil => simp
      | cons a as iha =>
        rw [List.flatMap_cons, List.nodup_append]
        have hndA := hndG a (List.mem_cons_self ..)
        have hndAs := iha (List.nodup_cons.mp hndL).2
          (fun x hx => hndG x (List.mem_cons_of_mem a hx))
          (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
        refine ⟨hndA, hndAs, ?_⟩
        intro y hyA z hzAs heq
        subst heq
        rcases List.mem_flatMap.mp hzAs with ⟨b, hbAs, hyB⟩
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hndL).1 (h ▸ hbAs)
        exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbAs) hab y hyA hyB
    apply hflatNd (List.finRange p) _ (List.nodup_finRange p)
    · intro a _
      have hinjC : ∀ v1 v2 : Fin n → Fin p,
          (Fin.cases a v1 : Fin (n + 1) → Fin p) = Fin.cases a v2 → v1 = v2 := by
        intro v1 v2 heq
        funext i
        have hi := congrFun heq i.succ
        simpa using hi
      exact List.Pairwise.map (S := (· ≠ ·))
        (f := fun (v : Fin n → Fin p) => (Fin.cases a v : Fin (n + 1) → Fin p))
        (fun v1 v2 hne heq => hne (hinjC v1 v2 heq)) ih
    · intro a _ b _ hab y hyA hyB
      rcases List.mem_map.mp hyA with ⟨v1, _, rfl⟩
      rcases List.mem_map.mp hyB with ⟨v2, _, heq⟩
      have h0 : b = a := congrFun heq 0
      exact hab h0.symm

/-- Partition `E` by coset residue `r : Fin d → Fin m` and sum cardinalities. -/
theorem length_eq_sum_coset_fibres {m d : Nat} (hm : 0 < m) (E : List (TorusPt (3 * m) d)) :
    E.length = natSumL (allTuples m d)
      (fun r => (E.filter (fun x => tupleEqb (cosetRes hm x) r)).length) := by
  induction E with
  | nil =>
    simp only [List.length_nil, List.filter_nil]
    symm
    rw [natSumL_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [List.length_cons, ih]
    have hsplit : ∀ (L : List (Fin d → Fin m)),
        L.Nodup → cosetRes hm x ∈ L →
        natSumL L (fun r => ((x :: xs).filter (fun y => tupleEqb (cosetRes hm y) r)).length) =
        1 + natSumL L (fun r => (xs.filter (fun y => tupleEqb (cosetRes hm y) r)).length) := by
      intro L hnd hr0
      induction L with
      | nil => cases hr0
      | cons r rs ihr =>
        simp only [natSumL]
        by_cases hrr0 : cosetRes hm x = r
        · have hnotIn : r ∉ rs := (List.nodup_cons.mp hnd).1
          have hhead : ((x :: xs).filter (fun y => tupleEqb (cosetRes hm y) r)).length =
              1 + (xs.filter (fun y => tupleEqb (cosetRes hm y) r)).length := by
            rw [List.filter_cons, hrr0, tupleEqb_self]
            simp [Nat.add_comm]
          have hrest : natSumL rs (fun s => ((x :: xs).filter (fun y => tupleEqb (cosetRes hm y) s)).length) =
              natSumL rs (fun s => (xs.filter (fun y => tupleEqb (cosetRes hm y) s)).length) := by
            apply natSumL_congr; intro s hs
            have hne : cosetRes hm x ≠ s := fun h => hnotIn (hrr0 ▸ h ▸ hs)
            rw [List.filter_cons, tupleEqb_eq_false_of_ne hne]
            rfl
          rw [hhead, hrest, Nat.add_assoc]
        · have hhead : ((x :: xs).filter (fun y => tupleEqb (cosetRes hm y) r)).length =
              (xs.filter (fun y => tupleEqb (cosetRes hm y) r)).length := by
            rw [List.filter_cons, tupleEqb_eq_false_of_ne hrr0]
            rfl
          have hrIn : cosetRes hm x ∈ rs := by
            rcases List.mem_cons.mp hr0 with heq | hmem
            · exact absurd heq hrr0
            · exact hmem
          rw [hhead, ihr (List.nodup_cons.mp hnd).2 hrIn]
          omega
    rw [hsplit (allTuples m d) (nodup_allTuples m d) (mem_allTuples m (cosetRes hm x))]
    omega

/-- Restricting a midpoint-reducible set `E ⊆ (ℤ/(3m)ℤ)^d` to any single coset `r + m·(ℤ/3ℤ)^d`
    yields a cap set (3-AP-free set) in `𝔽_3^d` of the same cardinality! -/
theorem coset_fibre_cap_bound {m d : Nat} (hm : 0 < m)
    (E : List (TorusPt (3 * m) d)) (hnd : E.Nodup)
    (hRed : MidpointReducible (by omega : 0 < 3 * m) E)
    (r : Fin d → Fin m) :
    (E.filter (fun x => tupleEqb (cosetRes hm x) r)).length ≤ 3 * mCount 3 d (2 * d / 3) := by
  let F := E.filter (fun x => tupleEqb (cosetRes hm x) r)
  let A : List (VecFp 3 d) := F.map (cosetQuot hm)
  have hlen : A.length = F.length := List.length_map _
  rw [← hlen]
  have hndF : F.Nodup := hnd.filter _
  have hsubF : ∀ x ∈ F, x ∈ E ∧ cosetRes hm x = r := by
    intro x hx
    simp only [F, List.mem_filter, tupleEqb_eq_true] at hx
    exact hx
  have hndA : A.Nodup := by
    have hinj : ∀ x ∈ F, ∀ y ∈ F, cosetQuot hm x = cosetQuot hm y → x = y := by
      intro x hx y hy hq
      have hrx := (hsubF x hx).2
      have hry := (hsubF y hy).2
      rw [← cosetEmbed_res_quot hm x, ← cosetEmbed_res_quot hm y, hrx, hry, hq]
    have aux : ∀ (L : List (TorusPt (3 * m) d)), L.Nodup →
        (∀ x ∈ L, ∀ y ∈ L, cosetQuot hm x = cosetQuot hm y → x = y) →
        (L.map (cosetQuot hm)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons u us ih =>
        intro hndL hinjL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hndL).2
          (fun x hx y hy => hinjL x (List.mem_cons_of_mem u hx) y (List.mem_cons_of_mem u hy))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨v, hv, hqv⟩
        have huv : v = u := hinjL v (List.mem_cons_of_mem u hv) u (List.mem_cons_self ..) hqv
        subst huv
        exact (List.nodup_cons.mp hndL).1 hv
    exact aux F hndF hinj
  have hRedA : MidpointReducible (by decide : 0 < 3) A := by
    intro B hsubB hneB
    let B' := B.map (cosetEmbed hm r)
    have hsubB' : ∀ y ∈ B', y ∈ E := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨u, huB, rfl⟩
      have huA := hsubB u huB
      rcases List.mem_map.mp huA with ⟨x, hxF, rfl⟩
      have hxE := (hsubF x hxF).1
      have hxr := (hsubF x hxF).2
      rw [← hxr, cosetEmbed_res_quot hm x]
      exact hxE
    have hneB' : B' ≠ [] := by
      cases B with
      | nil => exact absurd rfl hneB
      | cons _ _ => simp [B']
    obtain ⟨q, hqB', hqFree⟩ := hRed B' hsubB' hneB'
    rcases List.mem_map.mp hqB' with ⟨p, hpB, rfl⟩
    refine ⟨p, hpB, fun u huB v hvB hmid => ?_⟩
    have hmid' := (cosetEmbed_mid_iff hm r u v p).mpr hmid
    have heq := hqFree (cosetEmbed hm r u) (List.mem_map.mpr ⟨u, huB, rfl⟩)
      (cosetEmbed hm r v) (List.mem_map.mpr ⟨v, hvB, rfl⟩) hmid'
    exact cosetEmbed_inj hm r u v heq
  have h3apA := (reducible_iff_capSet_f3 A).mp hRedA
  exact ellenberg_gijswijt_3ap_bound isPrime_3 (by decide) A hndA h3apA

/-- **Headline Theorem 7 (Discrete Torus Coset Cap-Set Bound, ALL dimensions `d`, ALL resolutions `m ≥ 1`):**
    For every `d : Nat`, every `m ≥ 1`, and every nodup midpoint-reducible subset
    `E ⊆ (ℤ/(3m)ℤ)^d`, `|E| ≤ m^d * (3 * mCount 3 d (2 * d / 3))`. -/
theorem torus_coset_cap_bound {m d : Nat} (hm : 0 < m)
    (E : List (TorusPt (3 * m) d)) (hnd : E.Nodup)
    (hRed : MidpointReducible (by omega : 0 < 3 * m) E) :
    E.length ≤ m ^ d * (3 * mCount 3 d (2 * d / 3)) := by
  calc
    E.length = natSumL (allTuples m d) (fun r => (E.filter (fun x => tupleEqb (cosetRes hm x) r)).length) :=
      length_eq_sum_coset_fibres hm E
    _ ≤ natSumL (allTuples m d) (fun _ => 3 * mCount 3 d (2 * d / 3)) :=
      natSumL_le (fun r _ => coset_fibre_cap_bound hm E hnd hRed r)
    _ = (allTuples m d).length * (3 * mCount 3 d (2 * d / 3)) := natSumL_const _ _
    _ = m ^ d * (3 * mCount 3 d (2 * d / 3)) := by rw [allTuples_length]

/-- **Headline Theorem 8 (First Machine-Checked All-Dimension Exponential Decay of Torus
    Midpoint-Reducible Volume `v_d`, Zero Mathlib):**
    For EVERY dimension `d : Nat`, EVERY grid resolution `m ≥ 1`, and EVERY nodup
    midpoint-reducible subset `E ⊆ (ℤ/(3m)ℤ)^d`,
    `|E|^3 * 3000000^(3*d) ≤ 27 * 2755105^(3*d) * (3 * m)^(3*d)`,
    i.e., `|E| / (3 * m)^d ≤ 3 * (2755105 / 3000000)^d < 3 * (0.918369)^d`! -/
theorem torus_reducible_volume_exp_decay {m d : Nat} (hm : 0 < m)
    (E : List (TorusPt (3 * m) d)) (hnd : E.Nodup)
    (hRed : MidpointReducible (by omega : 0 < 3 * m) E) :
    E.length ^ 3 * 3000000 ^ (3 * d) ≤ 27 * 2755105 ^ (3 * d) * (3 * m) ^ (3 * d) := by
  have hcos := torus_coset_cap_bound hm E hnd hRed
  have hm3 : (3 * mCount 3 d (2 * d / 3)) ^ 3 * 1000000 ^ (3 * d) ≤ 27 * 2755105 ^ (3 * d) :=
    exp_bound_of_cert (p := 3) (u := 5931) (v := 10000) (by decide) (by decide) cert_p3 (Nat.le_refl _)
  have hE3 : E.length ^ 3 ≤ (m ^ d) ^ 3 * (3 * mCount 3 d (2 * d / 3)) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hcos 3
    rw [Nat.mul_pow] at h1
    exact h1
  have h300 : 3000000 ^ (3 * d) = 3 ^ (3 * d) * 1000000 ^ (3 * d) := by
    rw [← Nat.mul_pow]
  have h3m : (3 * m) ^ (3 * d) = 3 ^ (3 * d) * (m ^ d) ^ 3 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d 3]
  rw [h300, h3m]
  calc
    E.length ^ 3 * (3 ^ (3 * d) * 1000000 ^ (3 * d))
        ≤ ((m ^ d) ^ 3 * (3 * mCount 3 d (2 * d / 3)) ^ 3) * (3 ^ (3 * d) * 1000000 ^ (3 * d)) :=
          Nat.mul_le_mul_right _ hE3
    _ = ((3 * mCount 3 d (2 * d / 3)) ^ 3 * 1000000 ^ (3 * d)) * (3 ^ (3 * d) * (m ^ d) ^ 3) := by
          rw [Nat.mul_assoc ((m ^ d) ^ 3), ← Nat.mul_assoc ((3 * mCount 3 d (2 * d / 3)) ^ 3) (3 ^ (3 * d)),
              Nat.mul_comm ((3 * mCount 3 d (2 * d / 3)) ^ 3) (3 ^ (3 * d)),
              Nat.mul_assoc (3 ^ (3 * d)), ← Nat.mul_assoc ((m ^ d) ^ 3),
              Nat.mul_comm ((m ^ d) ^ 3) (3 ^ (3 * d)), Nat.mul_comm (3 ^ (3 * d) * (m ^ d) ^ 3)]
    _ ≤ (27 * 2755105 ^ (3 * d)) * (3 ^ (3 * d) * (m ^ d) ^ 3) := Nat.mul_le_mul_right _ hm3

end EllenbergGijswijt
