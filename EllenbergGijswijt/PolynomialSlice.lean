module

public import EllenbergGijswijt.SliceRank

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`EllenbergGijswijt/PolynomialSlice.lean` — Zero-Mathlib, pure-kernel Lean 4.35.0
proof of:
  1. **Master Theorem A (`tricolored_sumfree_bound`)**: Blasiak–Church–Cohn–Grochow–
     Naslund–Sawin–Umans (2017) Tri-Colored Sum-Free Bound for EVERY prime `p ≥ 2`
     and EVERY dimension `n ≥ 1`:
     any family `(a_i, b_i, c_i)_{i < M}` in `(𝔽_p^n)^3` with
     `a_i + b_j + c_k = 0 ↔ i = j ∧ j = k` satisfies `M ≤ 3 * mCount p n ((p - 1) * n / 3)`.
  2. **Master Theorem B (`ellenberg_gijswijt_linear_eq`)**: Ellenberg–Gijswijt (2017,
     *Annals of Math.*, Theorem 4) for EVERY prime `p ≥ 2`, EVERY `n ≥ 1`, and ANY
     nonzero `c1, c2, c3 ∈ 𝔽_p^×` with `c1 + c2 + c3 = 0`:
     any subset `A ⊆ 𝔽_p^n` with no nontrivial solution to `c1*x + c2*y + c3*z = 0`
     satisfies `|A| ≤ 3 * mCount p n ((p - 1) * n / 3)`.
  3. **Master Theorem C (`ellenberg_gijswijt_3ap_bound`)**: For EVERY odd prime `p ≥ 3`
     and EVERY `n ≥ 1`, any 3-AP-free subset `A ⊆ 𝔽_p^n` satisfies
     `|A| ≤ 3 * mCount p n ((p - 1) * n / 3)`.
-/

set_option autoImplicit false

@[expose] public section

namespace EllenbergGijswijt

/-! ## Vectors, Monomials, and Low-Degree Monomial Count `mCount p n d` -/

abbrev VecFp (p n : Nat) := Fin n → Fp p

def vAdd {p n : Nat} (x y : VecFp p n) : VecFp p n :=
  fun i => fAdd (x i) (y i)

def vScale {p n : Nat} (c : Fp p) (x : VecFp p n) : VecFp p n :=
  fun i => fMul c (x i)

def vZero {p n : Nat} (hp : 0 < p) : VecFp p n :=
  fun _ => fZero hp

/-- All `p^n` tuples `Fin n → Fin p`, constructively enumerated. -/
def allTuples (p : Nat) : (n : Nat) → List (Fin n → Fin p)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (List.finRange p).flatMap (fun a =>
      (allTuples p n).map (fun v => Fin.cases a v))

/-- Total degree `∑_{i < n} (e i).val` of a monomial exponent `e : Fin n → Fin p`. -/
def monomDeg {p : Nat} : {n : Nat} → (Fin n → Fin p) → Nat
  | 0, _ => 0
  | _ + 1, e => (e 0).val + monomDeg (fun i => e i.succ)

/-- Low-degree monomial list: all `e : Fin n → Fin p` with `monomDeg e ≤ d`. -/
def lowMonoms (p n d : Nat) : List (Fin n → Fin p) :=
  (allTuples p n).filter (fun e => decide (monomDeg e ≤ d))

/-- Number of monomials `∏ x_i^{e_i}` (`0 ≤ e_i < p`) of total degree `≤ d`. -/
def mCount (p n d : Nat) : Nat :=
  (lowMonoms p n d).length

/-- Evaluate monomial `∏_{i < n} (x i)^(e i)` in `𝔽_p`. -/
def evalMonom {p : Nat} (hp : 1 < p) : {n : Nat} → (Fin n → Fin p) → VecFp p n → Fp p
  | 0, _, _ => fOne hp
  | _ + 1, e, x =>
    fMul (fPow hp (x 0) (e 0).val) (evalMonom hp (fun i => e i.succ) (fun i => x i.succ))

/-- Indicator product `∏_{i < n} (1 - (u i)^(p - 1))` over `𝔽_p^n`. -/
def indicatorProd {p : Nat} (hp : 1 < p) : {n : Nat} → VecFp p n → Fp p
  | 0, _ => fOne hp
  | _ + 1, u =>
    fMul (fSub (fOne hp) (fPow hp (u 0) (p - 1))) (indicatorProd hp (fun i => u i.succ))

theorem indicatorProd_zero {p : Nat} (hp : IsPrime p) :
    ∀ {n : Nat} (u : VecFp p n),
      (∀ i : Fin n, u i = fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) →
      indicatorProd (Nat.lt_of_lt_of_le (by decide) hp.1) u =
        fOne (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro u hu
    simp only [indicatorProd]
    rw [hu 0, indicator_eq_one hp, ih (fun i => u i.succ) (fun i => hu i.succ), fOne_mul hp1]

theorem indicatorProd_ne_zero {p : Nat} (hp : IsPrime p) :
    ∀ {n : Nat} (u : VecFp p n),
      (∃ i : Fin n, u i ≠ fZero (Nat.lt_of_lt_of_le (by decide) hp.1)) →
      indicatorProd (Nat.lt_of_lt_of_le (by decide) hp.1) u =
        fZero (Nat.lt_of_lt_of_le (by decide) hp.1) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  intro n
  induction n with
  | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    intro u ⟨i, hi⟩
    simp only [indicatorProd]
    cases i using Fin.cases with
    | zero =>
      rw [indicator_eq_zero hp hi, fZero_mul hp0]
    | succ j =>
      rw [ih (fun k => u k.succ) ⟨j, hi⟩, fMul_zero hp0]

/-! ## Exact 1-Variable Multinomial Expansion of `1 - (x + y + z)^(p - 1)` -/

/-- Trinomial coefficients modulo `p`: `trinomCoeff k a b c` is the coefficient of
    `x^a y^b z^c` in `(x + y + z)^k` for `k < p`. -/
def trinomCoeff {p : Nat} (hp : 1 < p) : Nat → Fin p → Fin p → Fin p → Fp p
  | 0, a, b, c =>
    if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then fOne hp
    else fZero (Nat.lt_trans Nat.zero_lt_one hp)
  | k + 1, a, b, c =>
    let hp0 := Nat.lt_trans Nat.zero_lt_one hp
    let t1 := if h : 0 < a.val then trinomCoeff hp k ⟨a.val - 1, by omega⟩ b c else fZero hp0
    let t2 := if h : 0 < b.val then trinomCoeff hp k a ⟨b.val - 1, by omega⟩ c else fZero hp0
    let t3 := if h : 0 < c.val then trinomCoeff hp k a b ⟨c.val - 1, by omega⟩ else fZero hp0
    fAdd (fAdd t1 t2) t3

theorem trinomCoeff_eq_zero_of_deg_ne {p : Nat} (hp : 1 < p) :
    ∀ (k : Nat) (a b c : Fin p), a.val + b.val + c.val ≠ k →
      trinomCoeff hp k a b c = fZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  intro k
  induction k with
  | zero =>
    intro a b c hne
    simp only [trinomCoeff]
    have hnot : ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0) := by omega
    simp [hnot]
  | succ k ih =>
    intro a b c hne
    simp only [trinomCoeff]
    have h1 : (if h : 0 < a.val then trinomCoeff hp k ⟨a.val - 1, by omega⟩ b c else fZero hp0) = fZero hp0 := by
      split
      · rename_i ha; exact ih ⟨a.val - 1, by omega⟩ b c (by dsimp; omega)
      · rfl
    have h2 : (if h : 0 < b.val then trinomCoeff hp k a ⟨b.val - 1, by omega⟩ c else fZero hp0) = fZero hp0 := by
      split
      · rename_i hb; exact ih a ⟨b.val - 1, by omega⟩ c (by dsimp; omega)
      · rfl
    have h3 : (if h : 0 < c.val then trinomCoeff hp k a b ⟨c.val - 1, by omega⟩ else fZero hp0) = fZero hp0 := by
      split
      · rename_i hc; exact ih a b ⟨c.val - 1, by omega⟩ (by dsimp; omega)
      · rfl
    rw [h1, h2, h3, fAdd_zero hp0, fAdd_zero hp0]

/-- Shifting a sum over `List.finRange p`: if `g (p - 1) = 0`, then
    `∑_{a < p} (if 0 < a then g(a - 1) else 0) * x^a = x * ∑_{a < p} g(a) * x^a`. -/
theorem fSum_shift_pow {p : Nat} (hp : 1 < p) (x : Fp p) (g : Fin p → Fp p)
    (hlast : g ⟨p - 1, by omega⟩ = fZero (Nat.lt_trans Nat.zero_lt_one hp)) :
    fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p)
      (fun a => fMul (if h : 0 < a.val then g ⟨a.val - 1, by omega⟩ else fZero (Nat.lt_trans Nat.zero_lt_one hp))
                     (fPow hp x a.val)) =
    fMul x (fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p)
      (fun a => fMul (g a) (fPow hp x a.val))) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  cases p with
  | zero => omega
  | succ q =>
    -- LHS: peel `0` off `finRange (q + 1) = 0 :: (finRange q).map Fin.succ`
    have hLHS :
        fSum hp0 (List.finRange (q + 1))
          (fun a => fMul (if h : 0 < a.val then g ⟨a.val - 1, by omega⟩ else fZero hp0)
                         (fPow hp x a.val)) =
        fSum hp0 (List.finRange q)
          (fun b => fMul (g ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) (fPow hp x (b.val + 1))) := by
      rw [List.finRange_succ, fSum_cons]
      have hz0 : fMul (if h : 0 < (0 : Fin (q + 1)).val then g ⟨(0 : Fin (q + 1)).val - 1, by omega⟩ else fZero hp0)
                      (fPow hp x (0 : Fin (q + 1)).val) = fZero hp0 := by
        simp [fZero_mul hp0]
      rw [hz0, fZero_add hp0]
      have hmap : ∀ (L : List (Fin q)) (F : Fin (q + 1) → Fp (q + 1)),
          fSum hp0 (L.map Fin.succ) F = fSum hp0 L (fun b => F b.succ) := by
        intro L F
        induction L with
        | nil => rfl
        | cons b bs ih => simp [List.map_cons, fSum_cons, ih]
      rw [hmap]
      apply fSum_congr hp0
      intro b _
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    -- RHS: split `finRange (q + 1) = (finRange q).map Fin.castSucc ++ [Fin.last q]`
    have hRHS :
        fSum hp0 (List.finRange (q + 1)) (fun a => fMul (g a) (fPow hp x a.val)) =
        fSum hp0 (List.finRange q) (fun b => fMul (g ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) (fPow hp x b.val)) := by
      rw [List.finRange_succ_last, fSum_append, fSum_cons, fSum_nil]
      have hlast' : g (Fin.last q) = fZero hp0 := hlast
      rw [hlast', fZero_mul hp0, fAdd_zero hp0, fAdd_zero hp0]
      have hmap : ∀ (L : List (Fin q)) (F : Fin (q + 1) → Fp (q + 1)),
          fSum hp0 (L.map Fin.castSucc) F = fSum hp0 L (fun b => F b.castSucc) := by
        intro L F
        induction L with
        | nil => rfl
        | cons b bs ih => simp [List.map_cons, fSum_cons, ih]
      rw [hmap]
      apply fSum_congr hp0
      intro b _
      rfl
    rw [hLHS, hRHS, ← fSum_mul_left hp0]
    apply fSum_congr hp0
    intro b _
    rw [fPow_succ hp x b.val, ← fMul_assoc, fMul_comm (g _) x, fMul_assoc]

/-- Exact trinomial expansion `(x + y + z)^k = ∑_{a,b,c} trinomCoeff k a b c * x^a * y^b * z^c`
    for every `k < p`. -/
theorem trinom_expansion {p : Nat} (hp : 1 < p) :
    ∀ (k : Nat), k < p → ∀ (x y z : Fp p),
      fPow hp (fAdd (fAdd x y) z) k =
      fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p) (fun a =>
        fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p) (fun b =>
          fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p) (fun c =>
            fMul (trinomCoeff hp k a b c)
                 (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))))) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  intro k
  induction k with
  | zero =>
    intro _ x y z
    rw [fPow_zero]
    symm
    have h0 : (⟨0, hp0⟩ : Fin p) ∈ List.finRange p := List.mem_finRange _
    rw [fSum_single hp0 (List.finRange p) (List.nodup_finRange p) ⟨0, hp0⟩ h0]
    · rw [fSum_single hp0 (List.finRange p) (List.nodup_finRange p) ⟨0, hp0⟩ h0]
      · rw [fSum_single hp0 (List.finRange p) (List.nodup_finRange p) ⟨0, hp0⟩ h0]
        · simp [trinomCoeff, fPow, fMul_one hp]
        · intro c _ hc
          have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [trinomCoeff, hne, fZero_mul hp0]
      · intro b _ hb
        apply fSum_zero hp0; intro c _
        have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [trinomCoeff, hne, fZero_mul hp0]
    · intro a _ ha
      apply fSum_zero hp0; intro b _
      apply fSum_zero hp0; intro c _
      have hne : a.val ≠ 0 := fun h => ha (Fin.ext h)
      simp [trinomCoeff, hne, fZero_mul hp0]
  | succ k ih =>
    intro hk x y z
    have hkp : k < p := Nat.lt_of_succ_lt hk
    rw [fPow_succ, ih hkp x y z, fAdd_mul, fAdd_mul]
    -- Split RHS sum into 3 sums corresponding to `t1`, `t2`, `t3`
    let term1 : Fin p → Fin p → Fin p → Fp p := fun a b c =>
      fMul (if h : 0 < a.val then trinomCoeff hp k ⟨a.val - 1, by omega⟩ b c else fZero hp0)
           (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))
    let term2 : Fin p → Fin p → Fin p → Fp p := fun a b c =>
      fMul (if h : 0 < b.val then trinomCoeff hp k a ⟨b.val - 1, by omega⟩ c else fZero hp0)
           (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))
    let term3 : Fin p → Fin p → Fin p → Fp p := fun a b c =>
      fMul (if h : 0 < c.val then trinomCoeff hp k a b ⟨c.val - 1, by omega⟩ else fZero hp0)
           (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))
    have hsplit :
        fSum hp0 (List.finRange p) (fun a =>
          fSum hp0 (List.finRange p) (fun b =>
            fSum hp0 (List.finRange p) (fun c =>
              fMul (trinomCoeff hp (k + 1) a b c)
                   (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))))) =
        fAdd
          (fAdd
            (fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c => term1 a b c))))
            (fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c => term2 a b c)))))
          (fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c => term3 a b c)))) := by
      have hstep : ∀ a b c,
          fMul (trinomCoeff hp (k + 1) a b c) (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val))) =
          fAdd (fAdd (term1 a b c) (term2 a b c)) (term3 a b c) := by
        intro a b c
        simp only [trinomCoeff, term1, term2, term3, fAdd_mul]
      calc
        _ = fSum hp0 (List.finRange p) (fun a =>
              fSum hp0 (List.finRange p) (fun b =>
                fSum hp0 (List.finRange p) (fun c => fAdd (fAdd (term1 a b c) (term2 a b c)) (term3 a b c)))) :=
          fSum_congr hp0 (fun a _ => fSum_congr hp0 (fun b _ => fSum_congr hp0 (fun c _ => hstep a b c)))
        _ = _ := by
          simp only [fSum_add hp0]
    rw [hsplit]
    -- Show each of the 3 sums equals x*S, y*S, z*S via `fSum_shift_pow`!
    have hS1 :
        fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c => term1 a b c))) =
        fMul x (fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c =>
          fMul (trinomCoeff hp k a b c) (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val))))))) := by
      rw [fSum_swap hp0 (List.finRange p) (List.finRange p)]
      have hr : fMul x (fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c =>
          fMul (trinomCoeff hp k a b c) (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val))))))) =
          fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c =>
            fMul (fMul x (fSum hp0 (List.finRange p) (fun a => fMul (trinomCoeff hp k a b c) (fPow hp x a.val))))
                 (fMul (fPow hp y b.val) (fPow hp z c.val)))) := by
        rw [fSum_swap hp0 (List.finRange p) (List.finRange p), ← fSum_mul_left hp0]
        apply fSum_congr hp0; intro b _
        rw [fSum_swap hp0 (List.finRange p) (List.finRange p), ← fSum_mul_left hp0]
        apply fSum_congr hp0; intro c _
        rw [fMul_assoc x, ← fSum_mul_right hp0, ← fSum_mul_left hp0, ← fSum_mul_left hp0]
        apply fSum_congr hp0; intro a _
        rw [fMul_assoc (trinomCoeff hp k a b c)]
      rw [hr]
      apply fSum_congr hp0; intro b _
      rw [fSum_swap hp0 (List.finRange p) (List.finRange p)]
      apply fSum_congr hp0; intro c _
      have hlast : trinomCoeff hp k ⟨p - 1, by omega⟩ b c = fZero hp0 :=
        trinomCoeff_eq_zero_of_deg_ne hp k ⟨p - 1, by omega⟩ b c (by dsimp; omega)
      have hsh := fSum_shift_pow hp x (fun a => trinomCoeff hp k a b c) hlast
      rw [← hsh, ← fSum_mul_right hp0]
      apply fSum_congr hp0; intro a _
      simp only [term1, fMul_assoc]
    have hS2 :
        fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c => term2 a b c))) =
        fMul y (fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c =>
          fMul (trinomCoeff hp k a b c) (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val))))))) := by
      rw [← fSum_mul_left hp0]
      apply fSum_congr hp0; intro a _
      rw [fSum_swap hp0 (List.finRange p) (List.finRange p)]
      have hr : fMul y (fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c =>
          fMul (trinomCoeff hp k a b c) (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))))) =
          fSum hp0 (List.finRange p) (fun c =>
            fMul (fMul y (fSum hp0 (List.finRange p) (fun b => fMul (trinomCoeff hp k a b c) (fPow hp y b.val))))
                 (fMul (fPow hp x a.val) (fPow hp z c.val))) := by
        rw [fSum_swap hp0 (List.finRange p) (List.finRange p), ← fSum_mul_left hp0]
        apply fSum_congr hp0; intro c _
        rw [fMul_assoc y, ← fSum_mul_right hp0, ← fSum_mul_left hp0, ← fSum_mul_left hp0]
        apply fSum_congr hp0; intro b _
        congr 1
        rw [fMul_assoc (trinomCoeff hp k a b c), ← fMul_assoc (fPow hp x a.val) (fPow hp y b.val),
            fMul_comm (fPow hp x a.val) (fPow hp y b.val), fMul_assoc (fPow hp y b.val),
            ← fMul_assoc (trinomCoeff hp k a b c)]
      rw [hr]
      apply fSum_congr hp0; intro c _
      have hlast : trinomCoeff hp k a ⟨p - 1, by omega⟩ c = fZero hp0 :=
        trinomCoeff_eq_zero_of_deg_ne hp k a ⟨p - 1, by omega⟩ c (by dsimp; omega)
      have hsh := fSum_shift_pow hp y (fun b => trinomCoeff hp k a b c) hlast
      rw [← hsh, ← fSum_mul_right hp0]
      apply fSum_congr hp0; intro b _
      simp only [term2]
      rw [fMul_assoc, ← fMul_assoc (fPow hp y b.val) (fPow hp x a.val),
          fMul_comm (fPow hp y b.val) (fPow hp x a.val), fMul_assoc (fPow hp x a.val)]
    have hS3 :
        fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c => term3 a b c))) =
        fMul z (fSum hp0 (List.finRange p) (fun a => fSum hp0 (List.finRange p) (fun b => fSum hp0 (List.finRange p) (fun c =>
          fMul (trinomCoeff hp k a b c) (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val))))))) := by
      rw [← fSum_mul_left hp0]
      apply fSum_congr hp0; intro a _
      rw [← fSum_mul_left hp0]
      apply fSum_congr hp0; intro b _
      have hlast : trinomCoeff hp k a b ⟨p - 1, by omega⟩ = fZero hp0 :=
        trinomCoeff_eq_zero_of_deg_ne hp k a b ⟨p - 1, by omega⟩ (by dsimp; omega)
      have hsh := fSum_shift_pow hp z (fun c => trinomCoeff hp k a b c) hlast
      have hL : fSum hp0 (List.finRange p) (fun c => term3 a b c) =
          fMul (fSum hp0 (List.finRange p) (fun c =>
            fMul (if h : 0 < c.val then trinomCoeff hp k a b ⟨c.val - 1, by omega⟩ else fZero hp0) (fPow hp z c.val)))
               (fMul (fPow hp x a.val) (fPow hp y b.val)) := by
        rw [← fSum_mul_right hp0]
        apply fSum_congr hp0; intro c _
        simp only [term3]
        rw [fMul_assoc, fMul_comm (fPow hp z c.val), fMul_assoc (fPow hp x a.val)]
      rw [hL, hsh, fMul_assoc z, ← fSum_mul_right hp0, ← fSum_mul_left hp0, ← fSum_mul_left hp0]
      apply fSum_congr hp0; intro c _
      congr 1
      rw [fMul_assoc, fMul_comm (fPow hp z c.val), fMul_assoc (fPow hp x a.val)]
    rw [hS1, hS2, hS3]

/-- Coefficients of the 1-variable indicator polynomial `1 - (x + y + z)^(p - 1)`. -/
def indCoeff1 {p : Nat} (hp : 1 < p) (a b c : Fin p) : Fp p :=
  let base := fNeg (trinomCoeff hp (p - 1) a b c)
  if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then fAdd (fOne hp) base else base

theorem indCoeff1_zero_of_deg_gt {p : Nat} (hp : 1 < p) (a b c : Fin p)
    (hgt : p - 1 < a.val + b.val + c.val) :
    indCoeff1 hp a b c = fZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  unfold indCoeff1
  have hnot0 : ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0) := by omega
  simp only [hnot0, ↓reduceIte]
  rw [trinomCoeff_eq_zero_of_deg_ne hp (p - 1) a b c (by omega), fNeg_zero hp0]

theorem one_var_indicator_expansion {p : Nat} (hp : 1 < p) (x y z : Fp p) :
    fSub (fOne hp) (fPow hp (fAdd (fAdd x y) z) (p - 1)) =
    fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p) (fun a =>
      fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p) (fun b =>
        fSum (Nat.lt_trans Nat.zero_lt_one hp) (List.finRange p) (fun c =>
          fMul (indCoeff1 hp a b c)
               (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))))) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have h0 : (⟨0, hp0⟩ : Fin p) ∈ List.finRange p := List.mem_finRange _
  -- Write `1` as the `(0,0,0)` delta sum and `-(x+y+z)^(p-1)` via `trinom_expansion`
  let delta : Fin p → Fin p → Fin p → Fp p := fun a b c =>
    if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then fOne hp else fZero hp0
  have hOne : fOne hp =
      fSum hp0 (List.finRange p) (fun a =>
        fSum hp0 (List.finRange p) (fun b =>
          fSum hp0 (List.finRange p) (fun c =>
            fMul (delta a b c) (fMul (fPow hp x a.val) (fMul (fPow hp y b.val) (fPow hp z c.val)))))) := by
    symm
    rw [fSum_single hp0 (List.finRange p) (List.nodup_finRange p) ⟨0, hp0⟩ h0]
    · rw [fSum_single hp0 (List.finRange p) (List.nodup_finRange p) ⟨0, hp0⟩ h0]
      · rw [fSum_single hp0 (List.finRange p) (List.nodup_finRange p) ⟨0, hp0⟩ h0]
        · simp [delta, fPow, fMul_one hp]
        · intro c _ hc; have : c.val ≠ 0 := fun h => hc (Fin.ext h); simp [delta, this, fZero_mul hp0]
      · intro b _ hb; apply fSum_zero hp0; intro c _; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [delta, this, fZero_mul hp0]
    · intro a _ ha; apply fSum_zero hp0; intro b _; apply fSum_zero hp0; intro c _; have : a.val ≠ 0 := fun h => ha (Fin.ext h); simp [delta, this, fZero_mul hp0]
  have hTri := trinom_expansion hp (p - 1) (by omega) x y z
  unfold fSub
  rw [hOne, hTri]
  -- Negate a sum = sum of negations
  have hNegSum : ∀ {α : Type} (L : List α) (f : α → Fp p),
      fNeg (fSum hp0 L f) = fSum hp0 L (fun i => fNeg (f i)) := by
    intro α L f
    induction L with
    | nil => simp [fSum, fNeg_zero hp0]
    | cons u us ih => rw [fSum_cons, fSum_cons, fNeg_add_dist hp0, ih]
  rw [hNegSum, ← fSum_add hp0]
  apply fSum_congr hp0; intro a _
  rw [hNegSum, ← fSum_add hp0]
  apply fSum_congr hp0; intro b _
  rw [hNegSum, ← fSum_add hp0]
  apply fSum_congr hp0; intro c _
  rw [← fNeg_mul hp0, ← fAdd_mul]
  congr 1
  unfold indCoeff1 delta
  split
  · rfl
  · rw [fZero_add hp0]

/-! ## Multi-Variable Expansion Over `𝔽_p^n` -/

/-- Product coefficient `c_N(α, β, γ) = ∏_{i < n} indCoeff1 (α i) (β i) (γ i)`. -/
def indCoeffN {p : Nat} (hp : 1 < p) :
    {n : Nat} → (Fin n → Fin p) → (Fin n → Fin p) → (Fin n → Fin p) → Fp p
  | 0, _, _, _ => fOne hp
  | _ + 1, α, β, γ =>
    fMul (indCoeff1 hp (α 0) (β 0) (γ 0))
         (indCoeffN hp (fun i => α i.succ) (fun i => β i.succ) (fun i => γ i.succ))

theorem indCoeffN_zero_of_deg_gt {p : Nat} (hp : 1 < p) :
    ∀ {n : Nat} (α β γ : Fin n → Fin p),
      (p - 1) * n < monomDeg α + monomDeg β + monomDeg γ →
      indCoeffN hp α β γ = fZero (Nat.lt_trans Nat.zero_lt_one hp) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  intro n
  induction n with
  | zero => intro α β γ hgt; simp [monomDeg] at hgt
  | succ n ih =>
    intro α β γ hgt
    simp only [monomDeg] at hgt
    simp only [indCoeffN]
    by_cases h0 : p - 1 < (α 0).val + (β 0).val + (γ 0).val
    · rw [indCoeff1_zero_of_deg_gt hp (α 0) (β 0) (γ 0) h0, fZero_mul hp0]
    · have htail : (p - 1) * n <
          monomDeg (fun i => α i.succ) + monomDeg (fun i => β i.succ) + monomDeg (fun i => γ i.succ) := by
        rw [Nat.mul_succ] at hgt; omega
      rw [ih (fun i => α i.succ) (fun i => β i.succ) (fun i => γ i.succ) htail, fMul_zero hp0]

theorem fSum_flatMap {p : Nat} (hp : 0 < p) {α β : Type} (L : List α) (g : α → List β) (f : β → Fp p) :
    fSum hp (L.flatMap g) f = fSum hp L (fun a => fSum hp (g a) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, fSum_append hp, fSum_cons, ih]

theorem fSum_map {p : Nat} (hp : 0 < p) {α β : Type} (L : List α) (g : α → β) (f : β → Fp p) :
    fSum hp (L.map g) f = fSum hp L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, fSum_cons, fSum_cons, ih]

/-- **Multi-Variable Indicator Expansion (`multi_var_indicator_expansion`):**
    `∏_{l < n} (1 - (x_l + y_l + z_l)^(p-1)) = ∑_{α,β,γ} indCoeffN α β γ * x^α * y^β * z^γ`. -/
theorem multi_var_indicator_expansion {p : Nat} (hp : 1 < p) :
    ∀ {n : Nat} (x y z : VecFp p n),
      indicatorProd hp (vAdd (vAdd x y) z) =
      fSum (Nat.lt_trans Nat.zero_lt_one hp) (allTuples p n) (fun α =>
        fSum (Nat.lt_trans Nat.zero_lt_one hp) (allTuples p n) (fun β =>
          fSum (Nat.lt_trans Nat.zero_lt_one hp) (allTuples p n) (fun γ =>
            fMul (indCoeffN hp α β γ)
                 (fMul (evalMonom hp α x) (fMul (evalMonom hp β y) (evalMonom hp γ z)))))) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  intro n
  induction n with
  | zero =>
    intro x y z
    simp [indicatorProd, allTuples, fSum, indCoeffN, evalMonom, fMul_one hp, fAdd_zero hp0]
  | succ n ih =>
    intro x y z
    change fMul (fSub (fOne hp) (fPow hp (fAdd (fAdd (x 0) (y 0)) (z 0)) (p - 1)))
                (indicatorProd hp (vAdd (vAdd (fun i => x i.succ) (fun i => y i.succ)) (fun i => z i.succ))) = _
    rw [one_var_indicator_expansion hp (x 0) (y 0) (z 0),
        ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)]
    -- Expand `allTuples p (n + 1)` on RHS using `fSum_flatMap` and `fSum_map`
    symm
    have hexp :
        fSum hp0 (allTuples p (n + 1)) (fun α =>
          fSum hp0 (allTuples p (n + 1)) (fun β =>
            fSum hp0 (allTuples p (n + 1)) (fun γ =>
              fMul (indCoeffN hp α β γ)
                   (fMul (evalMonom hp α x) (fMul (evalMonom hp β y) (evalMonom hp γ z)))))) =
        fSum hp0 (List.finRange p) (fun a =>
          fSum hp0 (allTuples p n) (fun α' =>
            fSum hp0 (List.finRange p) (fun b =>
              fSum hp0 (allTuples p n) (fun β' =>
                fSum hp0 (List.finRange p) (fun c =>
                  fSum hp0 (allTuples p n) (fun γ' =>
                    fMul (fMul (indCoeff1 hp a b c)
                               (fMul (fPow hp (x 0) a.val) (fMul (fPow hp (y 0) b.val) (fPow hp (z 0) c.val))))
                         (fMul (indCoeffN hp α' β' γ')
                               (fMul (evalMonom hp α' (fun i => x i.succ))
                                     (fMul (evalMonom hp β' (fun i => y i.succ))
                                           (evalMonom hp γ' (fun i => z i.succ))))))))))) := by
      simp only [allTuples, fSum_flatMap hp0, fSum_map hp0]
      apply fSum_congr hp0; intro a _
      apply fSum_congr hp0; intro α' _
      apply fSum_congr hp0; intro b _
      apply fSum_congr hp0; intro β' _
      apply fSum_congr hp0; intro c _
      apply fSum_congr hp0; intro γ' _
      simp only [indCoeffN, evalMonom, Fin.cases_zero, Fin.cases_succ]
      -- Commutative-associative shuffle of 8 factors in `𝔽_p`:
      let A1 := indCoeff1 hp a b c
      let A2 := indCoeffN hp α' β' γ'
      let X1 := fPow hp (x 0) a.val
      let X2 := evalMonom hp α' (fun i => x i.succ)
      let Y1 := fPow hp (y 0) b.val
      let Y2 := evalMonom hp β' (fun i => y i.succ)
      let Z1 := fPow hp (z 0) c.val
      let Z2 := evalMonom hp γ' (fun i => z i.succ)
      change fMul (fMul A1 A2) (fMul (fMul X1 X2) (fMul (fMul Y1 Y2) (fMul Z1 Z2))) =
             fMul (fMul A1 (fMul X1 (fMul Y1 Z1))) (fMul A2 (fMul X2 (fMul Y2 Z2)))
      have shuf4 (p1 p2 q1 q2 : Fp p) :
          fMul (fMul p1 p2) (fMul q1 q2) = fMul (fMul p1 q1) (fMul p2 q2) := by
        rw [fMul_assoc p1 p2, ← fMul_assoc p2 q1, fMul_comm p2 q1, fMul_assoc q1 p2, ← fMul_assoc p1]
      rw [shuf4 Y1 Y2 Z1 Z2, shuf4 X1 X2 (fMul Y1 Z1) (fMul Y2 Z2), shuf4 A1 A2]
    rw [hexp]
    -- Factor out the head sums from the tail sums!
    have hpull :
        ∀ (S_tail : Fp p),
        S_tail = fSum hp0 (allTuples p n) (fun α' =>
          fSum hp0 (allTuples p n) (fun β' =>
            fSum hp0 (allTuples p n) (fun γ' =>
              fMul (indCoeffN hp α' β' γ')
                   (fMul (evalMonom hp α' (fun i => x i.succ))
                         (fMul (evalMonom hp β' (fun i => y i.succ))
                               (evalMonom hp γ' (fun i => z i.succ))))))) →
        fSum hp0 (List.finRange p) (fun a =>
          fSum hp0 (allTuples p n) (fun α' =>
            fSum hp0 (List.finRange p) (fun b =>
              fSum hp0 (allTuples p n) (fun β' =>
                fSum hp0 (List.finRange p) (fun c =>
                  fSum hp0 (allTuples p n) (fun γ' =>
                    fMul (fMul (indCoeff1 hp a b c)
                               (fMul (fPow hp (x 0) a.val) (fMul (fPow hp (y 0) b.val) (fPow hp (z 0) c.val))))
                         (fMul (indCoeffN hp α' β' γ')
                               (fMul (evalMonom hp α' (fun i => x i.succ))
                                     (fMul (evalMonom hp β' (fun i => y i.succ))
                                           (evalMonom hp γ' (fun i => z i.succ))))))))))) =
        fMul (fSum hp0 (List.finRange p) (fun a =>
                fSum hp0 (List.finRange p) (fun b =>
                  fSum hp0 (List.finRange p) (fun c =>
                    fMul (indCoeff1 hp a b c)
                         (fMul (fPow hp (x 0) a.val) (fMul (fPow hp (y 0) b.val) (fPow hp (z 0) c.val)))))))
             S_tail := by
      intro S_tail hS
      rw [← fSum_mul_right hp0]
      apply fSum_congr hp0; intro a _
      rw [fSum_swap hp0 (allTuples p n) (List.finRange p), ← fSum_mul_right hp0]
      apply fSum_congr hp0; intro b _
      have hswap2 :
          fSum hp0 (allTuples p n) (fun α' =>
            fSum hp0 (allTuples p n) (fun β' =>
              fSum hp0 (List.finRange p) (fun c =>
                fSum hp0 (allTuples p n) (fun γ' =>
                  fMul (fMul (indCoeff1 hp a b c)
                             (fMul (fPow hp (x 0) a.val) (fMul (fPow hp (y 0) b.val) (fPow hp (z 0) c.val))))
                       (fMul (indCoeffN hp α' β' γ')
                             (fMul (evalMonom hp α' (fun i => x i.succ))
                                   (fMul (evalMonom hp β' (fun i => y i.succ))
                                         (evalMonom hp γ' (fun i => z i.succ))))))))) =
          fSum hp0 (List.finRange p) (fun c =>
            fMul (fMul (indCoeff1 hp a b c)
                       (fMul (fPow hp (x 0) a.val) (fMul (fPow hp (y 0) b.val) (fPow hp (z 0) c.val))))
                 S_tail) := by
        have step1 :
            fSum hp0 (allTuples p n) (fun α' =>
              fSum hp0 (allTuples p n) (fun β' =>
                fSum hp0 (List.finRange p) (fun c =>
                  fSum hp0 (allTuples p n) (fun γ' =>
                    fMul (fMul (indCoeff1 hp a b c)
                               (fMul (fPow hp (x 0) a.val) (fMul (fPow hp (y 0) b.val) (fPow hp (z 0) c.val))))
                         (fMul (indCoeffN hp α' β' γ')
                               (fMul (evalMonom hp α' (fun i => x i.succ))
                                     (fMul (evalMonom hp β' (fun i => y i.succ))
                                           (evalMonom hp γ' (fun i => z i.succ))))))))) =
            fSum hp0 (allTuples p n) (fun α' =>
              fSum hp0 (List.finRange p) (fun c =>
                fSum hp0 (allTuples p n) (fun β' =>
                  fSum hp0 (allTuples p n) (fun γ' =>
                    fMul (fMul (indCoeff1 hp a b c)
                               (fMul (fPow hp (x 0) a.val) (fMul (fPow hp (y 0) b.val) (fPow hp (z 0) c.val))))
                         (fMul (indCoeffN hp α' β' γ')
                               (fMul (evalMonom hp α' (fun i => x i.succ))
                                     (fMul (evalMonom hp β' (fun i => y i.succ))
                                           (evalMonom hp γ' (fun i => z i.succ))))))))) :=
          fSum_congr hp0 (fun α' _ => fSum_swap hp0 (allTuples p n) (List.finRange p) _)
        rw [step1, fSum_swap hp0 (allTuples p n) (List.finRange p)]
        apply fSum_congr hp0; intro c _
        rw [hS, ← fSum_mul_left hp0]
        apply fSum_congr hp0; intro α' _
        rw [← fSum_mul_left hp0]
        apply fSum_congr hp0; intro β' _
        rw [← fSum_mul_left hp0]
      rw [hswap2, fSum_mul_right hp0]
    exact hpull _ rfl

/-! ## Master Theorems: Blasiak Tri-Colored Sum-Free & Ellenberg–Gijswijt (All Primes!) -/

theorem fSum_finRange_get {p : Nat} (hp : 0 < p) {α : Type} (L : List α) (f : α → Fp p) :
    fSum hp (List.finRange L.length) (fun i => f (L.get i)) = fSum hp L f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change fSum hp (List.finRange (xs.length + 1)) (fun i => f ((x :: xs).get i)) = fSum hp (x :: xs) f
    rw [List.finRange_succ, fSum_cons, fSum_cons]
    congr 1
    rw [fSum_map hp]
    exact ih

/-- **Master Theorem A (Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans 2017, ALL primes `p ≥ 2`, ALL `n ≥ 1`):**
    If `(a i, b i, c i)_{i < M}` in `(𝔽_p^n)^3` satisfy `a i + b j + c k = 0 ↔ i = j ∧ j = k`,
    then `M ≤ 3 * mCount p n ((p - 1) * n / 3)`. -/
theorem tricolored_sumfree_bound {p n M : Nat} (hp : IsPrime p)
    (a b c : Fin M → VecFp p n)
    (hdiag : ∀ i : Fin M, vAdd (vAdd (a i) (b i)) (c i) = vZero (Nat.lt_of_lt_of_le (by decide) hp.1))
    (hoff : ∀ i j k : Fin M, ¬(i = j ∧ j = k) →
      vAdd (vAdd (a i) (b j)) (c k) ≠ vZero (Nat.lt_of_lt_of_le (by decide) hp.1)) :
    M ≤ 3 * mCount p n ((p - 1) * n / 3) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  let d := (p - 1) * n / 3
  let Llow := lowMonoms p n d
  let R := Llow.length
  let T : Fin M → Fin M → Fin M → Fp p := fun i j k =>
    indicatorProd hp1 (vAdd (vAdd (a i) (b j)) (c k))
  -- Slice 1: `monomDeg α ≤ d`
  let f1 : Fin R → Fin M → Fp p := fun r i => evalMonom hp1 (Llow.get r) (a i)
  let G1 : Fin R → Fin M → Fin M → Fp p := fun r j k =>
    fSum hp0 (allTuples p n) (fun β =>
      fSum hp0 (allTuples p n) (fun γ =>
        fMul (indCoeffN hp1 (Llow.get r) β γ)
             (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k)))))
  -- Slice 2: `monomDeg α > d ∧ monomDeg β ≤ d`
  let f2 : Fin R → Fin M → Fp p := fun s j => evalMonom hp1 (Llow.get s) (b j)
  let G2 : Fin R → Fin M → Fin M → Fp p := fun s i k =>
    fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
      fSum hp0 (allTuples p n) (fun γ =>
        fMul (indCoeffN hp1 α (Llow.get s) γ)
             (fMul (evalMonom hp1 α (a i)) (evalMonom hp1 γ (c k)))))
  -- Slice 3: `monomDeg α > d ∧ monomDeg β > d ∧ monomDeg γ ≤ d`
  let f3 : Fin R → Fin M → Fp p := fun t k => evalMonom hp1 (Llow.get t) (c k)
  let G3 : Fin R → Fin M → Fin M → Fp p := fun t i j =>
    fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
      fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
        fMul (indCoeffN hp1 α β (Llow.get t))
             (fMul (evalMonom hp1 α (a i)) (evalMonom hp1 β (b j)))))
  have hbound : M ≤ R + R + R := by
    apply tao_slice_rank_lemma hp T _ _ f1 G1 f2 G2 f3 G3
    · -- Decomposition identity for every `(i, j, k)`!
      intro i j k
      dsimp only [T]
      rw [multi_var_indicator_expansion hp1 (a i) (b j) (c k)]
      -- Helper: split any `fSum L F` by predicate `pred`
      have fSum_split : ∀ {α : Type} (L : List α) (pred : α → Bool) (F : α → Fp p),
          fSum hp0 L F = fAdd (fSum hp0 (L.filter pred) F) (fSum hp0 (L.filter (fun u => !pred u)) F) := by
        intro α L pred F
        induction L with
        | nil => simp [fSum, fAdd_zero hp0]
        | cons u us ih =>
          rw [List.filter_cons, List.filter_cons]
          cases hpu : pred u with
          | true =>
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, fSum_cons, ih, fAdd_assoc]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, fSum_cons, ih]
            rw [← fAdd_assoc, fAdd_comm (F u), fAdd_assoc]
      have hnot_le_eq_gt : ∀ (e : Fin n → Fin p),
          (!decide (monomDeg e ≤ d)) = decide (d < monomDeg e) := by
        intro e
        by_cases h : monomDeg e ≤ d
        · have hng : ¬(d < monomDeg e) := by omega
          simp [h, hng]
        · have hg : d < monomDeg e := by omega
          simp [h, hg]
      have hfilt_neg :
          (allTuples p n).filter (fun e => !decide (monomDeg e ≤ d)) =
          (allTuples p n).filter (fun e => decide (d < monomDeg e)) := by
        congr 1; funext e; exact hnot_le_eq_gt e
      -- Split outer `α` sum: `deg α ≤ d` vs `deg α > d`
      rw [fSum_split (allTuples p n) (fun α => decide (monomDeg α ≤ d)), hfilt_neg]
      -- On `deg α > d`, split `β` sum: `deg β ≤ d` vs `deg β > d`
      have hmid :
          fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
            fSum hp0 (allTuples p n) (fun β =>
              fSum hp0 (allTuples p n) (fun γ =>
                fMul (indCoeffN hp1 α β γ)
                     (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) =
          fAdd
            (fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
              fSum hp0 Llow (fun β =>
                fSum hp0 (allTuples p n) (fun γ =>
                  fMul (indCoeffN hp1 α β γ)
                       (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))))
            (fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
              fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
                fSum hp0 (allTuples p n) (fun γ =>
                  fMul (indCoeffN hp1 α β γ)
                       (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k)))))))) := by
        rw [← fSum_add hp0]
        apply fSum_congr hp0; intro α _
        rw [fSum_split (allTuples p n) (fun β => decide (monomDeg β ≤ d)), hfilt_neg]
        rfl
      rw [hmid, ← fAdd_assoc]
      -- On `deg α > d` and `deg β > d`, terms with `deg γ > d` vanish by pigeonhole!
      have htail :
          fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
            fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
              fSum hp0 (allTuples p n) (fun γ =>
                fMul (indCoeffN hp1 α β γ)
                     (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) =
          fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
            fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
              fSum hp0 Llow (fun γ =>
                fMul (indCoeffN hp1 α β γ)
                     (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) := by
        apply fSum_congr hp0; intro α hα
        apply fSum_congr hp0; intro β hβ
        have hαgt : d < monomDeg α := by
          simp only [List.mem_filter, decide_eq_true_eq] at hα; exact hα.2
        have hβgt : d < monomDeg β := by
          simp only [List.mem_filter, decide_eq_true_eq] at hβ; exact hβ.2
        apply fSum_filter_eq hp0 (allTuples p n) (fun γ => decide (monomDeg γ ≤ d))
        intro γ _ hγf
        have hγgt : d < monomDeg γ := by
          simp only [decide_eq_false_iff_not] at hγf; omega
        have hsumgt : (p - 1) * n < monomDeg α + monomDeg β + monomDeg γ := by
          have hd : 3 * (d + 1) > (p - 1) * n := by dsimp [d]; omega
          omega
        rw [indCoeffN_zero_of_deg_gt hp1 α β γ hsumgt, fZero_mul hp0]
      rw [htail]
      -- Match each of the 3 parts to `fSum (finRange R)` of `f1*G1`, `f2*G2`, `f3*G3`!
      have hP1 :
          fSum hp0 Llow (fun α =>
            fSum hp0 (allTuples p n) (fun β =>
              fSum hp0 (allTuples p n) (fun γ =>
                fMul (indCoeffN hp1 α β γ)
                     (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) =
          fSum hp0 (List.finRange R) (fun r => fMul (f1 r i) (G1 r j k)) := by
        rw [fSum_finRange_get hp0 Llow (fun α =>
          fMul (evalMonom hp1 α (a i))
               (fSum hp0 (allTuples p n) (fun β =>
                 fSum hp0 (allTuples p n) (fun γ =>
                   fMul (indCoeffN hp1 α β γ)
                        (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k)))))))]
        apply fSum_congr hp0; intro α _
        rw [← fSum_mul_left hp0]
        apply fSum_congr hp0; intro β _
        rw [← fSum_mul_left hp0]
        apply fSum_congr hp0; intro γ _
        let C := indCoeffN hp1 α β γ
        let X := evalMonom hp1 α (a i)
        let Y := evalMonom hp1 β (b j)
        let Z := evalMonom hp1 γ (c k)
        change fMul C (fMul X (fMul Y Z)) = fMul X (fMul C (fMul Y Z))
        rw [← fMul_assoc C X, fMul_comm C X, fMul_assoc X C]
      have hP2 :
          fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
            fSum hp0 Llow (fun β =>
              fSum hp0 (allTuples p n) (fun γ =>
                fMul (indCoeffN hp1 α β γ)
                     (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) =
          fSum hp0 (List.finRange R) (fun s => fMul (f2 s j) (G2 s i k)) := by
        rw [fSum_swap hp0 _ Llow]
        rw [fSum_finRange_get hp0 Llow (fun β =>
          fMul (evalMonom hp1 β (b j))
               (fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
                 fSum hp0 (allTuples p n) (fun γ =>
                   fMul (indCoeffN hp1 α β γ)
                        (fMul (evalMonom hp1 α (a i)) (evalMonom hp1 γ (c k)))))))]
        apply fSum_congr hp0; intro β _
        rw [← fSum_mul_left hp0]
        apply fSum_congr hp0; intro α _
        rw [← fSum_mul_left hp0]
        apply fSum_congr hp0; intro γ _
        let C := indCoeffN hp1 α β γ
        let X := evalMonom hp1 α (a i)
        let Y := evalMonom hp1 β (b j)
        let Z := evalMonom hp1 γ (c k)
        change fMul C (fMul X (fMul Y Z)) = fMul Y (fMul C (fMul X Z))
        rw [← fMul_assoc X Y Z, fMul_comm X Y, fMul_assoc Y X Z, ← fMul_assoc C Y, fMul_comm C Y, fMul_assoc Y C]
      have hP3 :
          fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
            fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
              fSum hp0 Llow (fun γ =>
                fMul (indCoeffN hp1 α β γ)
                     (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) =
          fSum hp0 (List.finRange R) (fun t => fMul (f3 t k) (G3 t i j)) := by
        have hsw :
            fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
              fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
                fSum hp0 Llow (fun γ =>
                  fMul (indCoeffN hp1 α β γ)
                       (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) =
            fSum hp0 Llow (fun γ =>
              fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
                fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
                  fMul (indCoeffN hp1 α β γ)
                       (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))) := by
          have s1 := fSum_congr hp0 (L := (allTuples p n).filter (fun α => decide (d < monomDeg α)))
            (fun α _ => fSum_swap hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) Llow
              (fun β γ => fMul (indCoeffN hp1 α β γ)
                (fMul (evalMonom hp1 α (a i)) (fMul (evalMonom hp1 β (b j)) (evalMonom hp1 γ (c k))))))
          rw [s1, fSum_swap hp0 _ Llow]
        rw [hsw]
        rw [fSum_finRange_get hp0 Llow (fun γ =>
          fMul (evalMonom hp1 γ (c k))
               (fSum hp0 ((allTuples p n).filter (fun α => decide (d < monomDeg α))) (fun α =>
                 fSum hp0 ((allTuples p n).filter (fun β => decide (d < monomDeg β))) (fun β =>
                   fMul (indCoeffN hp1 α β γ)
                        (fMul (evalMonom hp1 α (a i)) (evalMonom hp1 β (b j)))))))]
        apply fSum_congr hp0; intro γ _
        rw [← fSum_mul_left hp0]
        apply fSum_congr hp0; intro α _
        rw [← fSum_mul_left hp0]
        apply fSum_congr hp0; intro β _
        let C := indCoeffN hp1 α β γ
        let X := evalMonom hp1 α (a i)
        let Y := evalMonom hp1 β (b j)
        let Z := evalMonom hp1 γ (c k)
        change fMul C (fMul X (fMul Y Z)) = fMul Z (fMul C (fMul X Y))
        rw [fMul_comm Y Z, ← fMul_assoc X Z Y, fMul_comm X Z, fMul_assoc Z X Y,
            ← fMul_assoc C Z, fMul_comm C Z, fMul_assoc Z C]
      have hadd : ∀ {u1 u2 v1 v2 : Fp p}, u1 = u2 → v1 = v2 → fAdd u1 v1 = fAdd u2 v2 := by
        intro u1 u2 v1 v2 h1 h2; rw [h1, h2]
      exact hadd (hadd hP1 hP2) hP3
    · -- Diagonal entries equal `1 ≠ 0`
      intro i
      dsimp only [T]
      rw [indicatorProd_zero hp _ (fun l => congrFun (hdiag i) l)]
      intro h0
      have : (1 : Nat) = 0 := congrArg Fin.val h0
      omega
    · -- Off-diagonal entries equal `0`
      intro i j k hne
      dsimp only [T]
      have hnz := hoff i j k hne
      -- Constructively extract a nonzero coordinate via `(List.finRange n).find?`!
      have hex : ∃ l : Fin n, vAdd (vAdd (a i) (b j)) (c k) l ≠ fZero hp0 := by
        cases hf : (List.finRange n).find? (fun l => vAdd (vAdd (a i) (b j)) (c k) l != fZero hp0) with
        | some l =>
          have hb := List.find?_some hf
          simp only [bne_iff_ne, ne_eq] at hb
          exact ⟨l, hb⟩
        | none =>
          exfalso
          apply hnz
          funext l
          have h := List.find?_eq_none.mp hf l (List.mem_finRange l)
          by_cases hz : vAdd (vAdd (a i) (b j)) (c k) l = fZero hp0
          · exact hz
          · exfalso; exact h (by simp [hz])
      exact indicatorProd_ne_zero hp _ hex
  change M ≤ 3 * R
  omega

/-- **Master Theorem B (Ellenberg–Gijswijt 2017, *Annals of Math.*, Theorem 4 — ALL primes `p`, ALL `n`):**
    Let `c1, c2, c3 ∈ 𝔽_p^×` satisfy `c1 + c2 + c3 = 0`. If `A : List (VecFp p n)` has no
    duplicates and contains no `(x, y, z) ∈ A^3` (not all equal) with `c1*x + c2*y + c3*z = 0`,
    then `A.length ≤ 3 * mCount p n ((p - 1) * n / 3)`. -/
theorem ellenberg_gijswijt_linear_eq {p n : Nat} (hp : IsPrime p)
    (c1 c2 c3 : Fp p)
    (hsum0 : fAdd (fAdd c1 c2) c3 = fZero (Nat.lt_of_lt_of_le (by decide) hp.1))
    (A : List (VecFp p n)) (hnd : A.Nodup)
    (hfree : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      vAdd (vAdd (vScale c1 x) (vScale c2 y)) (vScale c3 z) =
        vZero (Nat.lt_of_lt_of_le (by decide) hp.1) → x = y ∧ y = z) :
    A.length ≤ 3 * mCount p n ((p - 1) * n / 3) := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  let a : Fin A.length → VecFp p n := fun i => vScale c1 (A.get i)
  let b : Fin A.length → VecFp p n := fun i => vScale c2 (A.get i)
  let c : Fin A.length → VecFp p n := fun i => vScale c3 (A.get i)
  apply tricolored_sumfree_bound hp a b c
  · intro i
    funext l
    simp only [a, b, c, vAdd, vScale, vZero]
    rw [← fAdd_mul, ← fAdd_mul, hsum0, fZero_mul hp0]
  · intro i j k hne heq
    have hxy := hfree (A.get i) (List.get_mem A i) (A.get j) (List.get_mem A j)
      (A.get k) (List.get_mem A k) heq
    have hinj : ∀ r s : Fin A.length, A.get r = A.get s → r = s := by
      have aux : ∀ (L : List (VecFp p n)), L.Nodup → ∀ r s : Fin L.length, L.get r = L.get s → r = s := by
        intro L
        induction L with
        | nil => intro _ r; exact Fin.elim0 r
        | cons u us ih =>
          intro hndL r s hget
          have hndUs := (List.nodup_cons.mp hndL).2
          have huNot := (List.nodup_cons.mp hndL).1
          cases r using Fin.cases with
          | zero =>
            cases s using Fin.cases with
            | zero => rfl
            | succ s' =>
              exfalso
              have hm : u ∈ us := by
                have : u = us.get s' := hget
                rw [this]; exact List.get_mem us s'
              exact huNot hm
          | succ r' =>
            cases s using Fin.cases with
            | zero =>
              exfalso
              have hm : u ∈ us := by
                have : us.get r' = u := hget
                rw [← this]; exact List.get_mem us r'
              exact huNot hm
            | succ s' =>
              exact congrArg Fin.succ (ih hndUs r' s' hget)
      exact aux A hnd
    exact hne ⟨hinj i j hxy.1, hinj j k hxy.2⟩

/-- **Master Theorem C (Ellenberg–Gijswijt 3-AP-Free Cap-Set Theorem, ALL odd primes `p ≥ 3`, ALL `n ≥ 1`):**
    If `A : List (VecFp p n)` is nodup and contains no nontrivial 3-term arithmetic progression
    `x + y = 2*z` (equivalently `x + y + (-2)*z = 0`), then
    `A.length ≤ 3 * mCount p n ((p - 1) * n / 3)`. -/
theorem ellenberg_gijswijt_3ap_bound {p n : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p)
    (A : List (VecFp p n)) (hnd : A.Nodup)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      vAdd x y = vAdd z z → x = y ∧ y = z) :
    A.length ≤ 3 * mCount p n ((p - 1) * n / 3) := by
  have hp1 : 1 < p := by omega
  have hp0 : 0 < p := by omega
  let c1 : Fp p := fOne hp1
  let c2 : Fp p := fOne hp1
  let c3 : Fp p := fNeg (fAdd (fOne hp1) (fOne hp1))
  have hsum0 : fAdd (fAdd c1 c2) c3 = fZero hp0 := fAdd_neg hp0 _
  apply ellenberg_gijswijt_linear_eq hp c1 c2 c3 hsum0 A hnd
  intro x hx y hy z hz heq
  apply h3ap x hx y hy z hz
  funext l
  have hl := congrFun heq l
  simp only [c1, c2, c3, vAdd, vScale, vZero, fOne_mul hp1, fNeg_mul hp0, fAdd_mul] at hl
  -- `hl : fAdd (fAdd (x l) (y l)) (fNeg (fAdd (z l) (z l))) = fZero hp0`
  have hsub : fSub (fAdd (x l) (y l)) (fAdd (z l) (z l)) = fZero hp0 := hl
  exact (fSub_eq_zero_iff hp0 _ _).mp hsub

end EllenbergGijswijt
