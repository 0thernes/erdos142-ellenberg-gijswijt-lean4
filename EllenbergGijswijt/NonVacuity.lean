module

public import EllenbergGijswijt.TorusVolumeDecay

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`EllenbergGijswijt/NonVacuity.lean` — Explicit non-vacuity witnesses and
adversarial negative tests ensuring zero definition weakening or vacuous truth:
  1. Concrete cap sets in `𝔽_3^1` (size 2) and `𝔽_3^2` (size 4).
  2. Explicit verification that a 3-AP `{0, 1, 2}` in `𝔽_3^1` FAILS both
     the 3-AP-free hypothesis and the midpoint-reducibility hypothesis.
  3. Exact small values of `mCount 3 n (2 * n / 3)` for `n = 1, 2, 3, 4`:
     `1, 3, 10, 15`.
-/

set_option autoImplicit false

@[expose] public section

namespace EllenbergGijswijt

/-- Non-vacuity witness 1: `{0, 1}` is a 2-element cap set in `𝔽_3^1`. -/
def capF3_1 : List (VecFp 3 1) :=
  [fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩]

theorem capF3_1_nonvacuous :
    capF3_1.length = 2 ∧ capF3_1.Nodup ∧
    (∀ x ∈ capF3_1, ∀ y ∈ capF3_1, ∀ z ∈ capF3_1, vAdd x y = vAdd z z → x = y ∧ y = z) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [capF3_1, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true]
    intro h
    have hv := congrArg Fin.val (congrFun h 0)
    exact absurd hv (by decide)
  · intro x hx y hy z hz hmid
    simp only [capF3_1, List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exfalso; have := congrArg Fin.val (congrFun hmid 0); exact absurd this (by decide)
    · exfalso; have := congrArg Fin.val (congrFun hmid 0); exact absurd this (by decide)
    · exfalso; have := congrArg Fin.val (congrFun hmid 0); exact absurd this (by decide)
    · exfalso; have := congrArg Fin.val (congrFun hmid 0); exact absurd this (by decide)
    · exfalso; have := congrArg Fin.val (congrFun hmid 0); exact absurd this (by decide)
    · exfalso; have := congrArg Fin.val (congrFun hmid 0); exact absurd this (by decide)
    · exact ⟨rfl, rfl⟩

/-- Non-vacuity witness 2: `{(0,0), (0,1), (1,0), (1,1)}` is a 4-element cap set in `𝔽_3^2`. -/
def mkF3_2 (a b : Fin 3) : VecFp 3 2 := fun i => if i.val == 0 then a else b

def capF3_2 : List (VecFp 3 2) :=
  [mkF3_2 ⟨0, by decide⟩ ⟨0, by decide⟩,
   mkF3_2 ⟨0, by decide⟩ ⟨1, by decide⟩,
   mkF3_2 ⟨1, by decide⟩ ⟨0, by decide⟩,
   mkF3_2 ⟨1, by decide⟩ ⟨1, by decide⟩]

theorem capF3_2_nonvacuous :
    capF3_2.length = 4 ∧ capF3_2.Nodup ∧
    (∀ x ∈ capF3_2, ∀ y ∈ capF3_2, ∀ z ∈ capF3_2, vAdd x y = vAdd z z → x = y ∧ y = z) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [capF3_2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; have := congrArg Fin.val (congrFun h ⟨1, by decide⟩); simp [mkF3_2] at this
    · intro h; have := congrArg Fin.val (congrFun h ⟨0, by decide⟩); simp [mkF3_2] at this
    · intro h; have := congrArg Fin.val (congrFun h ⟨0, by decide⟩); simp [mkF3_2] at this
    · intro h; have := congrArg Fin.val (congrFun h ⟨0, by decide⟩); simp [mkF3_2] at this
    · intro h; have := congrArg Fin.val (congrFun h ⟨0, by decide⟩); simp [mkF3_2] at this
    · intro h; have := congrArg Fin.val (congrFun h ⟨1, by decide⟩); simp [mkF3_2] at this
  · intro x hx y hy z hz hmid
    have h0 := congrArg Fin.val (congrFun hmid ⟨0, by decide⟩)
    have h1 := congrArg Fin.val (congrFun hmid ⟨1, by decide⟩)
    simp only [capF3_2, List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | (exfalso; simp [mkF3_2, vAdd, fAdd] at h0 h1)

/-- Adversarial negative test: the full line `{0, 1, 2}` in `𝔽_3^1` is NOT 3-AP-free and
    NOT midpoint-reducible. -/
def fullLineF3_1 : List (VecFp 3 1) :=
  [fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩, fun _ => ⟨2, by decide⟩]

theorem adversarial_line_not_3ap_free :
    ¬(∀ x ∈ fullLineF3_1, ∀ y ∈ fullLineF3_1, ∀ z ∈ fullLineF3_1,
      vAdd x y = vAdd z z → x = y ∧ y = z) := by
  intro h
  have hmid : vAdd (fun _ : Fin 1 => (⟨0, by decide⟩ : Fp 3))
                   (fun _ : Fin 1 => (⟨2, by decide⟩ : Fp 3)) =
              vAdd (fun _ : Fin 1 => (⟨1, by decide⟩ : Fp 3))
                   (fun _ : Fin 1 => (⟨1, by decide⟩ : Fp 3)) := by
    funext i
    apply Fin.ext
    change (0 + 2) % 3 = (1 + 1) % 3
    decide
  have heq := (h _ (by simp [fullLineF3_1]) _ (by simp [fullLineF3_1]) _ (by simp [fullLineF3_1]) hmid).1
  have hv := congrArg Fin.val (congrFun heq 0)
  exact absurd hv (by decide)

theorem adversarial_line_not_reducible :
    ¬MidpointReducible (by decide : 0 < 3) fullLineF3_1 := by
  intro hRed
  exact adversarial_line_not_3ap_free ((reducible_iff_capSet_f3 fullLineF3_1).mp hRed)

/-- Exact computable sanity values of `mCount 3 n (2 * n / 3)`:
    `n=1: 1`, `n=2: 3`, `n=3: 10`, `n=4: 15`. -/
theorem mCount_f3_exact :
    mCount 3 1 0 = 1 ∧
    mCount 3 2 1 = 3 ∧
    mCount 3 3 2 = 10 ∧
    mCount 3 4 2 = 15 := by decide

end EllenbergGijswijt
