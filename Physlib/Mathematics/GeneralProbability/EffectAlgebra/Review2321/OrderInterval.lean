/-
Copyright (c) 2026 Tom Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Diem
-/
module

public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Review2321.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Abel

/-!
# Effects in partially ordered groups
An order interval admits saturated addition without a lattice assumption.

## i. Overview
The ambient group supplies ordinary addition and subtraction. Effects lie between
zero and one. A sum outside the interval is assigned one. This construction applies
to positive semidefinite matrix order as well as scalar order.

## ii. Key results
* `instEffectAlgebra`: the interval satisfies the repaired effect algebra axioms.

## iii. Table of contents
- A. Effects and operations
- B. Associative saturated addition
- C. The effect algebra instance

## iv. References
No external references.
-/

@[expose] public section

namespace GeneralProbability.Review2321.OrderInterval

variable (E : Type*) [AddCommGroup E] [PartialOrder E] [One E]

/-! ## A. Effects and operations -/

/-- Effects in a partially ordered additive group with a distinguished positive unit. -/
def Effect : Type _ := Set.Icc (0 : E) 1

instance : PartialOrder (Effect E) := inferInstanceAs (PartialOrder (Set.Icc (0 : E) 1))

lemma le_iff (a b : Effect E) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

lemma eq_iff (a b : Effect E) : a = b ↔ a.val = b.val := Subtype.ext_iff
section Unit

variable [ZeroLEOneClass E]

instance : Zero (Effect E) := ⟨⟨0, le_refl 0, zero_le_one⟩⟩
instance : One (Effect E) := ⟨⟨1, zero_le_one, le_refl 1⟩⟩

variable {E}

@[simp]
lemma coe_zero : (0 : Effect E).val = 0 := rfl

@[simp]
lemma coe_one : (1 : Effect E).val = 1 := rfl

end Unit

variable [IsOrderedAddMonoid E]
variable {E}

/-- The complementary effect obtained by subtraction from the ambient unit. -/
def complement (a : Effect E) : Effect E :=
  ⟨1 - a.val, sub_nonneg.mpr a.2.2, sub_le_self 1 a.2.1⟩

instance : Compl (Effect E) := ⟨complement⟩

@[simp]
lemma coe_compl (a : Effect E) : aᶜ.val = 1 - a.val := rfl

variable [ZeroLEOneClass E] [DecidableLE E]

/-- Ambient addition when the sum is an effect and the unit otherwise. -/
def addition (a b : Effect E) : Effect E :=
  if h : a.val + b.val ≤ 1 then ⟨a.val + b.val, add_nonneg a.2.1 b.2.1, h⟩ else 1

instance : Add (Effect E) := ⟨addition⟩

lemma coe_add (a b : Effect E) :
    (a + b).val = if a.val + b.val ≤ 1 then a.val + b.val else 1 := by
  by_cases h : a.val + b.val ≤ 1
  · have heq : a + b = ⟨a.val + b.val, add_nonneg a.2.1 b.2.1, h⟩ := dite_eq_left h
    exact (congrArg Subtype.val heq).trans (ite_eq_left h).symm
  · have heq : a + b = 1 := dite_eq_right h
    exact (congrArg Subtype.val heq).trans (ite_eq_right h).symm

lemma coe_add_of_le {a b : Effect E} (h : a.val + b.val ≤ 1) :
    (a + b).val = a.val + b.val := by rw [coe_add, ite_eq_left h]

lemma add_eq_one_of_not_le {a b : Effect E} (h : ¬a.val + b.val ≤ 1) : a + b = 1 := by
  apply Subtype.ext
  rw [coe_add, ite_eq_right h, coe_one]

/-- Effect subtraction expressed through complement and saturated addition. -/
def difference (a b : Effect E) : Effect E := (aᶜ + b)ᶜ

instance : Sub (Effect E) := ⟨difference⟩

lemma coe_sub_def (a b : Effect E) : (a - b).val = 1 - (aᶜ + b).val := rfl

lemma coe_sub (a b : Effect E) : (a - b).val =
    if b.val ≤ a.val then a.val - b.val else 0 := by
  rw [coe_sub_def, coe_add, coe_compl]
  by_cases h : b.val ≤ a.val
  · have hab : 1 - a.val + b.val ≤ 1 := by
      rwa [sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left]
    rw [ite_eq_left h, ite_eq_left hab]
    abel
  · have hab : ¬1 - a.val + b.val ≤ 1 := by
      simpa only [sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left] using h
    rw [ite_eq_right h, ite_eq_right hab, sub_self]

/-! ## B. Associative saturated addition -/

lemma add_one (a : Effect E) : a + 1 = 1 := by
  apply Subtype.ext
  rw [coe_add, coe_one]
  split_ifs with h
  · exact le_antisymm h (le_add_of_nonneg_left a.2.1)
  · rfl

lemma one_add (a : Effect E) : 1 + a = 1 := by
  apply Subtype.ext
  rw [coe_add, coe_one]
  split_ifs with h
  · exact le_antisymm h (le_add_of_nonneg_right a.2.1)
  · rfl

lemma coe_add_add (a b c : Effect E) : (a + b + c).val =
    if a.val + b.val + c.val ≤ 1 then a.val + b.val + c.val else 1 := by
  by_cases hab : a.val + b.val ≤ 1
  · rw [coe_add, coe_add_of_le hab]
  · rw [add_eq_one_of_not_le hab, one_add, coe_one, ite_eq_right]
    intro h
    exact hab (le_trans (le_add_of_nonneg_right c.2.1) h)

lemma addition_comm (a b : Effect E) : a + b = b + a := by
  apply Subtype.ext
  simp only [coe_add, add_comm a.val b.val]

instance : AddCommMonoid (Effect E) where
  add_comm := addition_comm
  zero_add a := by
    apply Subtype.ext
    simp only [coe_add, coe_zero, zero_add, ite_eq_left a.2.2]
  add_zero a := by
    apply Subtype.ext
    simp only [coe_add, coe_zero, add_zero, ite_eq_left a.2.2]
  add_assoc a b c := by
    apply Subtype.ext
    rw [addition_comm a (b + c), coe_add_add, coe_add_add]
    simp only [add_rotate a.val b.val c.val]
  nsmul := nsmulRec

/-! ## C. The effect algebra instance -/

instance instEffectAlgebra : EffectAlgebra (Effect E) where
  zero_le a := a.2.1
  le_one a := a.2.2
  compl_compl a := by
    apply Subtype.ext
    simp only [coe_compl, sub_sub_cancel]
  le_compl_iff a b := by
    simp only [le_iff, coe_compl, le_sub_iff_add_le, add_comm a.val b.val]
  add_compl a := by
    apply Subtype.ext
    simp only [coe_add, coe_compl, add_sub_cancel, ite_self, coe_one]
  eq_compl_of_add_eq_one {a b} h heq := by
    have hab : a.val + b.val ≤ 1 := by
      simpa only [le_iff, coe_compl, le_sub_iff_add_le] using h
    have heq' : a.val + b.val = 1 := by
      simpa only [eq_iff, coe_add_of_le hab, coe_one] using heq
    apply Subtype.ext
    rw [coe_compl]
    exact eq_sub_of_add_eq heq'
  add_le_compl_iff {a b c} hab := by
    have hab' : a.val + b.val ≤ 1 := by
      simpa only [le_iff, coe_compl, le_sub_iff_add_le] using hab
    simp only [le_iff, coe_compl, coe_add_of_le hab', le_sub_iff_add_le]
    constructor
    · intro h
      have hbc : b.val + c.val ≤ 1 := by
        exact le_trans (le_add_of_nonneg_left a.2.1) (by simpa only [add_assoc] using h)
      exact ⟨hbc, by rw [coe_add_of_le hbc, ← add_assoc]; exact h⟩
    · rintro ⟨hbc, ha⟩
      rw [coe_add_of_le hbc, ← add_assoc] at ha
      exact ha
  le_iff_exists_add a b := by
    constructor
    · intro hab
      have hab' : a.val ≤ b.val := hab
      refine ⟨b - a, ?_, ?_⟩
      · rw [le_iff, coe_compl, coe_sub, ite_eq_left hab', le_sub_iff_add_le,
          add_sub_cancel]
        exact b.2.2
      · apply Subtype.ext
        rw [coe_add, coe_sub, ite_eq_left hab', add_sub_cancel, ite_eq_left b.2.2]
    · rintro ⟨c, hac, rfl⟩
      have hac' : a.val + c.val ≤ 1 := by
        simpa only [le_iff, coe_compl, le_sub_iff_add_le] using hac
      exact show a.val ≤ (a + c).val from
        coe_add_of_le hac' ▸ le_add_of_nonneg_right c.2.1
  add_eq_one_of_not_le_compl {a b} h := by
    apply add_eq_one_of_not_le
    simpa only [le_iff, coe_compl, le_sub_iff_add_le] using h
  sub_eq_compl_add_compl _ _ := rfl

end GeneralProbability.Review2321.OrderInterval
