/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Abel

/-!
# Effect algebras with total operations
Partial addition is represented by total addition together with its domain.

## i. Overview
Order, addition, subtraction and complement are existing instances. Orthogonality
is derived from order and complement. Undefined sums are assigned one and undefined
differences are assigned zero. No global subtraction adjunction is required.
This is a proposed replacement for the definition in PR 2321. The shared interval
construction at the end needs no lattice order and supplies the quantum example.
The partial-sum laws are proved below. A converse construction from an independent
partial effect algebra definition is not formalized here.

## ii. Key results
* `hasSum_assoc`: restriction to orthogonal inputs satisfies partial associativity.
* `sub_add_cancel_of_le`: subtraction recovers the remainder on comparable inputs.

## iii. Table of contents
- A. Effect algebra axioms
- B. Orthogonality and partial sums
- C. Subtraction on its domain
- D. Effects and operations in ordered groups
- E. Associative saturated interval addition
- F. The interval effect algebra instance

## iv. References
No external references.
-/

@[expose] public section

namespace GeneralProbability.Review2321

/-! ## A. Effect algebra axioms -/

/-- An effect algebra with total operations extending its partial sum and difference.
The order agrees with the order induced by partial addition. The associativity field
records definedness; equality of the bracketed sums comes from `AddCommMonoid`.
The complement is unique only among orthogonal summands of one. -/
class EffectAlgebra (E : Type*) [AddCommMonoid E] [PartialOrder E] [One E] [Compl E]
    [Sub E] : Prop where
  protected zero_le (a : E) : 0 ≤ a
  protected le_one (a : E) : a ≤ 1
  protected compl_compl (a : E) : aᶜᶜ = a
  protected le_compl_iff (a b : E) : a ≤ bᶜ ↔ b ≤ aᶜ
  protected add_compl (a : E) : a + aᶜ = 1
  protected eq_compl_of_add_eq_one {a b : E} : a ≤ bᶜ → a + b = 1 → a = bᶜ
  protected add_le_compl_iff {a b c : E} :
    a ≤ bᶜ → (a + b ≤ cᶜ ↔ b ≤ cᶜ ∧ a ≤ (b + c)ᶜ)
  protected le_iff_exists_add (a b : E) : a ≤ b ↔ ∃ c, a ≤ cᶜ ∧ a + c = b
  protected add_eq_one_of_not_le_compl {a b : E} : ¬a ≤ bᶜ → a + b = 1
  protected sub_eq_compl_add_compl (a b : E) : a - b = (aᶜ + b)ᶜ

section Abstract

variable {E : Type*} [AddCommMonoid E] [PartialOrder E] [One E] [Compl E] [Sub E]
    [EffectAlgebra E]

@[simp]
lemma compl_compl (a : E) : aᶜᶜ = a := EffectAlgebra.compl_compl a

@[simp]
lemma zero_compl : (0 : E)ᶜ = 1 := by
  simpa only [zero_add] using EffectAlgebra.add_compl (0 : E)

@[simp]
lemma one_compl : (1 : E)ᶜ = 0 := by
  rw [← zero_compl, compl_compl]

lemma compl_antitone : Antitone (compl : E → E) := by
  intro a b h
  exact (EffectAlgebra.le_compl_iff bᶜ a).mpr (by simpa using h)

/-! ## B. Orthogonality and partial sums -/

/-- Two effects are orthogonal when their partial sum is defined. -/
def perp (a b : E) : Prop := a ≤ bᶜ

/-- Orthogonality notation for effects whose partial sum is defined. -/
scoped infixl:65 " ⟂ " => perp

lemma perp_comm_iff (a b : E) : a ⟂ b ↔ b ⟂ a :=
  EffectAlgebra.le_compl_iff a b

lemma perp_comm {a b : E} (h : a ⟂ b) : b ⟂ a := (perp_comm_iff a b).mp h

lemma zero_perp (a : E) : 0 ⟂ a := EffectAlgebra.zero_le aᶜ

lemma perp_compl (a : E) : a ⟂ aᶜ := by simp [perp]

lemma eq_zero_of_perp_one {a : E} (h : a ⟂ 1) : a = 0 := by
  exact le_antisymm (by simpa [perp] using h) (EffectAlgebra.zero_le a)

/-- The graph of the ordinary partial sum obtained by discarding junk values. -/
def HasSum (a b c : E) : Prop := a ⟂ b ∧ a + b = c

lemma hasSum_comm (a b c : E) : HasSum a b c ↔ HasSum b a c := by
  simp only [HasSum, perp_comm_iff a b, add_comm a b]

/-- Both bracketings of a partial triple sum exist together and have the same value. -/
lemma hasSum_assoc (a b c d : E) :
    (∃ ab, HasSum a b ab ∧ HasSum ab c d) ↔
      ∃ bc, HasSum b c bc ∧ HasSum a bc d := by
  constructor
  · rintro ⟨ab, ⟨hab, rfl⟩, habc, heq⟩
    obtain ⟨hbc, ha⟩ := (EffectAlgebra.add_le_compl_iff hab).mp habc
    exact ⟨b + c, ⟨hbc, rfl⟩, ha, (add_assoc a b c).symm.trans heq⟩
  · rintro ⟨bc, ⟨hbc, rfl⟩, ha, heq⟩
    obtain ⟨hca, hb⟩ := (EffectAlgebra.add_le_compl_iff hbc).mp (perp_comm ha)
    obtain ⟨hab, hc⟩ := (EffectAlgebra.add_le_compl_iff hca).mp (perp_comm hb)
    exact ⟨a + b, ⟨hab, rfl⟩, perp_comm hc, (add_assoc a b c).trans heq⟩

/-- Each effect has exactly one orthogonal summand giving the unit. -/
lemma hasSum_one_iff (a b : E) : HasSum a b 1 ↔ b = aᶜ := by
  constructor
  · rintro ⟨h, heq⟩
    exact EffectAlgebra.eq_compl_of_add_eq_one (perp_comm h) (add_comm a b ▸ heq)
  · rintro rfl
    exact ⟨perp_compl a, EffectAlgebra.add_compl a⟩

/-! ## C. Subtraction on its domain -/

lemma sub_eq_compl_add_compl (a b : E) : a - b = (aᶜ + b)ᶜ :=
  EffectAlgebra.sub_eq_compl_add_compl a b

/-- Undefined differences are zero under the chosen totalization convention. -/
lemma sub_eq_zero_of_not_le {a b : E} (h : ¬b ≤ a) : a - b = 0 := by
  rw [sub_eq_compl_add_compl, EffectAlgebra.add_eq_one_of_not_le_compl, one_compl]
  intro hab
  exact h ((EffectAlgebra.le_compl_iff aᶜ b).mp hab |>.trans_eq (compl_compl a))

/-- A comparable pair has the ordinary effect algebra remainder. -/
lemma hasSum_sub_of_le {a b : E} (h : b ≤ a) : HasSum b (a - b) a := by
  have hab : aᶜ ⟂ b := (EffectAlgebra.le_compl_iff aᶜ b).mpr (by simpa using h)
  obtain ⟨hb, ha⟩ := (EffectAlgebra.add_le_compl_iff hab).mp (perp_compl (aᶜ + b))
  rw [← sub_eq_compl_add_compl] at hb ha
  refine ⟨hb, ?_⟩
  have heq : aᶜ + (b + (a - b)) = 1 := by
    rw [← add_assoc, sub_eq_compl_add_compl, EffectAlgebra.add_compl]
  simpa using (hasSum_one_iff aᶜ (b + (a - b))).mp ⟨ha, heq⟩

lemma sub_add_cancel_of_le {a b : E} (h : b ≤ a) : a - b + b = a := by
  rw [add_comm]
  exact (hasSum_sub_of_le h).2

lemma compl_add_of_perp {a b : E} (h : a ⟂ b) : (a + b)ᶜ + b = aᶜ := by
  obtain ⟨hb, ha⟩ := (EffectAlgebra.add_le_compl_iff h).mp (perp_compl (a + b))
  rw [add_comm]
  apply (hasSum_one_iff a (b + (a + b)ᶜ)).mp
  exact ⟨ha, by rw [← add_assoc, EffectAlgebra.add_compl]⟩

lemma add_sub_cancel_of_perp {a b : E} (h : a ⟂ b) : a + b - b = a := by
  rw [sub_eq_compl_add_compl, compl_add_of_perp h, compl_compl]

lemma add_le_add_right_of_perp {a b c : E} (hab : a ≤ b) (hbc : b ⟂ c) :
    a + c ≤ b + c := by
  obtain ⟨d, had, rfl⟩ := (EffectAlgebra.le_iff_exists_add a b).mp hab
  obtain ⟨hac, hd⟩ := (EffectAlgebra.add_le_compl_iff (perp_comm had)).mp
    (by simpa only [perp, add_comm d a] using hbc)
  apply (EffectAlgebra.le_iff_exists_add (a + c) ((a + d) + c)).mpr
  exact ⟨d, perp_comm hd, by rw [add_assoc, add_comm c d, ← add_assoc]⟩

/-- Subtraction and addition are adjoint on the domains of the ordinary partial operations. -/
lemma sub_le_iff_right_of_le {a b c : E} (hba : b ≤ a) (hcb : c ⟂ b) :
    a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h
    simpa only [sub_add_cancel_of_le hba] using add_le_add_right_of_perp h hcb
  · intro h
    have hab : aᶜ ⟂ b := (EffectAlgebra.le_compl_iff aᶜ b).mpr (by simpa using hba)
    have hc := add_le_add_right_of_perp (compl_antitone h) hab
    rw [compl_add_of_perp hcb] at hc
    rw [sub_eq_compl_add_compl]
    simpa only [compl_compl] using compl_antitone hc

end Abstract

namespace OrderInterval

variable (E : Type*) [AddCommGroup E] [PartialOrder E] [One E]

/-! ## D. Effects and operations in ordered groups -/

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

/-! ## E. Associative saturated interval addition -/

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

/-! ## F. The interval effect algebra instance -/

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

end OrderInterval

end GeneralProbability.Review2321
