/-
Copyright (c) 2026 Tom Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Diem
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Effect algebras with total operations
Partial addition is represented by total addition together with its domain.

## i. Overview
Order, addition, subtraction and complement are existing instances. Orthogonality
is derived from order and complement. Undefined sums are assigned one and undefined
differences are assigned zero. No global subtraction adjunction is required.
This is a proposed replacement for the definition in PR 2321.

## ii. Key results
* `hasSum_assoc`: restriction to orthogonal inputs satisfies partial associativity.
* `sub_add_cancel_of_le`: subtraction recovers the remainder on comparable inputs.

## iii. Table of contents
- A. Effect algebra axioms
- B. Orthogonality and partial sums
- C. Subtraction on its domain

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

end GeneralProbability.Review2321
