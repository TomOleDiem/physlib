/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset

/-!
# Boolean counterexample to the global subtraction axiom
Four classical events test the subtraction axioms for effect algebras.

## i. Overview
Events are finite subsets of two outcomes. Addition is disjoint union when defined
and the whole outcome space otherwise. Subtraction is set difference on comparable
events and zero otherwise.

## ii. Key results
* `not_orderedSub`: the saturated addition does not admit the global subtraction adjunction.

## iii. Table of contents
- A. Boolean events
- B. The subtraction obstruction

## iv. References
No external references.
-/

@[expose] public section

namespace GeneralProbability.BooleanEvent

/-! ## A. Boolean events -/

/-- Classical events on two outcomes with saturated disjoint-union addition. -/
def Event : Type := Finset Bool

instance : Fintype Event := inferInstanceAs (Fintype (Finset Bool))
instance : DecidableEq Event := inferInstanceAs (DecidableEq (Finset Bool))
instance : PartialOrder Event := inferInstanceAs (PartialOrder (Finset Bool))
instance : DecidableLE Event := inferInstanceAs (DecidableLE (Finset Bool))
instance : Zero Event := ⟨(∅ : Finset Bool)⟩
instance : One Event := ⟨Finset.univ⟩
instance : Compl Event := ⟨(compl : Finset Bool → Finset Bool)⟩

/-- Set difference extended by the empty event when the subtrahend is not contained. -/
def saturatedDifference (a b : Finset Bool) : Finset Bool :=
  if b ⊆ a then a \ b else ∅

instance : Sub Event := ⟨saturatedDifference⟩

/-- Disjoint union extended by the whole outcome space on overlapping events. -/
def saturatedUnion (a b : Finset Bool) : Finset Bool :=
  if Disjoint a b then a ∪ b else Finset.univ

instance : Add Event := ⟨saturatedUnion⟩

instance : AddCommMonoid Event where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  nsmul := nsmulRec

/-- The event containing the first outcome. -/
def firstEvent : Event := ({false} : Finset Bool)

/-- The event containing the second outcome. -/
def secondEvent : Event := ({true} : Finset Bool)

lemma firstEvent_add_self : firstEvent + firstEvent = 1 := by decide

lemma one_sub_firstEvent : 1 - firstEvent = secondEvent := by decide

lemma not_secondEvent_le_firstEvent : ¬secondEvent ≤ firstEvent := by decide

/-! ## B. The subtraction obstruction -/

/-- The global adjunction fails at the whole space and two copies of the first event. -/
lemma not_sub_le_iff_right : ¬∀ a b c : Event, a - b ≤ c ↔ a ≤ c + b := by
  intro h
  have hqp := (h 1 firstEvent firstEvent).mpr (by rw [firstEvent_add_self])
  rw [one_sub_firstEvent] at hqp
  exact not_secondEvent_le_firstEvent hqp

/-- The chosen Boolean operations cannot have the subtraction instance derived by the PR. -/
lemma not_orderedSub : ¬Nonempty (OrderedSub Event) := by
  rintro ⟨h⟩
  exact not_sub_le_iff_right h.tsub_le_iff_right

/-- No instance of Daniel's original class can extend these Boolean operations and order. -/
lemma not_compatible_effectAlgebra : ¬∃ inst : EffectAlgebra Event,
    inst.toGeneralizedEffectAlgebra.toAddCommMonoid = instAddCommMonoidEvent ∧
      inst.toGeneralizedEffectAlgebra.toSub = instSubEvent ∧
      inst.toGeneralizedEffectAlgebra.toPartialOrder = instPartialOrderEvent := by
  rintro ⟨inst, hadd, hsub, horder⟩
  rcases inst with @⟨parent, one, htop, hcancel'⟩
  rcases parent with @⟨monoid, sub, order, hzero, hres, hcancel⟩
  have hm : monoid = instAddCommMonoidEvent := hadd
  have hs : sub = instSubEvent := hsub
  have ho : order = instPartialOrderEvent := horder
  subst monoid sub order
  exact not_sub_le_iff_right hres

end GeneralProbability.BooleanEvent
