/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Data.Fintype.Basic

/-!
# Induction on finite products

A property of families that can be checked one entry at a time.

## i. Overview

Let a property of families `x : Π i, α i` hold when every entry lies in a set `s i`. If each entry
can be freed from its set separately then the property holds for all families.

## ii. Key results

- `Function.forall_of_forall_mem_of_update` : the induction principle.

## iii. Table of contents

- A. The induction principle

## iv. References

* None.

-/

@[expose] public section

namespace Function

/-! ## A. The induction principle -/

/-- A property of families that holds for entries in `s i` holds for all families if each entry can
be freed from `s i` separately. -/
lemma forall_of_forall_mem_of_update {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {P : (Π i, α i) → Prop} (s : Π i, Set (α i)) (h : ∀ x, (∀ i, x i ∈ s i) → P x)
    (step : ∀ x i, (∀ y ∈ s i, P (update x i y)) → P x) (x : Π i, α i) : P x := by
  suffices H : ∀ (t : Finset ι) x, (∀ i ∉ t, x i ∈ s i) → P x from H Finset.univ x (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun x hx ↦ h x (by simpa using hx)
  | insert i t _ ih =>
    refine fun x hx ↦ step x i fun y hy ↦ ih _ fun j hj ↦ ?_
    obtain rfl | hji := eq_or_ne j i
    · simpa using hy
    · simpa [hji] using hx j (by simp [hji, hj])

end Function
