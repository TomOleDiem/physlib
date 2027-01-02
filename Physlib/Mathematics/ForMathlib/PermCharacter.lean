/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Characters of the symmetric group

The symmetric group has only the trivial and the sign character.

## i. Overview

Any two transpositions are conjugate. A multiplicative character therefore has the same value on all
of them and this value is `1` or `-1`. Transpositions generate the symmetric group.

## ii. Key results

- `Equiv.Perm.character_eq_one_or_eq_sign` : a character is trivial or the sign.

## iii. Table of contents

- A. Characters

## iv. References

* None.

-/

@[expose] public section

namespace Equiv.Perm

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-! ## A. Characters -/

/-- A character has the same value on all transpositions. -/
lemma IsSwap.character_eq {σ τ : Perm α} (hσ : σ.IsSwap) (hτ : τ.IsSwap) (χ : Perm α →* R) :
    χ σ = χ τ := by
  obtain ⟨x, y, hxy, rfl⟩ := hσ
  obtain ⟨z, w, hzw, rfl⟩ := hτ
  exact isConj_iff_eq.mp (χ.map_isConj (isConj_swap hxy hzw))

variable [NoZeroDivisors R]

/-- A character has value `1` or `-1` on a transposition. -/
lemma IsSwap.character_eq_one_or_neg_one {τ : Perm α} (hτ : τ.IsSwap) (χ : Perm α →* R) :
    χ τ = 1 ∨ χ τ = -1 := by
  obtain ⟨x, y, _, rfl⟩ := hτ
  exact mul_self_eq_one_iff.mp (by rw [← map_mul, swap_mul_self, map_one])

/-- A character of the symmetric group is trivial or the sign. -/
lemma character_eq_one_or_eq_sign [Fintype α] (χ : Perm α →* R) :
    χ = 1 ∨ χ = (Int.castRingHom R : ℤ →* R).comp ((Units.coeHom ℤ).comp sign) := by
  by_cases h : ∀ σ : Perm α, σ.IsSwap → χ σ = 1
  · exact .inl (MonoidHom.eq_of_eqOn_denseM mclosure_isSwap h)
  · push Not at h
    obtain ⟨τ, hτ, hne⟩ := h
    refine .inr (MonoidHom.eq_of_eqOn_denseM mclosure_isSwap fun σ hσ ↦ ?_)
    rw [hσ.character_eq hτ, (hτ.character_eq_one_or_neg_one χ).resolve_left hne]
    simp [IsSwap.sign_eq hσ]

end Equiv.Perm
