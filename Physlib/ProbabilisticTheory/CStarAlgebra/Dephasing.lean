/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.RingTheory.Idempotents
public import Physlib.ProbabilisticTheory.CStarAlgebra.CompletelyPositive

/-!
# Complete dephasing

The channel that removes all coherences between orthogonal projections.

## i. Overview

Finitely many orthogonal projections `Pᵢ` with sum `1` describe a projective measurement. If the
outcome is not read then the measurement changes an observable `A` to `∑ Pᵢ A Pᵢ`. This channel is
called complete dephasing. It keeps the blocks `Pᵢ A Pᵢ` and removes the coherences `Pᵢ A Pⱼ`.

## ii. Key results

- `Channel.dephasing` : complete dephasing.
- `Channel.isCompletelyPositive_dephasing` : complete dephasing is completely positive.
- `Channel.isIdempotentElem_dephasing` : dephasing twice is the same as dephasing once.
- `Channel.extend_dephasing_eq_self_iff` : an operator is unchanged exactly when it commutes with
  every projection.
- `Channel.extend_dephasing_mul_mul` : operators that commute with every projection can be taken
  out of the dephasing.

## iii. Table of contents

- A. The dephasing channel
- B. Unchanged observables

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory

namespace Channel

variable {𝒜 ι : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [Fintype ι]
  {P : ι → 𝒜} (hP : CompleteOrthogonalIdempotents P) (hP' : ∀ i, IsSelfAdjoint (P i))

/-! ## A. The dephasing channel -/

/-- The map `A ↦ ∑ Pᵢ A Pᵢ` is completely positive for self-adjoint `Pᵢ`. -/
lemma isCompletelyPositive_sum_mulLeftRight (hP' : ∀ i, IsSelfAdjoint (P i)) :
    (∑ i, LinearMap.mulLeftRight ℂ (P i, P i)).IsCompletelyPositive := by
  refine LinearMap.isCompletelyPositive_sum _ ?_
  intro i _
  simpa [(hP' i).star_eq] using LinearMap.isCompletelyPositive_mulLeftRight (P i)

/-- Complete dephasing by orthogonal projections `Pᵢ` with sum `1` sends `A` to `∑ Pᵢ A Pᵢ`. -/
noncomputable def dephasing : Channel (ofCStarAlgebra 𝒜) (ofCStarAlgebra 𝒜) :=
  ofCompletelyPositive _ (isCompletelyPositive_sum_mulLeftRight hP')
    (by simp [(hP.idem _).eq, hP.complete])

/-- Complete dephasing sends every operator `A` to `∑ Pᵢ A Pᵢ`. -/
@[simp]
lemma extend_dephasing (A : 𝒜) : (dephasing hP hP').extend A = ∑ i, P i * A * P i := by
  simp [dephasing]

/-- Complete dephasing is completely positive. -/
lemma isCompletelyPositive_dephasing : (dephasing hP hP').IsCompletelyPositive :=
  isCompletelyPositive_ofCompletelyPositive _ _ _

/-! ## B. Unchanged observables -/

/-- Operators that commute with every projection can be taken out of the dephasing. -/
lemma extend_dephasing_mul_mul {A B : 𝒜} (hA : ∀ i, Commute A (P i)) (hB : ∀ i, Commute B (P i))
    (X : 𝒜) : (dephasing hP hP').extend (A * X * B) = A * (dephasing hP hP').extend X * B := by
  simp only [extend_dephasing, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [mul_assoc, (hB i).eq]
  simp only [← mul_assoc, (hA i).eq]

/-- A dephased operator commutes with every projection. -/
lemma commute_extend_dephasing (A : 𝒜) (j : ι) : Commute ((dephasing hP hP').extend A) (P j) := by
  rw [commute_iff_eq, extend_dephasing, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_assoc, ← mul_assoc (P j), ← mul_assoc (P j)]
  obtain rfl | h := eq_or_ne i j
  · rw [(hP.idem i).eq]
  · simp [hP.ortho h, hP.ortho h.symm]

/-- Complete dephasing removes the coherences between different projections. -/
lemma mul_extend_dephasing_mul {i j : ι} (h : i ≠ j) (A : 𝒜) :
    P i * (dephasing hP hP').extend A * P j = 0 := by
  rw [mul_assoc, (commute_extend_dephasing hP hP' A j).eq, ← mul_assoc, hP.ortho h, zero_mul]

/-- Dephasing leaves an operator unchanged exactly when it commutes with every projection. -/
lemma extend_dephasing_eq_self_iff (A : 𝒜) :
    (dephasing hP hP').extend A = A ↔ ∀ i, Commute A (P i) := by
  refine ⟨?_, ?_⟩
  · intro h i
    exact h ▸ commute_extend_dephasing hP hP' A i
  · intro h
    simpa using extend_dephasing_mul_mul hP hP' h (B := 1) (by simp) 1

/-- Dephasing twice is the same as dephasing once. -/
lemma isIdempotentElem_dephasing : IsIdempotentElem (dephasing hP hP') := by
  ext A
  rw [mul_apply, ← extend_apply, ← extend_apply]
  exact (extend_dephasing_eq_self_iff hP hP' _).mpr (commute_extend_dephasing hP hP' A)

end Channel
