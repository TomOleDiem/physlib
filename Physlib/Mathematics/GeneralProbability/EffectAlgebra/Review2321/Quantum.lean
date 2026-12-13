/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Review2321.Fix
public import Mathlib.Analysis.Matrix.Order

/-!
# Finite dimensional quantum effects
Positive semidefinite matrix order supplies the third effect algebra example.

## i. Overview
Effects are matrices between zero and the identity in positive semidefinite order.
Such matrices are automatically Hermitian. Saturation tests the entire matrix sum
or difference. No simultaneous diagonalization is assumed.
An effect represents one outcome of a quantum measurement. Orthogonality here means
that two outcomes can be summed in a measurement; it does not mean their product is zero.

## ii. Key results
* `le_iff_eigenvalues_nonneg`: order is tested on eigenvalues of the matrix difference.
* `perp_iff_add_le_one`: orthogonality tests the ordinary matrix sum against the identity.
* `sub_add_cancel_of_le`: the repaired effect algebra instance recovers quantum remainders.

## iii. Table of contents
- A. Quantum effects and spectral order
- B. Total operations and the repaired instance

## iv. References
No external references.
-/

@[expose] public section

namespace GeneralProbability.Review2321.Quantum

open scoped MatrixOrder ComplexOrder

variable (n : Type*) [DecidableEq n]

/-! ## A. Quantum effects and spectral order -/

/-- Quantum effects on a finite dimensional complex space. -/
abbrev Effect : Type _ := OrderInterval.Effect (Matrix n n ℂ)

/-- Classical decidability of positive semidefinite order for the mathematical model. -/
noncomputable scoped instance : DecidableLE (Matrix n n ℂ) := Classical.decRel _

variable {n}

lemma isHermitian (a : Effect n) : a.val.IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp a.2.1).isHermitian

/-- Orthogonality is the upper bound on the ordinary matrix sum. -/
lemma perp_iff_add_le_one (a b : Effect n) : perp a b ↔ a.val + b.val ≤ 1 := by
  rw [perp, OrderInterval.le_iff, OrderInterval.coe_compl, le_sub_iff_add_le]

lemma coe_compl (a : Effect n) : aᶜ.val = 1 - a.val := rfl

variable [Fintype n]

lemma le_one_iff_eigenvalues_le {a : Matrix n n ℂ} (ha : a.IsHermitian) :
    a ≤ 1 ↔ ∀ i, ha.eigenvalues i ≤ 1 := by
  rw [CFC.le_one_iff (R := ℝ) a ha, ha.spectrum_real_eq_range_eigenvalues]
  exact Set.forall_mem_range

/-- The effect bounds are exactly the bounds on every eigenvalue of a Hermitian matrix. -/
lemma effect_bounds_iff_eigenvalues {a : Matrix n n ℂ} (ha : a.IsHermitian) :
    (0 ≤ a ∧ a ≤ 1) ↔ ∀ i, 0 ≤ ha.eigenvalues i ∧ ha.eigenvalues i ≤ 1 := by
  rw [Matrix.nonneg_iff_posSemidef, ha.posSemidef_iff_eigenvalues_nonneg,
    le_one_iff_eigenvalues_le ha]
  exact forall_and.symm

/-- Matrix order compares the spectrum of the difference of the two effects. -/
lemma le_iff_eigenvalues_nonneg (a b : Effect n) :
    a ≤ b ↔ ∀ i, 0 ≤ ((isHermitian b).sub (isHermitian a)).eigenvalues i := by
  rw [OrderInterval.le_iff, Matrix.le_iff,
    ((isHermitian b).sub (isHermitian a)).posSemidef_iff_eigenvalues_nonneg]
  rfl

/-- Orthogonality tests the eigenvalues of the ordinary sum without a common eigenbasis. -/
lemma perp_iff_eigenvalues_add_le_one (a b : Effect n) :
    perp a b ↔ ∀ i, ((isHermitian a).add (isHermitian b)).eigenvalues i ≤ 1 := by
  rw [perp_iff_add_le_one, le_one_iff_eigenvalues_le]

/-! ## B. Total operations and the repaired instance -/

lemma coe_add (a b : Effect n) : (a + b).val =
    if a.val + b.val ≤ 1 then a.val + b.val else 1 := OrderInterval.coe_add a b

lemma coe_sub (a b : Effect n) : (a - b).val =
    if b.val ≤ a.val then a.val - b.val else 0 := OrderInterval.coe_sub a b

/-- The quantum model uses the repaired class instance supplied by the general interval. -/
lemma sub_add_cancel_of_le {a b : Effect n} (h : b ≤ a) : a - b + b = a :=
  Review2321.sub_add_cancel_of_le h

end GeneralProbability.Review2321.Quantum
