/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Review2321.Fix
public import Physlib.Mathematics.Truncated.UnitInterval
public import Mathlib.Tactic.Linarith

/-!
# The real unit interval with the repaired effect algebra axioms
The existing truncated operations satisfy the proposed definition.

## i. Overview
Addition and subtraction reuse the scoped instances from the original PR.
Complement is subtraction from one. The order is the existing subtype order.

## ii. Key results
* `instEffectAlgebra`: the real unit interval satisfies the repaired definition.

## iii. Table of contents
- A. The real unit interval

## iv. References
No external references.
-/

@[expose] public section

namespace GeneralProbability.Review2321.UnitInterval

open Set Subtype
open scoped GeneralProbability.Icc

/-! ## A. The real unit interval -/

/-- Complement on the real unit interval reuses its existing subtraction. -/
scoped instance : Compl (Icc (0 : ℝ) 1) where
  compl a := 1 - a

lemma coe_compl (a : Icc (0 : ℝ) 1) : (aᶜ : Icc (0 : ℝ) 1).val = 1 - a.val :=
  GeneralProbability.Icc.coe_one_sub

scoped instance instEffectAlgebra : EffectAlgebra (Icc (0 : ℝ) 1) where
  zero_le a := a.2.1
  le_one a := a.2.2
  compl_compl a := by
    ext
    simp only [coe_compl, sub_sub_cancel]
  le_compl_iff a b := by
    simp only [← coe_le_coe, coe_compl]
    constructor <;> intro h <;> linarith
  add_compl a := by
    ext
    simp [GeneralProbability.Icc.coe_add, coe_compl]
  eq_compl_of_add_eq_one {a b} h heq := by
    have hab : a.val + b.val ≤ 1 := by
      simp only [← coe_le_coe, coe_compl] at h
      linarith
    have heq' : a.val + b.val = 1 := by
      simpa only [← val_inj, GeneralProbability.Icc.coe_add,
        GeneralProbability.Icc.coe_one, min_eq_left hab] using heq
    ext
    rw [coe_compl]
    linarith
  add_le_compl_iff {a b c} hab := by
    simp only [← coe_le_coe, coe_compl] at hab
    simp only [← coe_le_coe, GeneralProbability.Icc.coe_add, coe_compl]
    rw [min_eq_left (by linarith : a.val + b.val ≤ 1)]
    constructor
    · intro h
      have hbc : b.val + c.val ≤ 1 := by linarith [a.2.1]
      rw [min_eq_left hbc]
      constructor <;> linarith [a.2.1]
    · rintro ⟨hb, ha⟩
      rw [min_eq_left (by linarith : b.val + c.val ≤ 1)] at ha
      linarith
  le_iff_exists_add a b := by
    constructor
    · intro hab
      refine ⟨⟨b.val - a.val, ?_, ?_⟩, ?_, ?_⟩
      · exact sub_nonneg.mpr hab
      · linarith [a.2.1, b.2.2]
      · rw [← coe_le_coe, coe_compl]
        simp only
        linarith [b.2.2]
      · ext
        simp [GeneralProbability.Icc.coe_add, b.2.2]
    · rintro ⟨c, hac, rfl⟩
      rw [← coe_le_coe, GeneralProbability.Icc.coe_add]
      exact le_min (by linarith [c.2.1]) a.2.2
  add_eq_one_of_not_le_compl {a b} h := by
    simp only [← coe_le_coe, coe_compl, not_le] at h
    ext
    rw [GeneralProbability.Icc.coe_add, GeneralProbability.Icc.coe_one,
      min_eq_right (by linarith)]
  sub_eq_compl_add_compl a b := by
    ext
    simp only [GeneralProbability.Icc.coe_sub, coe_compl,
      GeneralProbability.Icc.coe_add]
    by_cases hab : b.val ≤ a.val
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      linarith
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      norm_num

end GeneralProbability.Review2321.UnitInterval
