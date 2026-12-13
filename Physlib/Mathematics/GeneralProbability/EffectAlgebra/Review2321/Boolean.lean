/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Review2321.Fix
public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Review2321.Counterexample

/-!
# Boolean instance of the repaired effect algebra
The Boolean completion excluded by the original axioms satisfies the proposed definition.

## i. Overview
The carrier, order and operations are exactly those used in `Counterexample.lean`.
All fields of the proposed effect algebra instance are checked by finite computation
in the Lean kernel.

## ii. Key results
* `instEffectAlgebraEvent`: the repaired definition accepts saturated Boolean addition.

## iii. Table of contents
- A. The repaired Boolean instance

## iv. References
No external references.
-/

@[expose] public section

namespace GeneralProbability.BooleanEvent

/-! ## A. The repaired Boolean instance -/

instance instEffectAlgebraEvent : Review2321.EffectAlgebra Event where
  zero_le := by decide
  le_one := by decide
  compl_compl := by decide
  le_compl_iff := by decide
  add_compl := by decide
  eq_compl_of_add_eq_one := by decide
  add_le_compl_iff := by decide
  le_iff_exists_add := by decide
  add_eq_one_of_not_le_compl := by decide
  sub_eq_compl_add_compl := by decide

end GeneralProbability.BooleanEvent
