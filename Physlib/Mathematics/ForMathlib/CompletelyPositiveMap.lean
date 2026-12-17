/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# Complete positivity of linear maps

The complete positivity test for a linear map between C⋆-algebras.

## i. Overview

A completely positive linear map preserves positive matrices when applied entrywise.
A proof of complete positivity bundles the linear map as a Mathlib `A →CP B`.

## ii. Key results

- `LinearMap.IsCompletelyPositive` : complete positivity of a linear map.
- `LinearMap.IsCompletelyPositive.toCompletelyPositiveMap` : bundle a completely positive map.
- `LinearMap.IsCompletelyPositive.comp` : complete positivity is preserved by composition.
- `LinearMap.isCompletelyPositive_mulLeftRight` : `a ↦ v⋆ a v` is completely positive.

## iii. Table of contents

- A. Complete positivity
- B. Sums and conjugations

## iv. References

-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-! ## A. Complete positivity -/

/-- A linear map is completely positive if its entrywise action preserves positive matrices. -/
def LinearMap.IsCompletelyPositive (f : A →ₗ[ℂ] B) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map f

/-- Bundle a completely positive linear map as a Mathlib completely positive map. -/
def LinearMap.IsCompletelyPositive.toCompletelyPositiveMap {f : A →ₗ[ℂ] B}
    (hf : f.IsCompletelyPositive) : A →CP B :=
  ⟨f, hf⟩

/-- The composite of two completely positive maps is completely positive. -/
lemma LinearMap.IsCompletelyPositive.comp {g : B →ₗ[ℂ] C} {f : A →ₗ[ℂ] B}
    (hg : g.IsCompletelyPositive) (hf : f.IsCompletelyPositive) : (g.comp f).IsCompletelyPositive :=
  fun k M hM ↦ hg k _ (hf k M hM)

/-! ## B. Sums and conjugations -/

/-- The sum of two completely positive maps is completely positive. -/
lemma LinearMap.IsCompletelyPositive.add {f g : A →ₗ[ℂ] B} (hf : f.IsCompletelyPositive)
    (hg : g.IsCompletelyPositive) : (f + g).IsCompletelyPositive := by
  intro k M hM
  exact add_nonneg (hf k M hM) (hg k M hM)

/-- A finite sum of completely positive maps is completely positive. -/
lemma LinearMap.isCompletelyPositive_sum {ι : Type*} (s : Finset ι) {f : ι → A →ₗ[ℂ] B}
    (hf : ∀ i ∈ s, (f i).IsCompletelyPositive) : (∑ i ∈ s, f i).IsCompletelyPositive := by
  refine Finset.sum_induction f LinearMap.IsCompletelyPositive ?_ ?_ hf
  · intro _ _
    exact LinearMap.IsCompletelyPositive.add
  · intro _ _ _
    exact le_rfl

/-- A nonnegative multiple of a completely positive map is completely positive. -/
lemma LinearMap.IsCompletelyPositive.smul {f : A →ₗ[ℂ] B} (hf : f.IsCompletelyPositive) {c : ℝ}
    (hc : 0 ≤ c) : (c • f).IsCompletelyPositive := by
  intro k M hM
  exact smul_nonneg (Complex.zero_le_real.mpr hc) (hf k M hM)

/-- Conjugation `a ↦ v⋆ a v` by an element `v` of a C⋆-algebra is completely positive. -/
lemma LinearMap.isCompletelyPositive_mulLeftRight {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (v : A) : (mulLeftRight ℂ (star v, v)).IsCompletelyPositive := by
  intro k M hM
  convert star_left_conjugate_nonneg hM
    (CStarMatrix.ofMatrix (Matrix.diagonal (Function.const _ v)))
  ext i j
  simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.diagonal_apply, apply_ite star]
