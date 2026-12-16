/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Projections onto spans of basis vectors

For a Hilbert basis `bᵢ` and a set `A` of indices, the projection onto the closed span of the
`bᵢ` with `i ∈ A` keeps the terms of the expansion `x = ∑ ⟪bᵢ, x⟫ bᵢ` with `i ∈ A`.

## i. Overview

A basis vector outside `A` is orthogonal to the closed span of the basis vectors in `A`. So the
projection onto this span keeps the basis vectors in `A` and sends the others to zero. Applied to
the expansion of a vector it keeps exactly the terms with index in `A`.

## ii. Key results

- `HilbertBasis.hasSum_starProjection` : the projection onto the closed span of the `bᵢ` with
  `i ∈ A` sends `x` to `∑_{i ∈ A} ⟪bᵢ, x⟫ bᵢ`.

## iii. Table of contents

- A. Projections onto closed spans of basis vectors

## iv. References

* None.

-/

@[expose] public section

open scoped InnerProductSpace

namespace HilbertBasis

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable (b : HilbertBasis ι 𝕜 H)

/-! ## A. Projections onto closed spans of basis vectors -/

/-- A basis vector `bᵢ` with `i ∉ A` is orthogonal to the closed span of the `bⱼ` with `j ∈ A`. -/
lemma mem_orthogonal_span_image {A : Set ι} {i : ι} (hi : i ∉ A) :
    b i ∈ (Submodule.span 𝕜 (b '' A)).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure]
  refine (Submodule.isOrtho_span.mpr ?_).ge (Submodule.subset_span (Set.mem_singleton (b i)))
  rintro _ ⟨j, hj, rfl⟩ _ rfl
  exact b.orthonormal.2 (ne_of_mem_of_not_mem hj hi)

/-- The projection onto the closed span of the `bᵢ` with `i ∈ A` sends `x` to
`∑_{i ∈ A} ⟪bᵢ, x⟫ bᵢ`. -/
lemma hasSum_starProjection [CompleteSpace H] (A : Set ι) (x : H) :
    HasSum (fun i : A ↦ ⟪b i, x⟫_𝕜 • b i)
      ((Submodule.span 𝕜 (b '' A)).topologicalClosure.starProjection x) := by
  refine (hasSum_subtype_iff_indicator (f := fun i ↦ ⟪b i, x⟫_𝕜 • b i)).mpr ?_
  convert (b.hasSum_repr x).mapL (Submodule.span 𝕜 (b '' A)).topologicalClosure.starProjection
    using 1
  ext i
  by_cases hi : i ∈ A
  · simp [hi, b.repr_apply_apply, Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_image_of_mem b hi)))]
  · simp [hi, (Submodule.starProjection_apply_eq_zero_iff _).mpr (b.mem_orthogonal_span_image hi)]

end HilbertBasis
