/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Parseval's identity

For a Hilbert basis `bᵢ` every vector `v` satisfies `∑ |⟪bᵢ, v⟫|² = ‖v‖²`.

## i. Overview

This file proves Parseval's identity. Applied to vectors `xₙ` it shows that the double sum
`∑ |⟪bᵢ, xₙ⟫|²` over `i` and `n` is finite if `∑ ‖xₙ‖²` is finite. Keeping only the terms of the
expansion `v = ∑ ⟪bᵢ, v⟫ bᵢ` with index in a set gives the orthogonal projection onto the closed
span of these basis vectors.

## ii. Key results

- `HilbertBasis.hasSum_norm_sq_inner` : Parseval's identity.
- `HilbertBasis.summable_norm_sq_inner` : the double sum `∑ |⟪bᵢ, xₙ⟫|²` is finite.
- `HilbertBasis.hasSum_starProjection` : the projection onto the closed span of some basis vectors.

## iii. Table of contents

- A. Parseval's identity
- B. Projections onto closed spans of basis vectors

## iv. References

* None.

-/

@[expose] public section

open scoped InnerProductSpace

namespace HilbertBasis

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {x : κ → H}

/-! ## A. Parseval's identity -/

/-- Parseval's identity `∑ |⟪bᵢ, v⟫|² = ‖v‖²`. -/
lemma hasSum_norm_sq_inner (b : HilbertBasis ι 𝕜 H) (v : H) :
    HasSum (fun i ↦ ‖⟪b i, v⟫_𝕜‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [RCLike.reCLM_apply, inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm v, ← sq,
    inner_self_eq_norm_sq] using (b.hasSum_inner_mul_inner v v).mapL RCLike.reCLM

/-- If `∑ ‖xₙ‖²` is finite, then so is the double sum `∑ |⟪bᵢ, xₙ⟫|²`. -/
lemma summable_norm_sq_inner (b : HilbertBasis ι 𝕜 H)
    (hx : Summable fun n ↦ ‖x n‖ ^ 2) : Summable fun p : κ × ι ↦ ‖⟪b p.2, x p.1⟫_𝕜‖ ^ 2 := by
  rw [summable_prod_of_nonneg fun _ ↦ sq_nonneg _]
  refine ⟨fun n ↦ (b.hasSum_norm_sq_inner (x n)).summable, ?_⟩
  simpa only [(b.hasSum_norm_sq_inner _).tsum_eq] using hx

/-! ## B. Projections onto closed spans of basis vectors -/

/-- The orthogonal projection onto the closed span of the basis vectors `bᵢ` with `i ∈ s` sends `v`
to `∑_{i ∈ s} ⟪bᵢ, v⟫ bᵢ`. -/
lemma hasSum_starProjection [CompleteSpace H] (b : HilbertBasis ι 𝕜 H) (s : Set ι) (v : H) :
    HasSum (fun i : s ↦ ⟪b i, v⟫_𝕜 • b i)
      ((Submodule.span 𝕜 (b '' s)).topologicalClosure.starProjection v) := by
  have hv : HasSum (fun i ↦ ⟪b i, v⟫_𝕜 • b i) v := by
    simpa [b.repr_apply_apply] using b.hasSum_repr v
  obtain ⟨y, hy⟩ := hv.summable.subtype (· ∈ s)
  obtain ⟨z, hz⟩ := hv.summable.subtype (· ∈ sᶜ)
  have hyK : y ∈ (Submodule.span 𝕜 (b '' s)).topologicalClosure :=
    hy.mem (Submodule.isClosed_topologicalClosure _) fun i ↦ Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem b i.2)))
  have hzK : z ∈ (Submodule.span 𝕜 (b '' s)).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    refine hz.mem (Submodule.isClosed_orthogonal _) fun i : (sᶜ : Set ι) ↦ Submodule.smul_mem _ _
      ((Submodule.isOrtho_span.mpr ?_).ge (Submodule.subset_span (Set.mem_singleton (b i))))
    rintro _ ⟨j, hj, rfl⟩ _ rfl
    exact b.orthonormal.2 (ne_of_mem_of_not_mem hj i.2)
  have hP : (Submodule.span 𝕜 (b '' s)).topologicalClosure.starProjection v = y := by
    rw [hv.unique (hy.add_compl hz), map_add, Submodule.starProjection_eq_self_iff.mpr hyK,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hzK, add_zero]
  exact hP ▸ hy

end HilbertBasis
