/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Basic

/-!
# Exchange of particles

The permutations of `N` particles of the same kind act by unitary operators.

## i. Overview

Particles of the same kind have the same one-particle Hilbert space `H`. A permutation of the
particles then acts on the state vectors by a unitary operator, which permutes the factors of every
product vector.

## ii. Key results

- `ManyParticleSpace.permutation` : the unitary action of the permutations of the particles.
- `ManyParticleSpace.permutation_product` : a permutation permutes the factors of a product vector.

## iii. Table of contents

- A. Permutations of the particles

## iv. References

* None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ManyParticleSpace

variable (ι : Type*) [Fintype ι] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Permutations of the particles -/

/-- The unitary operator of a permutation `σ`, which gives the state vector of particle `i` to
particle `σ i`. -/
def permute (σ : Equiv.Perm ι) : (⨂ₕ _ : ι, H) ≃ₗᵢ[ℂ] ⨂ₕ _ : ι, H :=
  (PiTensorProduct.reindex ℂ (fun _ ↦ H) σ).extendOfIsometry (ofAlgebraic _).toLinearMap
    (ofAlgebraic _).toLinearMap (denseRange_ofAlgebraic _) (denseRange_ofAlgebraic _) <| by
      refine fun v ↦ ((ofAlgebraic _).norm_map _).trans
        (Eq.trans ?_ ((ofAlgebraic _).norm_map v).symm)
      refine norm_apply_of_innerForm_tprod (PiTensorProduct.reindex ℂ (fun _ ↦ H) σ).toLinearMap
        (fun x y ↦ ?_) v
      simpa using Equiv.prod_comp σ.symm fun i ↦ ⟪x i, y i⟫_ℂ

variable {ι H}

lemma permute_product (σ : Equiv.Perm ι) (x : ι → H) :
    permute ι H σ (product x) = product (x ∘ σ.symm) :=
  (LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _).trans <|
    congrArg (ofAlgebraic _) (PiTensorProduct.reindex_tprod _ _)

variable (ι H) in
/-- The permutations of the particles act on the state vectors by unitary operators. -/
def permutation : Equiv.Perm ι →* ((⨂ₕ _ : ι, H) ≃ₗᵢ[ℂ] ⨂ₕ _ : ι, H) where
  toFun := permute ι H
  map_one' := LinearIsometryEquiv.toContinuousLinearEquiv_injective <|
    ContinuousLinearEquiv.coe_injective <| by ext x; exact permute_product 1 x
  map_mul' σ τ := LinearIsometryEquiv.toContinuousLinearEquiv_injective <|
    ContinuousLinearEquiv.coe_injective <| by
      ext x
      exact (permute_product (σ * τ) x).trans
        ((congrArg _ (permute_product τ x)).trans (permute_product σ _)).symm

/-- A permutation of the particles permutes the factors of a product vector. -/
@[simp]
lemma permutation_product (σ : Equiv.Perm ι) (x : ι → H) :
    permutation ι H σ (product x) = product (x ∘ σ.symm) := permute_product σ x

lemma inner_product_permutation (σ : Equiv.Perm ι) (x : ι → H) (v : ⨂ₕ _ : ι, H) :
    ⟪product (x ∘ σ), v⟫_ℂ = ⟪product x, permutation ι H σ v⟫_ℂ := by
  rw [← (permutation ι H σ).inner_map_map, permutation_product,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end ManyParticleSpace

end
