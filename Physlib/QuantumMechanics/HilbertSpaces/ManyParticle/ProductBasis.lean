/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Basic

/-!
# Product basis of many particles

## i. Overview

Bases of the one-particle spaces give a basis of the space of many particles. Its vectors are the
products of basis vectors.

## ii. Key results

- `ManyParticleSpace.productBasis` : the basis of products of basis vectors.

## iii. Table of contents

- A. Products of basis vectors
- B. The product basis

## iv. References

* None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ManyParticleSpace

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] {κ : ι → Type*}

/-! ## A. Products of basis vectors -/

lemma orthonormal_product {e : Π i, κ i → E i} (he : ∀ i, Orthonormal ℂ (e i)) :
    Orthonormal ℂ fun p : Π i, κ i ↦ product fun i ↦ e i (p i) := by
  classical
  refine orthonormal_iff_ite.mpr fun p q ↦ ?_
  simp [orthonormal_iff_ite.mp (he _), Fintype.prod_ite_zero, funext_iff]

/-- A product vector depends continuously on the state vector of each particle. -/
lemma continuous_product_update [DecidableEq ι] (x : Π i, E i) (i : ι) :
    Continuous fun y ↦ product (Function.update x i y) := by
  refine AddMonoidHomClass.continuous_of_bound (product.toLinearMap x i)
    (∏ j ∈ Finset.univ.erase i, ‖x j‖) fun y ↦ ?_
  rw [MultilinearMap.toLinearMap_apply, norm_product,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  refine (congrArg (· * ‖y‖) (Finset.prod_congr rfl fun j hj ↦ ?_)).le
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- A vector orthogonal to all products of basis vectors is zero. -/
lemma eq_zero_of_inner_product_basis (b : Π i, HilbertBasis (κ i) ℂ (E i)) {v : ⨂ₕ i, E i}
    (h : ∀ p : Π i, κ i, ⟪v, product fun i ↦ b i (p i)⟫_ℂ = 0) : v = 0 := by
  classical
  suffices h : ∀ (s : Finset ι) (x : Π i, E i), (∀ i ∉ s, x i ∈ Set.range (b i)) →
      ⟪v, product x⟫_ℂ = 0 from
    innerSL_inj.mp (ext_product fun x ↦ by simpa using h Finset.univ x (by simp))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose p hp using fun i ↦ hx i (Finset.notMem_empty i)
    simpa [hp] using h p
  | insert i s _ ih =>
    intro x hx
    let T : E i →L[ℂ] ℂ := innerSL ℂ v ∘L ⟨product.toLinearMap x i, continuous_product_update x i⟩
    have h0 : T = 0 := ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (b i).dense_span) <| by
        rintro _ ⟨k, rfl⟩
        refine ih _ fun j hj ↦ ?_
        obtain rfl | hji := eq_or_ne j i
        · simp
        · simpa [hji] using hx j (by simp [hji, hj])
    have hx0 : ⟪v, product (Function.update x i (x i))⟫_ℂ = 0 := congr($h0 (x i))
    rwa [Function.update_eq_self] at hx0

/-! ## B. The product basis -/

/-- The products of basis vectors form a basis of the space of many particles. -/
noncomputable def productBasis (b : Π i, HilbertBasis (κ i) ℂ (E i)) :
    HilbertBasis (Π i, κ i) ℂ (⨂ₕ i, E i) :=
  .mkOfOrthogonalEqBot (orthonormal_product fun i ↦ (b i).orthonormal) <|
    (Submodule.eq_bot_iff _).mpr fun v hv ↦ eq_zero_of_inner_product_basis b fun p ↦
      (Submodule.mem_orthogonal' _ v).mp hv _ (Submodule.subset_span ⟨p, rfl⟩)

@[simp]
lemma productBasis_apply (b : Π i, HilbertBasis (κ i) ℂ (E i)) (p : Π i, κ i) :
    productBasis b p = product fun i ↦ b i (p i) := by
  simp [productBasis]

end ManyParticleSpace
