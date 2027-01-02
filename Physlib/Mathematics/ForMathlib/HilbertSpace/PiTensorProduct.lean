/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RingTheory.PiTensorProduct

/-!

# Inner product on finite tensor products

## i. Overview

The state vectors of a system of finitely many distinguishable particles are built from product
vectors, in which every particle has its own state vector. The overlap of two product vectors is
the product of the overlaps of the single particles. This module extends that rule to an inner
product on the algebraic tensor product of finitely many inner product spaces.

Mathlib equips `⨂[ℂ] i, E i` with the projective seminorm as a global instance. The norm of the
inner product is a different one, so the inner product is given here as an
`InnerProductSpace.Core` and not as an instance.

## ii. Key results

- `PiTensorProduct.innerForm` : the sesquilinear form with
  `⟪⨂ x_i, ⨂ y_i⟫ = ∏ ⟪x_i, y_i⟫`.
- `PiTensorProduct.innerCore` : this form is an inner product.

## iii. Table of contents

- A. Reduction to finite-dimensional subspaces
- B. The sesquilinear form
- C. Expansion in orthonormal product vectors
- D. The inner product

## iv. References

* None.
-/

@[expose] public section

noncomputable section

namespace PiTensorProduct

open Module
open scoped InnerProductSpace TensorProduct ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]

/-!
## A. Reduction to finite-dimensional subspaces
-/

/-- Every vector of the algebraic tensor product lies in the tensor product of finite-dimensional
  subspaces of the factors. -/
lemma exists_finiteDimensional_mem_range_mapIncl (x : ⨂[ℂ] i, E i) :
    ∃ V : Π i, Submodule ℂ (E i), (∀ i, FiniteDimensional ℂ (V i)) ∧
      x ∈ LinearMap.range (mapIncl V) := by
  have hx : x ∈ Submodule.span ℂ (Set.range (tprod ℂ)) := by
    rw [span_tprod_eq_top]
    exact Submodule.mem_top
  obtain ⟨t, ht, hxt⟩ := Submodule.mem_span_finite_of_mem_span hx
  choose! f hf using fun v (hv : v ∈ t) ↦ ht hv
  refine ⟨fun i ↦ Submodule.span ℂ ((fun v ↦ f v i) '' t),
    fun i ↦ FiniteDimensional.span_of_finite ℂ (t.finite_toSet.image _),
    Submodule.span_le.mpr (fun v hv ↦ ?_) hxt⟩
  refine ⟨tprod ℂ fun i ↦ ⟨f v i, Submodule.subset_span ⟨v, hv, rfl⟩⟩, ?_⟩
  simpa [mapIncl] using hf v hv

variable [Fintype ι]

/-!
## B. The sesquilinear form
-/

variable (E) in
/-- The sesquilinear form on the algebraic tensor product of finitely many inner product spaces
  whose value on two product vectors is the product of the single inner products. -/
def innerForm : (⨂[ℂ] i, E i) →ₗ⋆[ℂ] (⨂[ℂ] i, E i) →ₗ[ℂ] ℂ :=
  (map₂ fun i ↦ innerₛₗ ℂ (E := E i)).compr₂ₛₗ (constantBaseRingEquiv ι ℂ).toLinearMap

@[simp]
lemma innerForm_tprod (x y : Π i, E i) :
    innerForm E (tprod ℂ x) (tprod ℂ y) = ∏ i, ⟪x i, y i⟫_ℂ := by
  simp [innerForm, map₂_tprod_tprod]

lemma conj_innerForm (x y : ⨂[ℂ] i, E i) : conj (innerForm E y x) = innerForm E x y := by
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => simp [hx, hx']
  | smul_tprod c x =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' => rw [map_add, map_add, LinearMap.add_apply, map_add, hy, hy']
    | smul_tprod d y => simp [mul_left_comm]

/-!
## C. Expansion in orthonormal product vectors
-/

open scoped Classical in
/-- Every vector of the algebraic tensor product is a finite combination of product vectors built
  from orthonormal families of the factors. -/
lemma exists_orthonormal_sum_tprod (x : ⨂[ℂ] i, E i) :
    ∃ (n : ι → ℕ) (e : Π i, Fin (n i) → E i) (c : (Π i, Fin (n i)) → ℂ),
      (∀ i, Orthonormal ℂ (e i)) ∧ x = ∑ p, c p • tprod ℂ fun i ↦ e i (p i) := by
  obtain ⟨V, hV, y, rfl⟩ := exists_finiteDimensional_mem_range_mapIncl x
  let b (i : ι) := stdOrthonormalBasis ℂ (V i)
  refine ⟨_, fun i k ↦ b i k, (Basis.piTensorProduct fun i ↦ (b i).toBasis).repr y,
    fun i ↦ (b i).orthonormal.comp_linearIsometry (V i).subtypeₗᵢ, ?_⟩
  conv_lhs => rw [← (Basis.piTensorProduct fun i ↦ (b i).toBasis).sum_repr y]
  simp [mapIncl]

lemma innerForm_tprod_orthonormal {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    {e : Π i, κ i → E i} (he : ∀ i, Orthonormal ℂ (e i)) (p q : Π i, κ i) :
    innerForm E (tprod ℂ fun i ↦ e i (p i)) (tprod ℂ fun i ↦ e i (q i)) =
      if p = q then 1 else 0 := by
  simp [orthonormal_iff_ite.mp (he _), Fintype.prod_ite_zero, funext_iff]

open scoped Classical in
lemma innerForm_self_of_orthonormal {n : ι → ℕ} {e : Π i, Fin (n i) → E i}
    (he : ∀ i, Orthonormal ℂ (e i)) (c : (Π i, Fin (n i)) → ℂ) :
    innerForm E (∑ p, c p • tprod ℂ fun i ↦ e i (p i)) (∑ p, c p • tprod ℂ fun i ↦ e i (p i)) =
      ((∑ p, ‖c p‖ ^ 2 : ℝ) : ℂ) := by
  simp [-innerForm_tprod, innerForm_tprod_orthonormal he, Complex.mul_conj', LinearMap.sum_apply]

/-!
## D. The inner product
-/

variable (E) in
/-- The inner product on the algebraic tensor product of finitely many inner product spaces. -/
@[implicit_reducible]
def innerCore : InnerProductSpace.Core ℂ (⨂[ℂ] i, E i) where
  inner x y := innerForm E x y
  conj_inner_symm := conj_innerForm
  re_inner_nonneg x := by
    obtain ⟨n, e, c, he, rfl⟩ := exists_orthonormal_sum_tprod x
    rw [innerForm_self_of_orthonormal he]
    exact Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  add_left := by simp
  smul_left := by simp
  definite x hx := by
    obtain ⟨n, e, c, he, rfl⟩ := exists_orthonormal_sum_tprod x
    rw [innerForm_self_of_orthonormal he, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _] at hx
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (hx p hp))]

end PiTensorProduct

end
