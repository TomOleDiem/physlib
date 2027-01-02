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

The inner product of a tensor product of finitely many inner product spaces.

## i. Overview

The tensor product of finitely many inner product spaces has the inner product with
`⟪⨂ xᵢ, ⨂ yᵢ⟫ = ∏ ⟪xᵢ, yᵢ⟫`. Mathlib has this for two factors. It is given as an
`InnerProductSpace.Core` because Mathlib already has the projective seminorm as an instance on
`⨂[𝕜] i, E i`.

## ii. Key results

- `PiTensorProduct.innerCore` : the inner product on `⨂[𝕜] i, E i`.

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

variable {𝕜 ι : Type*} [RCLike 𝕜] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace 𝕜 (E i)]

/-!
## A. Reduction to finite-dimensional subspaces
-/

/-- Every vector of the algebraic tensor product lies in the tensor product of finite-dimensional
  subspaces of the factors. -/
lemma exists_finiteDimensional_mem_range_mapIncl (x : ⨂[𝕜] i, E i) :
    ∃ V : Π i, Submodule 𝕜 (E i), (∀ i, FiniteDimensional 𝕜 (V i)) ∧
      x ∈ LinearMap.range (mapIncl V) := by
  have hx : x ∈ Submodule.span 𝕜 (Set.range (tprod 𝕜)) := by
    rw [span_tprod_eq_top]
    exact Submodule.mem_top
  obtain ⟨t, ht, hxt⟩ := Submodule.mem_span_finite_of_mem_span hx
  choose! f hf using fun v (hv : v ∈ t) ↦ ht hv
  refine ⟨fun i ↦ Submodule.span 𝕜 ((fun v ↦ f v i) '' t),
    fun i ↦ FiniteDimensional.span_of_finite 𝕜 (t.finite_toSet.image _),
    Submodule.span_le.mpr (fun v hv ↦ ?_) hxt⟩
  refine ⟨tprod 𝕜 fun i ↦ ⟨f v i, Submodule.subset_span ⟨v, hv, rfl⟩⟩, ?_⟩
  simpa [mapIncl] using hf v hv

variable [Fintype ι]

/-!
## B. The sesquilinear form
-/

variable (𝕜 E) in
/-- The sesquilinear form on the algebraic tensor product of finitely many inner product spaces
  whose value on two product vectors is the product of the single inner products. -/
def innerForm : (⨂[𝕜] i, E i) →ₗ⋆[𝕜] (⨂[𝕜] i, E i) →ₗ[𝕜] 𝕜 :=
  (map₂ fun i ↦ innerₛₗ 𝕜 (E := E i)).compr₂ₛₗ (constantBaseRingEquiv ι 𝕜).toLinearMap

@[simp]
lemma innerForm_tprod (x y : Π i, E i) :
    innerForm 𝕜 E (tprod 𝕜 x) (tprod 𝕜 y) = ∏ i, ⟪x i, y i⟫_𝕜 := by
  simp [innerForm, map₂_tprod_tprod]

lemma conj_innerForm (x y : ⨂[𝕜] i, E i) : conj (innerForm 𝕜 E y x) = innerForm 𝕜 E x y := by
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
lemma exists_orthonormal_sum_tprod (x : ⨂[𝕜] i, E i) :
    ∃ (n : ι → ℕ) (e : Π i, Fin (n i) → E i) (c : (Π i, Fin (n i)) → 𝕜),
      (∀ i, Orthonormal 𝕜 (e i)) ∧ x = ∑ p, c p • tprod 𝕜 fun i ↦ e i (p i) := by
  obtain ⟨V, hV, y, rfl⟩ := exists_finiteDimensional_mem_range_mapIncl x
  let b (i : ι) := stdOrthonormalBasis 𝕜 (V i)
  refine ⟨_, fun i k ↦ b i k, (Basis.piTensorProduct fun i ↦ (b i).toBasis).repr y,
    fun i ↦ (b i).orthonormal.comp_linearIsometry (V i).subtypeₗᵢ, ?_⟩
  conv_lhs => rw [← (Basis.piTensorProduct fun i ↦ (b i).toBasis).sum_repr y]
  simp [mapIncl]

lemma innerForm_tprod_orthonormal {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    {e : Π i, κ i → E i} (he : ∀ i, Orthonormal 𝕜 (e i)) (p q : Π i, κ i) :
    innerForm 𝕜 E (tprod 𝕜 fun i ↦ e i (p i)) (tprod 𝕜 fun i ↦ e i (q i)) =
      if p = q then 1 else 0 := by
  simp [orthonormal_iff_ite.mp (he _), Fintype.prod_ite_zero, funext_iff]

open scoped Classical in
lemma innerForm_self_of_orthonormal {n : ι → ℕ} {e : Π i, Fin (n i) → E i}
    (he : ∀ i, Orthonormal 𝕜 (e i)) (c : (Π i, Fin (n i)) → 𝕜) :
    innerForm 𝕜 E (∑ p, c p • tprod 𝕜 fun i ↦ e i (p i)) (∑ p, c p • tprod 𝕜 fun i ↦ e i (p i)) =
      ((∑ p, ‖c p‖ ^ 2 : ℝ) : 𝕜) := by
  simp [-innerForm_tprod, innerForm_tprod_orthonormal he, RCLike.mul_conj, LinearMap.sum_apply]

/-!
## D. The inner product
-/

variable (𝕜 E) in
/-- The inner product on the algebraic tensor product of finitely many inner product spaces. -/
@[implicit_reducible]
def innerCore : InnerProductSpace.Core 𝕜 (⨂[𝕜] i, E i) where
  inner x y := innerForm 𝕜 E x y
  conj_inner_symm := conj_innerForm
  re_inner_nonneg x := by
    obtain ⟨n, e, c, he, rfl⟩ := exists_orthonormal_sum_tprod x
    exact (Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖c p‖).trans_eq <|
      ((congrArg RCLike.re (innerForm_self_of_orthonormal he c)).trans (RCLike.ofReal_re _)).symm
  add_left := by simp
  smul_left := by simp
  definite x hx := by
    obtain ⟨n, e, c, he, rfl⟩ := exists_orthonormal_sum_tprod x
    rw [innerForm_self_of_orthonormal he, RCLike.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _] at hx
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (hx p hp))]

end PiTensorProduct

end
