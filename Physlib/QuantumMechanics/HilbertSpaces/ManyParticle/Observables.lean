/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.Analysis.Normed.Operator.Extend
public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import Physlib.Mathematics.ForMathlib.PiInduction
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Basic

/-!
# Product observables of many particles

The product of one observable for each particle.

## i. Overview

Observables `a i` of the particles have a product `a₁ ⊗ … ⊗ a_N`. In a product vector its
expectation value is the product of the expectation values of the particles. The product is linear
in every factor and the product of positive observables is positive.

## ii. Key results

- `ManyParticleSpace.productOperator` : the product of bounded operators.
- `ManyParticleSpace.productObservable` : the product of observables.
- `ManyParticleSpace.productObservable_nonneg` : products of positive observables are positive.

## iii. Table of contents

- A. Products of operators
- B. Products of observables

## iv. References

* None.
-/

@[expose] public section

noncomputable section

open ProbabilisticTheory QuantumMechanics ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

namespace ManyParticleSpace

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]

/-! ## A. Products of operators -/

/-- The product of operators on the superpositions of product vectors. -/
def mapAlgebraic (A : Π i, 𝓑(E i)) :
    AlgebraicManyParticleSpace E →ₗ[ℂ] AlgebraicManyParticleSpace E :=
  PiTensorProduct.map fun i ↦ (A i).toLinearMap

lemma mapAlgebraic_update [DecidableEq ι] (A : Π i, 𝓑(E i)) (i : ι) (B : 𝓑(E i)) :
    mapAlgebraic (Function.update A i B) = PiTensorProduct.mapMultilinear ℂ E E
      (Function.update (fun j ↦ (A j).toLinearMap) i B.toLinearMap) :=
  congrArg PiTensorProduct.map <| funext fun j ↦
    Function.apply_update (fun _ C ↦ ContinuousLinearMap.toLinearMap C) A i B j

/-- The product of operators as a linear map of the operator of particle `i`. -/
def mapFactor [DecidableEq ι] (A : Π i, 𝓑(E i)) (i : ι) :
    𝓑(E i) →ₗ[ℂ] AlgebraicManyParticleSpace E →ₗ[ℂ] AlgebraicManyParticleSpace E where
  toFun B := mapAlgebraic (Function.update A i B)
  map_add' B C := by
    rw [mapAlgebraic_update, mapAlgebraic_update, mapAlgebraic_update]
    exact (PiTensorProduct.mapMultilinear ℂ E E).map_update_add _ i _ _
  map_smul' c B := by
    rw [mapAlgebraic_update, mapAlgebraic_update]
    exact (PiTensorProduct.mapMultilinear ℂ E E).map_update_smul _ i c _

variable [∀ i, CompleteSpace (E i)]

/-- The product of unitary operators preserves the norm. -/
lemma norm_mapAlgebraic_of_mem_unitary {A : Π i, 𝓑(E i)} (hA : ∀ i, A i ∈ unitary 𝓑(E i))
    (v : AlgebraicManyParticleSpace E) : ‖mapAlgebraic A v‖ = ‖v‖ := by
  refine norm_apply_of_innerForm_tprod (PiTensorProduct.map fun i ↦ (A i).toLinearMap)
    (fun x y ↦ ?_) v
  simp [inner_map_map_of_mem_unitary (hA _)]

/-- The product of bounded operators is bounded. Every operator is a superposition of unitary
operators, whose product preserves the norm. -/
lemma mapAlgebraic_mem_range_coeLM (A : Π i, 𝓑(E i)) :
    mapAlgebraic A ∈ (coeLM ℂ : 𝓑(AlgebraicManyParticleSpace E) →ₗ[ℂ] _).range := by
  classical
  refine Function.forall_of_forall_mem_of_update (P := fun A ↦ mapAlgebraic A ∈ (coeLM ℂ).range)
    (fun i ↦ (unitary 𝓑(E i) : Set 𝓑(E i))) (fun U hU ↦ ?_) (fun A i hA ↦ ?_) A
  · exact ⟨(mapAlgebraic U).mkContinuous 1 fun v ↦ by
      rw [norm_mapAlgebraic_of_mem_unitary hU, one_mul], rfl⟩
  · have h := (Submodule.span_le (p := (coeLM ℂ).range.comap (mapFactor A i))).mpr hA
    rw [← Function.update_eq_self i A]
    exact h ((CStarAlgebra.span_unitary (A := 𝓑(E i))).ge Submodule.mem_top)

/-- The extension of a product of operators to the Hilbert space. -/
def mapL (A : Π i, 𝓑(E i)) : 𝓑(⨂ₕ i, E i) :=
  ((ofAlgebraic E).toLinearMap ∘ₗ mapAlgebraic A).extendOfNorm (ofAlgebraic E).toLinearMap

lemma mapL_product (A : Π i, 𝓑(E i)) (x : Π i, E i) :
    mapL A (product x) = product fun i ↦ A i (x i) := by
  obtain ⟨T, hT⟩ := mapAlgebraic_mem_range_coeLM A
  exact (LinearMap.extendOfNorm_eq (denseRange_ofAlgebraic E)
    ⟨‖T‖, by simpa [← hT] using T.le_opNorm⟩
    (PiTensorProduct.tprod ℂ x)).trans
      (congrArg (ofAlgebraic E) (PiTensorProduct.map_tprod _ x))

lemma mapL_update_product [DecidableEq ι] (A : Π i, 𝓑(E i)) (i : ι) (B : 𝓑(E i)) (x : Π i, E i) :
    mapL (Function.update A i B) (product x) =
      product (Function.update (fun j ↦ A j (x j)) i (B (x i))) :=
  (mapL_product _ x).trans <| congrArg product <| funext fun j ↦
    Function.apply_update (fun j (C : 𝓑(E j)) ↦ C (x j)) A i B j

/-- The product `A₁ ⊗ … ⊗ A_N` of operators, in which `A i` acts on particle `i`. -/
def productOperator : (Π i, 𝓑(E i)) →ₘₗ[ℂ] 𝓑(⨂ₕ i, E i) where
  toFun := mapL
  map_update_add' A i B C := by ext; simp [mapL_update_product]
  map_update_smul' A i c B := by ext; simp [mapL_update_product]

@[simp]
lemma productOperator_product (A : Π i, 𝓑(E i)) (x : Π i, E i) :
    productOperator A (product x) = product fun i ↦ A i (x i) := mapL_product A x

lemma productOperator_one : productOperator (1 : Π i, 𝓑(E i)) = 1 := by
  ext; simp

lemma productOperator_mul (A B : Π i, 𝓑(E i)) :
    productOperator (A * B) = productOperator A * productOperator B := by
  ext; simp

lemma productOperator_star (A : Π i, 𝓑(E i)) :
    productOperator (star A) = star (productOperator A) := by
  ext x
  refine innerSL_inj.mp (ext_product fun y ↦ ?_)
  simp [star_eq_adjoint, adjoint_inner_left]

/-! ## B. Products of observables -/

/-- The product `a₁ ⊗ … ⊗ a_N` of observables of the particles. -/
def productObservable : (Π i, (quantum (E i)).Observables) →ₘₗ[ℝ]
    (quantum (⨂ₕ i, E i)).Observables :=
  ((productOperator.restrictScalars ℝ).compLinearMap fun i ↦
    (selfAdjoint.submodule ℝ 𝓑(E i)).subtype).codRestrict (selfAdjoint.submodule ℝ _) fun a ↦
      (productOperator_star _).symm.trans <|
        congrArg productOperator (funext fun i ↦ (a i : selfAdjoint 𝓑(E i)).2)

lemma coe_productObservable (a : Π i, (quantum (E i)).Observables) :
    ((productObservable a : selfAdjoint 𝓑(⨂ₕ i, E i)) : 𝓑(⨂ₕ i, E i)) =
      productOperator fun i ↦ ((a i : selfAdjoint 𝓑(E i)) : 𝓑(E i)) := rfl

/-- The product of positive observables is positive. -/
lemma productObservable_nonneg {a : Π i, (quantum (E i)).Observables} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ productObservable a := by
  choose b hb using fun i ↦
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (show 0 ≤ ((a i : selfAdjoint 𝓑(E i)) : 𝓑(E i)) from ha i)
  have h : productOperator (fun i ↦ ((a i : selfAdjoint 𝓑(E i)) : 𝓑(E i))) =
      star (productOperator b) * productOperator b := by
    rw [← productOperator_star, ← productOperator_mul]
    exact congrArg _ (funext hb)
  exact (star_mul_self_nonneg (productOperator b)).trans_eq h.symm

/-- The product of certain outcomes is the certain outcome. -/
@[simp]
lemma productObservable_one : productObservable (1 : Π i, (quantum (E i)).Observables) = 1 :=
  Subtype.ext productOperator_one

end ManyParticleSpace

end
