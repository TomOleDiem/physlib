/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.State.Symmetry
public import Physlib.QuantumMechanics.HilbertSpaces.Reversible
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState

/-!
# Unitary transformations of a quantum system

## i. Overview

A unitary operator `U` transforms an observable `A` into `U A U⋆`. This is a reversible channel.
The vector state of `v` becomes the vector state of `U v`.

## ii. Key results

- `QuantumMechanics.unitaryReversible` : the reversible channels of the unitary operators.
- `QuantumMechanics.unitaryReversible_smul_vectorState` : the action on vector states.

## iii. Table of contents

- A. Reversible channels of unitary operators
- B. Vector states

## iv. References

* None.
-/

@[expose] public section

open ProbabilisticTheory Projectivization
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Reversible channels of unitary operators -/

variable (H) in
/-- A unitary `U` transforms the observables of a quantum system by `A ↦ U A U⋆`. -/
noncomputable def unitaryReversible : (H ≃ₗᵢ[ℂ] H) →* Reversible (quantum H) (quantum H) where
  toFun U := Channel.reversibleOfStarAlgEquiv U.conjStarAlgEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
lemma coe_unitaryReversible_apply (U : H ≃ₗᵢ[ℂ] H) (A : (quantum H).Observables) :
    ((unitaryReversible H U A : selfAdjoint 𝓑(H)) : 𝓑(H)) =
      U.conjStarAlgEquiv (A : selfAdjoint 𝓑(H)) := rfl

lemma unitaryReversible_symm (U : H ≃ₗᵢ[ℂ] H) :
    (unitaryReversible H U).symm = unitaryReversible H U.symm := rfl

/-! ## B. Vector states -/

/-- A unitary `U` sends the vector state of `v` to the vector state of `U v`. -/
lemma unitaryReversible_smul_vectorState (U : H ≃ₗᵢ[ℂ] H) {v : H} (hv : v ≠ 0) :
    unitaryReversible H U • vectorState (mk ℂ v hv) =
      vectorState (mk ℂ (U v) (U.map_eq_zero_iff.not.mpr hv)) := by
  ext A
  apply Complex.ofReal_injective
  rw [State.reversible_smul_apply, unitaryReversible_symm]
  refine (State.extend_apply _ _).symm.trans (Eq.trans ?_ (State.extend_apply _ A))
  rw [extend_vectorState_mk, extend_vectorState_mk, LinearIsometryEquiv.norm_map,
    coe_unitaryReversible_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    ← U.inner_map_map]
  simp

end QuantumMechanics
