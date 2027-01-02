/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.UnitaryAction

/-!
# Restriction of a quantum system to a subspace

## i. Overview

Some systems only have states in a closed subspace `S` of a larger Hilbert space. Every observable
`A` of the larger system is then seen as `P A P`, where `P` is the projection onto `S`. This is a
channel from the larger system to the system with Hilbert space `S`.

## ii. Key results

- `QuantumMechanics.compress` : the channel `A ↦ P A P` to a subspace.
- `QuantumMechanics.compress_unitaryReversible` : a unitary that acts on `S` by a phase does not
  change the restriction.

## iii. Table of contents

- A. The restriction channel
- B. Unitary operators that act by a phase

## iv. References

* None.
-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace QuantumMechanics

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : Submodule ℂ K) [CompleteSpace S]

/-! ## A. The restriction channel -/

/-- The restriction of the observables to the states in a closed subspace `S`. An observable `A`
becomes `P A P` for the projection `P` onto `S`. -/
noncomputable def compress : Channel (quantum K) (quantum S) :=
  .ofComplex (.mk₀
    { toFun A := S.subtypeL.adjoint ∘L A ∘L S.subtypeL
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    fun _ hA ↦ nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hA).adjoint_conj _)) <|
      ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦
        adjoint_inner_right S.subtypeL w (v : K)

variable {S}

/-- The restriction to `S` has the same matrix elements between vectors of `S`. -/
lemma inner_compress_apply (A : (quantum K).Observables) (v w : S) :
    ⟪v, ((compress S A : selfAdjoint 𝓑(S)) : 𝓑(S)) w⟫_ℂ =
      ⟪(v : K), ((A : selfAdjoint 𝓑(K)) : 𝓑(K)) w⟫_ℂ :=
  adjoint_inner_right S.subtypeL v (((A : selfAdjoint 𝓑(K)) : 𝓑(K)) w)

/-! ## B. Unitary operators that act by a phase -/

/-- A unitary that multiplies the vectors of `S` by a phase does not change the restriction of the
observables to `S`. -/
lemma compress_unitaryReversible {U : K ≃ₗᵢ[ℂ] K} {c : ℂ} (hc : ‖c‖ = 1)
    (hU : ∀ v ∈ S, U v = c • v) (A : (quantum K).Observables) :
    compress S (unitaryReversible K U A) = compress S A := by
  have hU' : ∀ v ∈ S, U.symm v = (starRingEnd ℂ c) • v := by
    intro v hv
    rw [U.symm_apply_eq, map_smul, hU v hv, smul_smul, Complex.conj_mul', hc]
    simp
  ext v
  refine congrArg _ (ext_inner_left ℂ fun w ↦ ?_)
  refine (inner_compress_apply _ _ _).trans (Eq.trans ?_ (inner_compress_apply _ _ _).symm)
  rw [coe_unitaryReversible_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    ← U.symm.inner_map_map, U.symm_apply_apply, hU' _ w.2, hU' _ v.2, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', RCLike.norm_conj, hc]
  simp

end QuantumMechanics
