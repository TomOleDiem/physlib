/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Dephasing
public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.PauliChannel

/-!
# Dephasing of a qubit

Dephasing in the computational basis is a Pauli channel.

## i. Overview

A qubit that loses its coherence in the computational basis keeps the Pauli operator `Z`. The
operators `X` and `Y` shrink. Complete dephasing sends them to zero. Dephasing at rate `γ`
multiplies them by `exp (-γ t)`, so the Bloch ball contracts onto the `z`-axis.

## ii. Key results

- `QuantumMechanics.Qubit.basisProjection` : the projections onto the computational basis states.
- `QuantumMechanics.Qubit.dephasing_eq_pauliChannel` : complete dephasing is the Pauli channel with
  parameters `(0, 0, 1)`.
- `QuantumMechanics.Qubit.dephasingSemigroup_eq_pauliChannel` : dephasing at rate `γ` is the Pauli
  channel with parameters `(exp (-γ t), exp (-γ t), 1)`.

## iii. Table of contents

- A. The computational basis
- B. Dephasing as a Pauli channel

## iv. References

* None.

-/

@[expose] public section

open QuantumMechanics.FiniteHilbertSpace ProbabilisticTheory
open scoped NNReal

namespace QuantumMechanics.Qubit

/-! ## A. The computational basis -/

/-- The projection onto the `i`-th computational basis state of a qubit. -/
noncomputable def basisProjection (i : Fin 2) : 𝓑(Qubit) :=
  toOperator (Matrix.diagonal (Pi.single i 1))

lemma completeOrthogonalIdempotents_basisProjection :
    CompleteOrthogonalIdempotents basisProjection :=
  (CompleteOrthogonalIdempotents.single (fun _ : Fin 2 ↦ ℂ)).map
    ((RingHomClass.toRingHom (toOperator (d := Fin 2))).comp (Matrix.diagonalRingHom (Fin 2) ℂ))

lemma isSelfAdjoint_basisProjection (i : Fin 2) : IsSelfAdjoint (basisProjection i) := by
  refine IsSelfAdjoint.map toOperator ?_
  simp [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

lemma basisProjection_zero : basisProjection 0 = (1 / 2 : ℂ) • (1 + pauli 3) := by
  rw [basisProjection, pauli_three, ← map_one toOperator, ← map_add, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

lemma basisProjection_one : basisProjection 1 = (1 / 2 : ℂ) • (1 - pauli 3) := by
  rw [basisProjection, pauli_three, ← map_one toOperator, ← map_sub, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Complete dephasing in the computational basis averages an operator with its conjugation by the
Pauli operator `Z`. -/
lemma sum_basisProjection_mul_mul (A : 𝓑(Qubit)) :
    ∑ i, basisProjection i * A * basisProjection i = (1 / 2 : ℂ) • (A + pauliConj 3 A) := by
  simp only [Fin.sum_univ_two, basisProjection_zero, basisProjection_one, pauliConj_apply,
    smul_mul_assoc, mul_smul_comm, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one]
  module

/-! ## B. Dephasing as a Pauli channel -/

/-- The parameters of partial dephasing lie in the Fujiwara–Algoet tetrahedron. -/
lemma IsFujiwaraAlgoetTetrahedron.dephasing {η : ℝ} (h₀ : 0 ≤ η)
    (h₁ : η ≤ 1) : IsFujiwaraAlgoetTetrahedron η η 1 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Dephasing at rate `γ` is the Pauli channel with parameters `(exp (-γ t), exp (-γ t), 1)`. -/
lemma dephasingSemigroup_eq_pauliChannel (γ t : ℝ≥0) :
    QuantumChannel.dephasingSemigroup completeOrthogonalIdempotents_basisProjection
      isSelfAdjoint_basisProjection γ t = pauliChannel (Real.exp (-(γ * t))) (Real.exp (-(γ * t))) 1
        (.dephasing (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by simp; positivity))) := by
  ext A : 3
  rw [← Channel.extend_apply, ← Channel.extend_apply, QuantumChannel.extend_dephasingSemigroup,
    sum_basisProjection_mul_mul, pauliChannel_extend_apply, pauliMap_apply]
  simp only [← Complex.coe_smul, pauliConj_zero]
  push_cast
  module

/-- Complete dephasing in the computational basis is the Pauli channel with parameters
`(0, 0, 1)`. -/
lemma dephasing_eq_pauliChannel :
    QuantumChannel.dephasing completeOrthogonalIdempotents_basisProjection
      isSelfAdjoint_basisProjection = pauliChannel 0 0 1 (.dephasing le_rfl zero_le_one) := by
  ext A : 3
  rw [← Channel.extend_apply, ← Channel.extend_apply, QuantumChannel.dephasing,
    Channel.extend_dephasing, sum_basisProjection_mul_mul, pauliChannel_extend_apply,
    pauliMap_apply, pauliConj_zero]
  push_cast
  module

end QuantumMechanics.Qubit
