/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Dephasing
public import Physlib.ProbabilisticTheory.Channel.Relaxation
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Dephasing of a quantum system

The loss of coherence between orthogonal subspaces of a Hilbert space.

## i. Overview

Orthogonal projections `Pᵢ` with sum `1` split the Hilbert space of a quantum system into
orthogonal subspaces. Complete dephasing turns a density operator `ρ` into `∑ Pᵢ ρ Pᵢ`. This is
the state after a projective measurement whose outcome is not read.

An environment that measures the system at random times with rate `γ` dephases it gradually. The
coherences `Pᵢ A Pⱼ` with `i ≠ j` decay as `exp (-γ t)`.

## ii. Key results

- `QuantumMechanics.QuantumChannel.dephasing` : complete dephasing as a quantum channel.
- `QuantumMechanics.QuantumChannel.dephasingSemigroup` : dephasing at a constant rate.
- `QuantumMechanics.QuantumChannel.mul_extend_dephasingSemigroup_mul` : the exponential decay of
  coherences.
- `QuantumMechanics.DensityOperator.dephasing` : the dephased density operator `∑ Pᵢ ρ Pᵢ`.
- `QuantumMechanics.DensityOperator.toState_dephasing` : dephasing density operators is dual to
  dephasing observables.

## iii. Table of contents

- A. The dephasing channel
- B. Dephasing at a constant rate
- C. Dephased density operators

## iv. References

* None.

-/

@[expose] public section

open ContinuousLinearMap ProbabilisticTheory
open scoped NNReal

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] {P : ι → 𝓑(H)} (hP : CompleteOrthogonalIdempotents P)
  (hP' : ∀ i, IsSelfAdjoint (P i))

/-! ## A. The dephasing channel -/

/-- Complete dephasing `A ↦ ∑ Pᵢ A Pᵢ` as a quantum channel. -/
noncomputable def QuantumChannel.dephasing : QuantumChannel H H :=
  ⟨Channel.dephasing hP hP', Channel.isCompletelyPositive_dephasing hP hP'⟩

/-! ## B. Dephasing at a constant rate -/

/-- The quantum channels of a system that is dephased at random times with rate `γ`. -/
noncomputable def QuantumChannel.dephasingSemigroup (γ : ℝ≥0) :
    AddChar ℝ≥0 (QuantumChannel H H) where
  toFun t := ⟨Channel.relaxation (Channel.isIdempotentElem_dephasing hP hP') γ t,
    Channel.isCompletelyPositive_id.mix (Channel.isCompletelyPositive_dephasing hP hP') _⟩
  map_zero_eq_one' := Subtype.ext (AddChar.map_zero_eq_one _)
  map_add_eq_mul' s t := Subtype.ext (AddChar.map_add_eq_mul _ s t)

/-- Dephasing at rate `γ` mixes an operator with its complete dephasing. -/
lemma QuantumChannel.extend_dephasingSemigroup (γ t : ℝ≥0) (A : 𝓑(H)) :
    (dephasingSemigroup hP hP' γ t).1.extend A =
      Real.exp (-(γ * t)) • A + (1 - Real.exp (-(γ * t))) • ∑ i, P i * A * P i := by
  simp [dephasingSemigroup, Channel.relaxation]

/-- The coherences `Pᵢ A Pⱼ` with `i ≠ j` decay exponentially with rate `γ`. -/
lemma QuantumChannel.mul_extend_dephasingSemigroup_mul (γ t : ℝ≥0) (A : 𝓑(H)) {i j : ι}
    (h : i ≠ j) : P i * (dephasingSemigroup hP hP' γ t).1.extend A * P j =
      Real.exp (-(γ * t)) • (P i * A * P j) := by
  rw [extend_dephasingSemigroup, ← Channel.extend_dephasing hP hP', mul_add, add_mul]
  simp only [mul_smul_comm, smul_mul_assoc, Channel.mul_extend_dephasing_mul hP hP' h, smul_zero,
    add_zero]

/-! ## C. Dephased density operators -/

/-- Complete dephasing turns the density operator `ρ` into `∑ Pᵢ ρ Pᵢ`. -/
noncomputable def DensityOperator.dephasing (ρ : DensityOperator H) : DensityOperator H :=
  ⟨∑ i, P i • ρ.1.mulRight (P i), by
    rw [map_sum]
    refine Finset.sum_nonneg ?_
    intro i _
    simpa [mul_assoc] using (hP' i).conjugate_nonneg ρ.2.1, by
    simp only [map_sum, TraceClass.trace_smul_mulRight, (hP.idem _).eq]
    rw [← map_sum, ← Finset.sum_smul, hP.complete, one_smul, ρ.2.2]⟩

/-- The state of the dephased density operator is the state of `ρ` after the dephasing channel. -/
lemma DensityOperator.toState_dephasing (ρ : DensityOperator H) :
    (dephasing hP hP' ρ).toState = ρ.toState.comap (QuantumChannel.dephasing hP hP').1 := by
  ext A
  rw [State.comap_apply, toState_apply, toState_apply, TraceClass.trace_mulRight,
    TraceClass.trace_mulRight, QuantumChannel.dephasing, ← Channel.extend_apply,
    Channel.extend_dephasing]
  simp only [dephasing, Finset.smul_sum, Finset.sum_smul, map_sum, smul_smul,
    TraceClass.trace_smul_mulRight, mul_assoc]

end QuantumMechanics
