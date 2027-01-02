/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.State.Prescribed
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Observables

/-!
# Product states of many particles

## i. Overview

The particles of a many-particle system can be prepared independently of each other. Any states
`α i` of the particles have a product state `ω` with `ω (a₁ ⊗ … ⊗ a_N) = α₁ a₁ * … * α_N a_N`.
For vector states this is the state of the product vector.

## ii. Key results

- `ManyParticleSpace.vectorState_product_apply` : the expectation values of a product vector.
- `ManyParticleSpace.exists_state_productObservable` : any states of the particles have a product
  state.

## iii. Table of contents

- A. Vector states
- B. Arbitrary states

## iv. References

* None.
-/

@[expose] public section

open ProbabilisticTheory QuantumMechanics Projectivization
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace ManyParticleSpace

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-! ## A. Vector states -/

/-- In a product vector the expectation values of the particles multiply. -/
lemma vectorState_product_apply {v : Π i, E i} (hv : ∀ i, v i ≠ 0)
    (a : Π i, (quantum (E i)).Observables) :
    vectorState (mk ℂ (product v) (product_ne_zero hv)) (productObservable a) =
      ∏ i, vectorState (mk ℂ (v i) (hv i)) (a i) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  refine (State.extend_apply _ _).symm.trans (Eq.trans ?_
    (Finset.prod_congr rfl fun i _ ↦ State.extend_apply _ (a i)))
  have hnorm : (‖product v‖ : ℂ) ^ 2 = ∏ i, (‖v i‖ : ℂ) ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K] using inner_product v v
  simp only [extend_vectorState_mk, hnorm, Finset.prod_div_distrib]
  refine congrArg (· / _) ((congrArg _ (productOperator_product _ v)).trans (inner_product _ _))

/-! ## B. Arbitrary states -/

/-- An observable with positive expectation values in all vector states is positive. -/
lemma nonneg_of_forall_vectorState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : (quantum H).Observables}
    (h : ∀ v (hv : v ≠ 0), 0 ≤ vectorState (mk ℂ v hv) A) : 0 ≤ A := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨(A : selfAdjoint 𝓑(H)).2, fun v ↦ ?_⟩)
  obtain rfl | hv := eq_or_ne v 0
  · simp [ContinuousLinearMap.reApplyInnerSelf_apply]
  have h1 := State.extend_apply (vectorState (mk ℂ v hv)) A
  rw [extend_vectorState_mk, div_eq_iff (by simpa using hv)] at h1
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, h1]
  norm_cast
  exact mul_nonneg (h v hv) (by positivity)

/-- Let the combination `∑ c a • a₁ ⊗ … ⊗ a_N` have a positive expectation value whenever particle
`i` is in a vector state. Then it has a positive expectation value in every state of particle
`i`. -/
lemma linearCombination_nonneg_of_update [DecidableEq ι] (α : Π i, (quantum (E i)).State) (i : ι)
    (c : (Π i, (quantum (E i)).Observables) →₀ ℝ)
    (h : ∀ v (hv : v ≠ 0), 0 ≤ Finsupp.linearCombination ℝ
      (fun a ↦ ∏ j, Function.update α i (vectorState (mk ℂ v hv)) j (a j)) c) :
    0 ≤ Finsupp.linearCombination ℝ (fun a ↦ ∏ j, α j (a j)) c := by
  let B := Finsupp.linearCombination ℝ
    (fun a : Π i, (quantum (E i)).Observables ↦ (∏ j ∈ Finset.univ.erase i, α j (a j)) • a i) c
  have hB (β : (quantum (E i)).State) : β B =
      Finsupp.linearCombination ℝ (fun a ↦ ∏ j, Function.update α i β j (a j)) c := by
    simp only [B, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    refine congrArg₂ _ (Finset.prod_congr rfl fun j hj ↦ ?_) rfl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h0 : 0 ≤ B := nonneg_of_forall_vectorState fun v hv ↦ (h v hv).trans_eq (hB _).symm
  simpa [hB] using map_nonneg (α i) h0

/-- Any states `α i` of the particles have a product state. -/
theorem exists_state_productObservable (α : Π i, (quantum (E i)).State) :
    ∃ ω : (quantum (⨂ₕ i, E i)).State, ∀ a, ω (productObservable a) = ∏ i, α i (a i) := by
  classical
  refine State.exists_forall_apply_eq productObservable _ (k₀ := 1) productObservable_one
    (Finset.prod_eq_one fun i _ ↦ map_one (α i)) fun c hc ↦ ?_
  suffices h : ∀ (s : Finset ι) (α : Π i, (quantum (E i)).State),
      (∀ i ∉ s, ∃ v, ∃ hv : v ≠ 0, α i = vectorState (mk ℂ v hv)) →
        0 ≤ Finsupp.linearCombination ℝ (fun a ↦ ∏ i, α i (a i)) c from h Finset.univ α (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro α hα
    choose v hv hα using fun i ↦ hα i (Finset.notMem_empty i)
    refine (map_nonneg (vectorState (mk ℂ (product v) (product_ne_zero hv))) hc).trans_eq ?_
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hα]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (vectorState_product_apply hv a)
  | insert i s _ ih =>
    refine fun α hα ↦ linearCombination_nonneg_of_update α i c fun v hv ↦ ih _ fun j hj ↦ ?_
    obtain rfl | hji := eq_or_ne j i
    · exact ⟨v, hv, by simp⟩
    · simpa [hji] using hα j (by simp [hji, hj])

end ManyParticleSpace
