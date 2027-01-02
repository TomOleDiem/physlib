/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Permutation

/-!
# Bosons and fermions

## i. Overview

The state vectors of identical bosons do not change when particles are exchanged. The state vectors
of identical fermions change their sign when two particles are exchanged. Both form a closed
subspace of the space of `N` particles and so are Hilbert spaces themselves.

## ii. Key results

- `ManyParticleSpace.bosonicSubspace` : the state vectors of identical bosons.
- `ManyParticleSpace.fermionicSubspace` : the state vectors of identical fermions.

## iii. Table of contents

- A. The two subspaces
- B. Completeness

## iv. References

* None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ManyParticleSpace

/-! ## A. The two subspaces -/

variable (ι : Type*) [Fintype ι] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The state vectors of identical bosons, which no exchange of particles changes. -/
def bosonicSubspace : Submodule ℂ (⨂ₕ _ : ι, H) where
  carrier := {v | ∀ σ, permutation ι H σ v = v}
  add_mem' hv hw σ := by rw [map_add, hv σ, hw σ]
  zero_mem' σ := map_zero _
  smul_mem' c v hv σ := by rw [map_smul, hv σ]

/-- The state vectors of identical fermions, which an exchange of two particles multiplies by
`-1`. -/
def fermionicSubspace [DecidableEq ι] : Submodule ℂ (⨂ₕ _ : ι, H) where
  carrier := {v | ∀ σ, permutation ι H σ v = Equiv.Perm.sign σ • v}
  add_mem' hv hw σ := by rw [map_add, hv σ, hw σ, smul_add]
  zero_mem' σ := by simp
  smul_mem' c v hv σ := by rw [map_smul, hv σ, smul_comm]

variable {ι H} {v : ⨂ₕ _ : ι, H}

lemma mem_bosonicSubspace_iff : v ∈ bosonicSubspace ι H ↔ ∀ σ, permutation ι H σ v = v := Iff.rfl

lemma mem_fermionicSubspace_iff [DecidableEq ι] :
    v ∈ fermionicSubspace ι H ↔ ∀ σ, permutation ι H σ v = Equiv.Perm.sign σ • v := Iff.rfl

/-! ## B. Completeness -/

lemma isClosed_bosonicSubspace : IsClosed (bosonicSubspace ι H : Set (⨂ₕ _ : ι, H)) := by
  have h : (bosonicSubspace ι H : Set (⨂ₕ _ : ι, H)) = ⋂ σ, {v | permutation ι H σ v = v} := by
    ext; simp [mem_bosonicSubspace_iff]
  rw [h]
  exact isClosed_iInter fun σ ↦ isClosed_eq (permutation ι H σ).continuous continuous_id

lemma isClosed_fermionicSubspace [DecidableEq ι] :
    IsClosed (fermionicSubspace ι H : Set (⨂ₕ _ : ι, H)) := by
  have h : (fermionicSubspace ι H : Set (⨂ₕ _ : ι, H)) =
      ⋂ σ, {v | permutation ι H σ v = Equiv.Perm.sign σ • v} := by
    ext; simp [mem_fermionicSubspace_iff]
  rw [h]
  exact isClosed_iInter fun σ ↦ isClosed_eq (permutation ι H σ).continuous
    (continuous_const_smul (Equiv.Perm.sign σ : ℤ))

instance : CompleteSpace (bosonicSubspace ι H) := isClosed_bosonicSubspace.completeSpace_coe

instance [DecidableEq ι] : CompleteSpace (fermionicSubspace ι H) :=
  isClosed_fermionicSubspace.completeSpace_coe

end ManyParticleSpace
