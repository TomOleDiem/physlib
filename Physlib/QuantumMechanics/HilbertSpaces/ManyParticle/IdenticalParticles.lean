/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.PermCharacter
public import Physlib.QuantumMechanics.HilbertSpaces.Compression
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Observables
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Permutation

/-!
# Identical particles

The state vectors of identical bosons and fermions.

## i. Overview

No experiment can tell identical particles apart. An exchange of particles then does not change the
state. The state vector of bosons stays the same. The state vector of fermions is multiplied by the
sign of the permutation. There are no other possibilities for a state given by a vector.

## ii. Key results

- `ManyParticleSpace.bosonicSubspace` : the state vectors of identical bosons.
- `ManyParticleSpace.fermionicSubspace` : the state vectors of identical fermions.
- `ManyParticleSpace.isInvariant_vectorState_iff` : no exchange changes the state of a vector
  exactly when the vector is bosonic or fermionic.
- `ManyParticleSpace.compress_bosonicSubspace_permute` and
  `ManyParticleSpace.compress_fermionicSubspace_permute` : bosons and fermions do not show which
  particle an observable belongs to.

## iii. Table of contents

- A. Bosons and fermions
- B. States that no exchange changes
- C. Observables of identical particles

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory QuantumMechanics Equiv Projectivization
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace ManyParticleSpace

/-! ## A. Bosons and fermions -/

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
  carrier := {v | ∀ σ, permutation ι H σ v = Perm.sign σ • v}
  add_mem' hv hw σ := by rw [map_add, hv σ, hw σ, smul_add]
  zero_mem' σ := by simp
  smul_mem' c v hv σ := by rw [map_smul, hv σ, smul_comm]

variable {ι H} {v : ⨂ₕ _ : ι, H}

lemma mem_bosonicSubspace_iff : v ∈ bosonicSubspace ι H ↔ ∀ σ, permutation ι H σ v = v := Iff.rfl

lemma mem_fermionicSubspace_iff [DecidableEq ι] :
    v ∈ fermionicSubspace ι H ↔ ∀ σ, permutation ι H σ v = Perm.sign σ • v := Iff.rfl

lemma isClosed_bosonicSubspace : IsClosed (bosonicSubspace ι H : Set (⨂ₕ _ : ι, H)) := by
  have h : (bosonicSubspace ι H : Set (⨂ₕ _ : ι, H)) = ⋂ σ, {v | permutation ι H σ v = v} := by
    ext; simp [mem_bosonicSubspace_iff]
  rw [h]
  exact isClosed_iInter fun σ ↦ isClosed_eq (permutation ι H σ).continuous continuous_id

lemma isClosed_fermionicSubspace [DecidableEq ι] :
    IsClosed (fermionicSubspace ι H : Set (⨂ₕ _ : ι, H)) := by
  have h : (fermionicSubspace ι H : Set (⨂ₕ _ : ι, H)) =
      ⋂ σ, {v | permutation ι H σ v = Perm.sign σ • v} := by
    ext; simp [mem_fermionicSubspace_iff]
  rw [h]
  exact isClosed_iInter fun σ ↦ isClosed_eq (permutation ι H σ).continuous
    (continuous_const_smul (Perm.sign σ : ℤ))

instance : CompleteSpace (bosonicSubspace ι H) := isClosed_bosonicSubspace.completeSpace_coe

instance [DecidableEq ι] : CompleteSpace (fermionicSubspace ι H) :=
  isClosed_fermionicSubspace.completeSpace_coe

/-! ## B. States that no exchange changes -/

/-- The phases by which the exchanges multiply a state vector form a character of the symmetric
group. -/
lemma exists_character_of_forall_smul (hv : v ≠ 0) (h : ∀ σ, ∃ c : ℂ, c • v = permutation ι H σ v) :
    ∃ χ : Perm ι →* ℂ, ∀ σ, permutation ι H σ v = χ σ • v := by
  choose c hc using h
  refine ⟨⟨⟨c, smul_left_injective ℂ hv (by simp [hc])⟩, fun σ τ ↦ smul_left_injective ℂ hv ?_⟩,
    fun σ ↦ (hc σ).symm⟩
  simp only [hc, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [← hc τ, map_smul, ← hc σ, smul_smul, mul_comm]

/-- No exchange of particles changes the state of `v` exactly when `v` is bosonic or fermionic. -/
lemma isInvariant_vectorState_iff [DecidableEq ι] (hv : v ≠ 0) :
    (vectorState (mk ℂ v hv)).IsInvariant ((unitaryReversible _).comp (permutation ι H)) ↔
      v ∈ bosonicSubspace ι H ∨ v ∈ fermionicSubspace ι H := by
  simp only [State.IsInvariant, MonoidHom.comp_apply, unitaryReversible_smul_vectorState,
    vectorState_inj, mk_eq_mk_iff']
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := exists_character_of_forall_smul hv h
    refine (Perm.character_eq_one_or_eq_sign χ).imp ?_ ?_ <;> rintro rfl σ <;>
      simp [hχ σ, Units.smul_def, Int.cast_smul_eq_zsmul]
  · rintro (h | h) σ
    · exact ⟨1, by rw [h σ, one_smul]⟩
    · exact ⟨((Perm.sign σ : ℤ) : ℂ), by rw [h σ, Units.smul_def, Int.cast_smul_eq_zsmul]⟩

/-! ## C. Observables of identical particles -/

variable [CompleteSpace H]

/-- An exchange of particles exchanges the factors of a product observable. -/
lemma unitaryReversible_permutation_symm_productObservable (σ : Perm ι)
    (a : ι → (quantum H).Observables) :
    (unitaryReversible _ (permutation ι H σ)).symm (productObservable a) =
      productObservable (a ∘ σ) := by
  refine Subtype.ext (ext_product fun x ↦ ?_)
  rw [unitaryReversible_symm, coe_unitaryReversible_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.symm_apply_eq, permutation_product, coe_productObservable,
    coe_productObservable, productOperator_product, productOperator_product, permutation_product]
  exact congrArg product (funext fun i ↦ by simp)

/-- Bosons do not show which particle an observable belongs to. The products `a₁ ⊗ … ⊗ a_N` in all
orders are the same observable of the bosons. -/
lemma compress_bosonicSubspace_permute (σ : Perm ι) (a : ι → (quantum H).Observables) :
    compress (bosonicSubspace ι H) (productObservable (a ∘ σ)) =
      compress (bosonicSubspace ι H) (productObservable a) := by
  rw [← unitaryReversible_permutation_symm_productObservable]
  exact compress_unitaryReversible_symm norm_one (fun v hv ↦ by rw [hv σ, one_smul]) _

/-- Fermions do not show which particle an observable belongs to. The products `a₁ ⊗ … ⊗ a_N` in
all orders are the same observable of the fermions. -/
lemma compress_fermionicSubspace_permute [DecidableEq ι] (σ : Perm ι)
    (a : ι → (quantum H).Observables) :
    compress (fermionicSubspace ι H) (productObservable (a ∘ σ)) =
      compress (fermionicSubspace ι H) (productObservable a) := by
  rw [← unitaryReversible_permutation_symm_productObservable]
  refine compress_unitaryReversible_symm (c := ((Perm.sign σ : ℤ) : ℂ)) ?_ (fun v hv ↦ ?_) _
  · obtain h | h := Int.units_eq_one_or (Perm.sign σ) <;> simp [h]
  · rw [hv σ, Units.smul_def, Int.cast_smul_eq_zsmul]

end ManyParticleSpace
