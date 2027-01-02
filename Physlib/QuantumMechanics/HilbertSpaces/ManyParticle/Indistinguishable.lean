/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Compression
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.IdenticalParticles
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.Observables

/-!
# Identical particles cannot be told apart

## i. Overview

If no exchange of particles changes the state of a vector then the vector is bosonic or fermionic.
This is the reason for the two kinds of particles. It holds for vector states only, because a
mixture of a bosonic and a fermionic state is also unchanged by every exchange.

Bosons and fermions do not show which particle an observable belongs to. The products
`a₁ ⊗ … ⊗ a_N` in different orders have the same restriction to the bosonic and to the fermionic
subspace.

## ii. Key results

- `ManyParticleSpace.isInvariant_vectorState_iff` : a vector state unchanged by every exchange is
  bosonic or fermionic.
- `ManyParticleSpace.compress_bosonicSubspace_permute` : the order of the factors does not
  matter for bosons.
- `ManyParticleSpace.compress_fermionicSubspace_permute` : the order of the factors does
  not matter for fermions.

## iii. Table of contents

- A. States that no exchange changes
- B. Observables of identical particles

## iv. References

* None.
-/

@[expose] public section

open ProbabilisticTheory QuantumMechanics Equiv Projectivization
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace ManyParticleSpace

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. States that no exchange changes -/

/-- A vector that every permutation multiplies by a number is bosonic or fermionic. -/
lemma mem_bosonicSubspace_or_mem_fermionicSubspace [DecidableEq ι] {v : ⨂ₕ _ : ι, H} (hv : v ≠ 0)
    (h : ∀ σ, ∃ c : ℂ, c • v = permutation ι H σ v) :
    v ∈ bosonicSubspace ι H ∨ v ∈ fermionicSubspace ι H := by
  choose c hc using h
  have hmul (σ τ) : c (σ * τ) = c σ * c τ := smul_left_injective ℂ hv <| by
    simp only [hc, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [← hc τ, map_smul, ← hc σ, smul_smul, mul_comm]
  have hone : c 1 = 1 := smul_left_injective ℂ hv (by simp [hc])
  let χ : Perm ι →* ℂ := ⟨⟨c, hone⟩, hmul⟩
  by_cases hs : ∀ x y : ι, x ≠ y → c (swap x y) = 1
  · refine .inl fun σ ↦ ?_
    induction σ using Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy hf => rw [← hc, hmul, hs x y hxy, one_mul, hc, hf]
  · push Not at hs
    obtain ⟨a, b, hab, hne⟩ := hs
    have hsq : c (swap a b) * c (swap a b) = 1 := by rw [← hmul, swap_mul_self, hone]
    have hm : c (swap a b) = -1 := (mul_self_eq_one_iff.mp hsq).resolve_left hne
    refine .inr fun σ ↦ ?_
    induction σ using Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy hf =>
      have hxy' : c (swap x y) = -1 :=
        (isConj_iff_eq.mp (χ.map_isConj (Perm.isConj_swap hxy hab))).trans hm
      simp [hf, Perm.sign_swap hxy, Units.smul_def, ← hc (swap x y), hxy']

/-- No exchange of particles changes the state of `v` exactly when `v` is bosonic or fermionic. -/
theorem isInvariant_vectorState_iff [DecidableEq ι] {v : ⨂ₕ _ : ι, H} (hv : v ≠ 0) :
    (vectorState (mk ℂ v hv)).IsInvariant ((unitaryReversible _).comp (permutation ι H)) ↔
      v ∈ bosonicSubspace ι H ∨ v ∈ fermionicSubspace ι H := by
  simp only [State.IsInvariant, MonoidHom.comp_apply, unitaryReversible_smul_vectorState,
    vectorState_inj, mk_eq_mk_iff']
  refine ⟨mem_bosonicSubspace_or_mem_fermionicSubspace hv, ?_⟩
  rintro (h | h) σ
  · exact ⟨1, by rw [h σ, one_smul]⟩
  · exact ⟨((Perm.sign σ : ℤ) : ℂ), by rw [h σ, Units.smul_def, Int.cast_smul_eq_zsmul]⟩

/-! ## B. Observables of identical particles -/

variable [CompleteSpace H]

/-- The exchange of particles permutes the factors of a product observable. -/
lemma unitaryReversible_permutation_productObservable (σ : Perm ι)
    (a : ι → (quantum H).Observables) :
    unitaryReversible _ (permutation ι H σ) (productObservable a) =
      productObservable (a ∘ σ.symm) := by
  refine Subtype.ext (ext_product fun x ↦ ?_)
  have h : (permutation ι H σ).symm (product x) = product (x ∘ σ) := by
    rw [LinearIsometryEquiv.symm_apply_eq, permutation_product]
    exact congrArg product (funext fun i ↦ by simp)
  rw [coe_unitaryReversible_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h,
    coe_productObservable, coe_productObservable, productOperator_product, permutation_product,
    productOperator_product]
  exact congrArg product (funext fun i ↦ by simp)

/-- Bosons do not show which particle an observable belongs to. -/
lemma compress_bosonicSubspace_permute (σ : Perm ι) (a : ι → (quantum H).Observables) :
    compress (bosonicSubspace ι H) (productObservable (a ∘ σ)) =
      compress (bosonicSubspace ι H) (productObservable a) := by
  rw [← compress_unitaryReversible (U := permutation ι H σ.symm) (c := 1) (by simp)
      (fun v hv ↦ by rw [hv, one_smul]) (productObservable a),
    unitaryReversible_permutation_productObservable, symm_symm]

/-- Fermions do not show which particle an observable belongs to. -/
lemma compress_fermionicSubspace_permute [DecidableEq ι] (σ : Perm ι)
    (a : ι → (quantum H).Observables) :
    compress (fermionicSubspace ι H) (productObservable (a ∘ σ)) =
      compress (fermionicSubspace ι H) (productObservable a) := by
  rw [← compress_unitaryReversible (U := permutation ι H σ.symm)
      (c := ((Perm.sign σ.symm : ℤ) : ℂ))
      (by obtain h | h := Int.units_eq_one_or (Perm.sign σ.symm) <;> simp [h])
      (fun v hv ↦ by rw [hv, Units.smul_def, Int.cast_smul_eq_zsmul]) (productObservable a),
    unitaryReversible_permutation_productObservable, symm_symm]

end ManyParticleSpace
