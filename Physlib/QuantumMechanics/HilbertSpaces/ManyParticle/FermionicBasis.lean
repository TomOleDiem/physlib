/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.IdenticalParticles
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.ProductBasis

/-!
# Occupation number basis of fermions

## i. Overview

No two identical fermions are in the same one-particle state. A basis state of `N` fermions is
therefore given by the set of `N` occupied one-particle states. For `d` one-particle states this
gives the dimension `d.choose N`.

## ii. Key results

- `ManyParticleSpace.fermionicBasis` : the occupation number basis of fermions.
- `ManyParticleSpace.inner_product_eq_zero_of_not_injective` : the Pauli principle.
- `ManyParticleSpace.finrank_fermionicSubspace` : the dimension of the fermionic subspace.

## iii. Table of contents

- A. Occupied states
- B. Occupation number states
- C. Dimension

## iv. References

* None.
-/

@[expose] public section

open scoped InnerProductSpace
open Equiv

namespace ManyParticleSpace

variable {ι : Type*} [Fintype ι] {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Occupied states -/

/-- A numbering of `card ι` occupied states by the particles. -/
noncomputable def numbering (s : {s : Finset κ // s.card = Fintype.card ι}) : ι → κ :=
  Subtype.val ∘ (Fintype.equivOfCardEq (by simp [s.2]) : ι ≃ s.1)

lemma numbering_injective (s : {s : Finset κ // s.card = Fintype.card ι}) :
    Function.Injective (numbering s) := Subtype.val_injective.comp (Equiv.injective _)

lemma range_numbering (s : {s : Finset κ // s.card = Fintype.card ι}) :
    Set.range (numbering s) = s.1 := by
  simp [numbering, Set.range_comp]

/-- Every assignment of different states to the particles is a rearrangement of a numbering. -/
lemma exists_eq_numbering_comp {p : ι → κ} (hp : Function.Injective p) :
    ∃ s, ∃ σ : Perm ι, p = numbering s ∘ σ := by
  classical
  let s : {s : Finset κ // s.card = Fintype.card ι} :=
    ⟨Finset.univ.image p, Finset.card_image_of_injective _ hp⟩
  have h (i : ι) : ∃ j, numbering s j = p i := by
    rw [← Set.mem_range, range_numbering]
    simp [s]
  choose σ hσ using h
  have hinj : Function.Injective σ := fun i j hij ↦ hp (by rw [← hσ, ← hσ, hij])
  exact ⟨s, .ofBijective σ (Finite.injective_iff_bijective.mp hinj), funext fun i ↦ (hσ i).symm⟩

/-! ## B. Occupation number states -/

variable [DecidableEq ι] (b : HilbertBasis κ ℂ H)

/-- The state of fermions that occupy the one-particle states in `s`, a normalized determinant. -/
noncomputable def fermionicState (s : {s : Finset κ // s.card = Fintype.card ι}) : ⨂ₕ _ : ι, H :=
  ((√(Fintype.card (Perm ι)))⁻¹ : ℂ) •
    ∑ σ : Perm ι, Perm.sign σ • product (b ∘ numbering s ∘ σ)

lemma fermionicState_mem (s : {s : Finset κ // s.card = Fintype.card ι}) :
    fermionicState b s ∈ fermionicSubspace ι H := by
  intro τ
  simp only [fermionicState, map_smul, map_sum, Units.smul_def, map_zsmul, permutation_product]
  rw [smul_comm]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ ?_
  simp only [coe_mulRight, Perm.sign_mul, Perm.sign_inv, smul_smul]
  refine congrArg₂ _ ?_ rfl
  obtain h | h := Int.units_eq_one_or (Perm.sign τ) <;> simp [h]

/-- The coefficients of a fermionic vector change by the sign of a rearrangement. -/
lemma inner_product_comp_of_mem_fermionicSubspace {v : ⨂ₕ _ : ι, H}
    (hv : v ∈ fermionicSubspace ι H) (σ : Perm ι) (p : ι → κ) :
    ⟪product (b ∘ p ∘ σ), v⟫_ℂ = ((Perm.sign σ : ℤ) : ℂ) * ⟪product (b ∘ p), v⟫_ℂ := by
  rw [← Function.comp_assoc, inner_product_permutation, hv σ, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℂ, inner_smul_right]

lemma inner_fermionicState {v : ⨂ₕ _ : ι, H} (hv : v ∈ fermionicSubspace ι H)
    (s : {s : Finset κ // s.card = Fintype.card ι}) :
    ⟪fermionicState b s, v⟫_ℂ =
      (√(Fintype.card (Perm ι)) : ℂ) * ⟪product (b ∘ numbering s), v⟫_ℂ := by
  have h (σ : Perm ι) : ⟪Perm.sign σ • product (b ∘ numbering s ∘ σ), v⟫_ℂ =
      ⟪product (b ∘ numbering s), v⟫_ℂ := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_left,
      inner_product_comp_of_mem_fermionicSubspace b hv]
    obtain h | h := Int.units_eq_one_or (Perm.sign σ) <;> simp [h]
  have h0 : (√(Fintype.card (Perm ι)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have h1 : (√(Fintype.card (Perm ι)) : ℂ) * √(Fintype.card (Perm ι)) = Fintype.card (Perm ι) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [fermionicState, inner_smul_left, sum_inner, Finset.sum_congr rfl fun σ _ ↦ h σ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h1, map_inv₀, Complex.conj_ofReal,
    mul_assoc, inv_mul_cancel_left₀ h0]

lemma orthonormal_fermionicState :
    Orthonormal ℂ (fermionicState b : {s : Finset κ // s.card = Fintype.card ι} → ⨂ₕ _ : ι, H) := by
  classical
  refine orthonormal_iff_ite.mpr fun s t ↦ ?_
  have h (p q : ι → κ) : ⟪product (b ∘ p), product (b ∘ q)⟫_ℂ = if p = q then 1 else 0 :=
    orthonormal_iff_ite.mp (orthonormal_product fun _ : ι ↦ b.orthonormal) p q
  rw [inner_fermionicState b (fermionicState_mem b t), fermionicState, inner_smul_right, inner_sum]
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_right, h]
  split_ifs with hst
  · subst hst
    have h1 (σ : Perm ι) : numbering s = numbering s ∘ σ ↔ σ = 1 := by
      refine ⟨fun h ↦ Equiv.ext fun i ↦ (numbering_injective s (congrFun h i)).symm, ?_⟩
      rintro rfl
      rfl
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Perm.sign_one, Units.val_one, Int.cast_one]
    rw [mul_inv_cancel₀]
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  · have h1 (σ : Perm ι) : numbering s ≠ numbering t ∘ σ := by
      intro h
      refine hst (Subtype.ext (Finset.coe_injective ?_))
      rw [← range_numbering, ← range_numbering, h, σ.surjective.range_comp]
    simp [h1]

/-- No two fermions are in the same state. The coefficient of such a product vanishes. -/
lemma inner_product_eq_zero_of_not_injective {v : ⨂ₕ _ : ι, H} (hv : v ∈ fermionicSubspace ι H)
    {p : ι → κ} (hp : ¬ Function.Injective p) : ⟪product (b ∘ p), v⟫_ℂ = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hp
  have h := inner_product_comp_of_mem_fermionicSubspace b hv (swap i j) p
  have hs : p ∘ swap i j = p := by
    ext k
    rw [Function.comp_apply, swap_apply_def]
    split_ifs <;> simp_all
  rw [hs, Perm.sign_swap hne] at h
  simpa [self_eq_neg] using h

/-- The occupation number basis of fermions. A basis of one-particle states gives one state for
every choice of occupied one-particle states, each of them occupied once. -/
noncomputable def fermionicBasis :
    HilbertBasis {s : Finset κ // s.card = Fintype.card ι} ℂ (fermionicSubspace ι H) :=
  .mkOfOrthogonalEqBot (v := fun s ↦ ⟨fermionicState b s, fermionicState_mem b s⟩)
    ((orthonormal_fermionicState b).codRestrict _ (fermionicState_mem b)) <|
      (Submodule.eq_bot_iff _).mpr fun v hv ↦ Subtype.ext <|
        eq_zero_of_inner_product_basis (fun _ ↦ b) fun p ↦ by
          refine inner_eq_zero_symm.mp ?_
          by_cases hp : Function.Injective p
          · obtain ⟨s, σ, rfl⟩ := exists_eq_numbering_comp hp
            have h : ⟪fermionicState b s, (v : ⨂ₕ _ : ι, H)⟫_ℂ = 0 :=
              (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨s, rfl⟩)
            rw [inner_fermionicState b v.2, mul_eq_zero] at h
            refine (inner_product_comp_of_mem_fermionicSubspace b v.2 σ _).trans ?_
            rw [h.resolve_left, mul_zero]
            exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
          · exact inner_product_eq_zero_of_not_injective b v.2 hp

@[simp]
lemma coe_fermionicBasis (s : {s : Finset κ // s.card = Fintype.card ι}) :
    (fermionicBasis b s : ⨂ₕ _ : ι, H) = fermionicState b s :=
  congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) s)

/-! ## C. Dimension -/

/-- The state space of `N` fermions with `d` one-particle states has dimension `d.choose N`, the
number of ways to choose `N` different states. -/
theorem finrank_fermionicSubspace [FiniteDimensional ℂ H] :
    Module.finrank ℂ (fermionicSubspace ι H) =
      (Module.finrank ℂ H).choose (Fintype.card ι) := by
  have := FiniteDimensional.completeSpace ℂ H
  rw [Module.finrank_eq_card_basis
    (fermionicBasis (ι := ι) (stdOrthonormalBasis ℂ H).toHilbertBasis).toOrthonormalBasis.toBasis,
    Fintype.card_finset_len, Fintype.card_fin]

end ManyParticleSpace
