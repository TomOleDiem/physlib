/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Data.Sym.Card
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.IdenticalParticles
public import Physlib.QuantumMechanics.HilbertSpaces.ManyParticle.ProductBasis

/-!
# Occupation number basis of bosons

The basis states of `N` bosons are the ways to distribute them over the one-particle states.

## i. Overview

A state of identical bosons is described by how many particles are in each one-particle state. Each
such occupation gives one basis vector, the normalized sum over all ways to distribute the
particles. For `N` bosons with `d` one-particle states this gives the dimension
`(d + N - 1).choose N`.

An occupation is an element of `Sym κ N`, a collection of `N` one-particle states in which a state
may appear several times.

## ii. Key results

- `ManyParticleSpace.bosonicBasis` : the occupation number basis of bosons.
- `ManyParticleSpace.finrank_bosonicSubspace` : the dimension of the bosonic subspace.

## iii. Table of contents

- A. Occupation numbers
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

/-! ## A. Occupation numbers -/

/-- The occupation of the one-particle states when particle `i` is in state `p i`. It counts how
many particles are in each state and not which ones. -/
def occupation (p : ι → κ) : Sym κ (Fintype.card ι) := ⟨Finset.univ.val.map p, by simp⟩

/-- Two assignments have the same occupation exactly when they differ by an exchange of
particles. -/
lemma occupation_eq_iff {p q : ι → κ} : occupation p = occupation q ↔ ∃ σ : Perm ι, p = q ∘ σ := by
  classical
  constructor
  · intro h
    have hc (k : κ) : Fintype.card {i // p i = k} = Fintype.card {i // q i = k} := by
      simpa [occupation, Multiset.count_map, Fintype.card_subtype, eq_comm, Finset.card_def] using
        congrArg (Multiset.count k ∘ Subtype.val) h
    exact ⟨.ofFiberEquiv fun k ↦ Fintype.equivOfCardEq (hc k),
      funext fun i ↦ (ofFiberEquiv_map _ i).symm⟩
  · rintro ⟨σ, rfl⟩
    exact Subtype.ext <| (Multiset.map_map _ _ _).symm.trans <|
      congrArg (Multiset.map q) (Multiset.map_univ_val_equiv σ)

/-- Every occupation with the right number of particles is the occupation of an assignment. -/
lemma occupation_surjective : Function.Surjective (occupation : (ι → κ) → _) := by
  rintro ⟨m, hm⟩
  induction m using Quotient.inductionOn with | h l => ?_
  have e : ι ≃ Fin l.length := Fintype.equivFinOfCardEq hm.symm
  refine ⟨l.get ∘ e, Subtype.ext <| (Multiset.map_map _ _ _).symm.trans ?_⟩
  rw [Multiset.map_univ_val_equiv]
  simp

/-! ## B. Occupation number states -/

open scoped Classical in
/-- All assignments of one-particle states with the occupation `m`. -/
noncomputable def arrangements (m : Sym κ (Fintype.card ι)) : Finset (ι → κ) :=
  Finset.univ.image fun σ : Perm ι ↦ (occupation_surjective m).choose ∘ σ

lemma mem_arrangements {m : Sym κ (Fintype.card ι)} {p : ι → κ} :
    p ∈ arrangements m ↔ occupation p = m := by
  conv_rhs => rw [← (occupation_surjective m).choose_spec, occupation_eq_iff]
  simp [arrangements, eq_comm]

lemma card_arrangements_pos (m : Sym κ (Fintype.card ι)) : 0 < (arrangements m).card :=
  Finset.card_pos.mpr ((occupation_surjective m).imp fun _ ↦ mem_arrangements.mpr)

variable (b : HilbertBasis κ ℂ H)

/-- The state of bosons with occupation `m`, the normalized sum over all ways to distribute the
particles over the occupied states. -/
noncomputable def bosonicState (m : Sym κ (Fintype.card ι)) : ⨂ₕ _ : ι, H :=
  ((√(arrangements m).card)⁻¹ : ℂ) • ∑ p ∈ arrangements m, product (b ∘ p)

lemma bosonicState_mem (m : Sym κ (Fintype.card ι)) : bosonicState b m ∈ bosonicSubspace ι H := by
  intro σ
  simp only [bosonicState, map_smul, map_sum, permutation_product]
  refine congrArg _ (Finset.sum_equiv (σ.arrowCongr (.refl κ)) (fun p ↦ ?_) fun p _ ↦ rfl)
  rw [mem_arrangements, mem_arrangements]
  exact Eq.congr_left (occupation_eq_iff.mpr ⟨σ, by ext; simp⟩)

/-- All arrangements of the same occupation have the same coefficient in a bosonic vector. -/
lemma inner_product_eq_of_occupation_eq {v : ⨂ₕ _ : ι, H} (hv : v ∈ bosonicSubspace ι H)
    {p q : ι → κ} (h : occupation q = occupation p) :
    ⟪product (b ∘ q), v⟫_ℂ = ⟪product (b ∘ p), v⟫_ℂ := by
  obtain ⟨σ, rfl⟩ := occupation_eq_iff.mp h
  rw [← Function.comp_assoc, inner_product_permutation, hv σ]

/-- The coefficient of a bosonic vector in an occupation number state is the coefficient of one
arrangement times the square root of the number of arrangements. -/
lemma inner_bosonicState {v : ⨂ₕ _ : ι, H} (hv : v ∈ bosonicSubspace ι H) (p : ι → κ) :
    ⟪bosonicState b (occupation p), v⟫_ℂ =
      (√(arrangements (occupation p)).card : ℂ) * ⟪product (b ∘ p), v⟫_ℂ := by
  rw [bosonicState, inner_smul_left, sum_inner, Finset.sum_congr rfl fun q hq ↦
    inner_product_eq_of_occupation_eq b hv (mem_arrangements.mp hq), Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, map_inv₀, Complex.conj_ofReal, inv_mul_eq_div]
  exact congrArg (· * _) (by exact_mod_cast Real.div_sqrt)

lemma inner_product_bosonicState (p : ι → κ) (m : Sym κ (Fintype.card ι))
    [Decidable (occupation p = m)] :
    ⟪product (b ∘ p), bosonicState b m⟫_ℂ =
      if occupation p = m then ((√(arrangements m).card)⁻¹ : ℂ) else 0 := by
  classical
  have h (q : ι → κ) : ⟪product (b ∘ p), product (b ∘ q)⟫_ℂ = if p = q then 1 else 0 :=
    orthonormal_iff_ite.mp (orthonormal_product fun _ : ι ↦ b.orthonormal) p q
  simp [bosonicState, inner_smul_right, inner_sum, h, mem_arrangements]

lemma sqrt_card_arrangements_ne_zero (m : Sym κ (Fintype.card ι)) :
    (√(arrangements m).card : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_arrangements_pos m))).ne'

lemma orthonormal_bosonicState :
    Orthonormal ℂ (bosonicState b : Sym κ (Fintype.card ι) → ⨂ₕ _ : ι, H) := by
  classical
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  obtain ⟨p, rfl⟩ := occupation_surjective m
  rw [inner_bosonicState b (bosonicState_mem b n), inner_product_bosonicState, mul_ite, mul_zero]
  split_ifs with h
  · rw [h, mul_inv_cancel₀ (sqrt_card_arrangements_ne_zero n)]
  · rfl

/-- A bosonic vector orthogonal to all occupation number states is zero. -/
lemma eq_zero_of_inner_bosonicState {v : ⨂ₕ _ : ι, H} (hv : v ∈ bosonicSubspace ι H)
    (h : ∀ m, ⟪bosonicState b m, v⟫_ℂ = 0) : v = 0 := by
  refine eq_zero_of_inner_product_basis (fun _ ↦ b) fun p ↦ inner_eq_zero_symm.mp ?_
  have hp := h (occupation p)
  rw [inner_bosonicState b hv, mul_eq_zero] at hp
  exact hp.resolve_left (sqrt_card_arrangements_ne_zero _)

/-- The occupation number basis of bosons. A basis of one-particle states gives one state for every
way to distribute the particles over the one-particle states. -/
noncomputable def bosonicBasis :
    HilbertBasis (Sym κ (Fintype.card ι)) ℂ (bosonicSubspace ι H) :=
  .mkOfOrthogonalEqBot (v := fun m ↦ ⟨bosonicState b m, bosonicState_mem b m⟩)
    ((orthonormal_bosonicState b).codRestrict _ (bosonicState_mem b)) <|
      (Submodule.eq_bot_iff _).mpr fun v hv ↦ Subtype.ext <|
        eq_zero_of_inner_bosonicState b v.2 fun m ↦
          (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨m, rfl⟩)

@[simp]
lemma coe_bosonicBasis (m : Sym κ (Fintype.card ι)) :
    (bosonicBasis b m : ⨂ₕ _ : ι, H) = bosonicState b m :=
  congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m)

/-! ## C. Dimension -/

/-- The state space of `N` bosons with `d` one-particle states has dimension `(d + N - 1).choose N`,
the number of ways to choose `N` of `d` states with repetition. -/
lemma finrank_bosonicSubspace [FiniteDimensional ℂ H] :
    Module.finrank ℂ (bosonicSubspace ι H) =
      (Module.finrank ℂ H).multichoose (Fintype.card ι) := by
  classical
  have := FiniteDimensional.completeSpace ℂ H
  rw [Module.finrank_eq_card_basis
    (bosonicBasis (ι := ι) (stdOrthonormalBasis ℂ H).toHilbertBasis).toOrthonormalBasis.toBasis,
    Sym.card_sym_eq_multichoose, Fintype.card_fin]

end ManyParticleSpace
