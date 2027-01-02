/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Physlib.Mathematics.ForMathlib.HilbertSpace.PiTensorProduct

/-!
# The Hilbert space of many particles

## i. Overview

The state vectors of several particles are superpositions of product vectors `x₁ ⊗ … ⊗ x_N`, in
which every particle has its own state vector. The overlap of two product vectors is the product of
the overlaps of the particles. The Hilbert space `⨂ₕ i, E i` also contains the limits of these
superpositions. The particles can be told apart and may be of different kinds.

The finite superpositions are a type of their own because Mathlib gives `⨂[ℂ] i, E i` a different
norm.

## ii. Key results

- `ManyParticleSpace` : the Hilbert space of several particles.
- `ManyParticleSpace.product` : the product vector of state vectors of the particles.
- `ManyParticleSpace.inner_product` : the overlap of two product vectors.

## iii. Table of contents

- A. Superpositions of product vectors
- B. The Hilbert space
- C. Product vectors
- D. Product vectors determine operators

## iv. References

* None.
-/

@[expose] public section

noncomputable section

open UniformSpace
open scoped InnerProductSpace TensorProduct

variable {ι : Type*} [Fintype ι]

/-! ## A. Superpositions of product vectors -/

/-- The finite superpositions of product vectors of several particles. -/
def AlgebraicManyParticleSpace (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] : Type _ := ⨂[ℂ] i, E i

variable (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

instance : NormedAddCommGroup (AlgebraicManyParticleSpace E) :=
  (PiTensorProduct.innerCore E).toNormedAddCommGroup

instance : InnerProductSpace ℂ (AlgebraicManyParticleSpace E) :=
  .ofCore (PiTensorProduct.innerCore E).toCore

/-! ## B. The Hilbert space -/

/-- The Hilbert space of several particles that can be told apart. The state vectors of particle
`i` are the vectors of `E i`. -/
def ManyParticleSpace : Type _ := Completion (AlgebraicManyParticleSpace E)
deriving NormedAddCommGroup, InnerProductSpace ℂ, CompleteSpace

@[inherit_doc ManyParticleSpace]
scoped[ManyParticleSpace] notation3:100 "⨂ₕ "(...)", "r:(scoped f => ManyParticleSpace f) => r

namespace ManyParticleSpace

/-- The inclusion of the finite superpositions of product vectors into the Hilbert space. -/
def ofAlgebraic : AlgebraicManyParticleSpace E →ₗᵢ[ℂ] ⨂ₕ i, E i := Completion.toComplₗᵢ

lemma denseRange_ofAlgebraic : DenseRange (ofAlgebraic E) := Completion.denseRange_coe

/-! ## C. Product vectors -/

variable {E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The product vector `x₁ ⊗ … ⊗ x_N`, in which particle `i` has the state vector `x i`. -/
def product : (Π i, E i) →ₘₗ[ℂ] ⨂ₕ i, E i :=
  (ofAlgebraic E).toLinearMap.compMultilinearMap (PiTensorProduct.tprod ℂ)

lemma ofAlgebraic_tprod (x : Π i, E i) :
    ofAlgebraic E (PiTensorProduct.tprod ℂ x) = product x := rfl

/-- The overlap of two product vectors is the product of the overlaps of the particles. -/
@[simp]
lemma inner_product (x y : Π i, E i) : ⟪product x, product y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ :=
  ((ofAlgebraic E).inner_map_map _ _).trans (PiTensorProduct.innerForm_tprod x y)

/-- The norm of a product vector is the product of the norms of the particles. -/
@[simp]
lemma norm_product (x : Π i, E i) : ‖product x‖ = ∏ i, ‖x i‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← Finset.prod_pow, ← Complex.ofReal_inj]
  simpa [inner_self_eq_norm_sq_to_K] using inner_product x x

lemma product_ne_zero {x : Π i, E i} (hx : ∀ i, x i ≠ 0) : product x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_product]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ norm_ne_zero_iff.mpr (hx i)

/-- A linear map that preserves the overlaps of product vectors preserves the norm. -/
lemma norm_apply_of_innerForm_tprod {κ : Type*} [Fintype κ] {G : κ → Type*}
    [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]
    (f : (⨂[ℂ] i, E i) →ₗ[ℂ] ⨂[ℂ] k, G k)
    (hf : ∀ x y, PiTensorProduct.innerForm G (f (PiTensorProduct.tprod ℂ x))
      (f (PiTensorProduct.tprod ℂ y)) = ∏ i, ⟪x i, y i⟫_ℂ) (v : AlgebraicManyParticleSpace E) :
    norm (E := AlgebraicManyParticleSpace G) (f v) = ‖v‖ := by
  have h : ((PiTensorProduct.innerForm G).comp f).compl₂ f = PiTensorProduct.innerForm E := by
    ext x y
    simpa using hf x y
  exact (LinearMap.isometryOfInner (E := AlgebraicManyParticleSpace E)
    (E' := AlgebraicManyParticleSpace G) f fun v w ↦ congr($h v w)).norm_map v

/-! ## D. Product vectors determine operators -/

/-- Operators that agree on all product vectors are equal. -/
@[ext high]
lemma ext_product {A B : (⨂ₕ i, E i) →L[ℂ] F}
    (h : ∀ x : Π i, E i, A (product x) = B (product x)) : A = B := by
  have hAB : A.toLinearMap ∘ₗ (ofAlgebraic E).toLinearMap =
      B.toLinearMap ∘ₗ (ofAlgebraic E).toLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext h)
  exact ContinuousLinearMap.ext <| congrFun <|
    (denseRange_ofAlgebraic E).equalizer A.continuous B.continuous congr(⇑$hAB)

end ManyParticleSpace

end
