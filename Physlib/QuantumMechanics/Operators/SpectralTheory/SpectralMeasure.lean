/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Physlib.Mathematics.ForMathlib.HilbertSpace.Parseval
/-!

# Spectral measures

## i. Overview

A spectral measure `μS` on a measurable space `α` assigns an orthogonal projection on a Hilbert
space `H` to every set. The whole space is sent to the identity, and the projections of countably
many disjoint measurable sets add up to the projection of their union. The sum converges at every
vector and not in the operator norm, since nonzero projections have norm one. A spectral measure
is also called a resolution of the identity. The spectral theorem writes a self-adjoint operator as
the integral of the identity against a spectral measure on `ℝ`.

For each `x : H` there is an associated measure `μₓ` given by `μₓ A = ‖μS A x‖² = ⟪x, μS A x⟫` of
total mass `‖x‖²`. For a unit vector it is the probability distribution of the Born rule.

A Hilbert basis `bᵢ` gives a spectral measure on its index set, which projects onto the closed
span of the basis vectors with index in a set. For the number states of the harmonic oscillator
this is the spectral measure of the number operator.

## ii. Key results

- `SpectralMeasure` : A star projection-valued measure.
- `comp_eq_of_inter` : For a spectral measure `μS` and measurable sets `A` and `B`,
    the composition `μS A ∘ μS B = μS (A ∩ B)`.
- `distribution` : The measure `μₓ` of a vector `x`.
- `ofHilbertBasis` : The spectral measure of a Hilbert basis.

## iii. Table of contents

- A. Definition
- B. Composition
- C. The measure of a vector
- D. The spectral measure of a Hilbert basis

## iv. References

* None.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open Function
open MeasureTheory
open Set
open scoped InnerProductSpace

instance (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] :
    HasUniqueDiv (H →L[ℂ] H) where
  nsmul_right_injective n hn := by
    refine Function.HasLeftInverse.injective ⟨fun f ↦ (n : ℂ)⁻¹ • f, fun x ↦ ?_⟩
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_ne_zero (R := ℂ), hn]

/-!
## A. Definition
-/

/-- A _spectral measure_ on a measurable space `α` is a function `Set α → H →L[ℂ] H` which is
  σ-additive in the strong operator topology, such that each set is mapped to a star projection on
  `H`, the empty set and non-measurable sets are mapped to zero, and `univ` is mapped to the
  identity. -/
structure SpectralMeasure
    (α : Type*) [MeasurableSpace α]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    extends VectorMeasure α (H →Lₚₜ[ℂ] H) where
  isStarProjection' : ∀ A, IsStarProjection ((toUniformConvergenceCLM _ _ _).symm (measureOf' A))
  univ' : (toUniformConvergenceCLM _ _ _).symm (measureOf' univ) = 1

namespace SpectralMeasure

variable {α : Type*} [MeasurableSpace α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (μS : SpectralMeasure α H)

attribute [coe] toVectorMeasure

instance instCoeVectorMeasure : Coe (SpectralMeasure α H) (VectorMeasure α (H →Lₚₜ[ℂ] H)) :=
  ⟨toVectorMeasure⟩

/-- The projection of a set. -/
def toFun (A : Set α) : H →L[ℂ] H := (toUniformConvergenceCLM _ _ _).symm (μS.toVectorMeasure A)

instance instCoeFun : CoeFun (SpectralMeasure α H) fun _ ↦ Set α → H →L[ℂ] H := ⟨toFun⟩

lemma isStarProjection (A : Set α) : IsStarProjection (μS A) := μS.isStarProjection' A

@[simp]
lemma univ : μS univ = 1 := μS.univ'

@[simp]
lemma empty : μS ∅ = 0 := by simp [toFun]

lemma not_measurable {A : Set α} (hA : ¬MeasurableSet A) : μS A = 0 := by
  simp [toFun, VectorMeasure.not_measurable _ hA]

lemma of_union {A B : Set α} (h : Disjoint A B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μS (A ∪ B) = μS A + μS B := by
  simp [toFun, VectorMeasure.of_union h hA hB]

/-- The projections of countably many disjoint measurable sets add up to the projection of their
  union at every vector. -/
lemma hasSum_apply {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n)) (h : Pairwise (Disjoint on A))
    (x : H) : HasSum (fun n ↦ μS (A n) x) (μS (⋃ n, A n) x) := by
  have hx := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp (μS.m_iUnion hA h) x
  simp only [sum_apply] at hx
  exact hx

/-!
## B. Composition
-/

@[simp]
lemma comp_self (A : Set α) : μS A ∘L μS A = μS A := (μS.isStarProjection A).isIdempotentElem

lemma comp_of_disjoint
    {A B : Set α} (h : Disjoint A B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μS A ∘L μS B = 0 := by
  suffices μS A ∘L μS (A ∪ B) = μS A by simp_all [μS.of_union]
  refine (IsStarProjection.sub_iff_mul_eq_left (μS.isStarProjection A)
    (μS.isStarProjection (A ∪ B))).mp ?_
  simpa [μS.of_union h hA hB] using μS.isStarProjection B

lemma comp_eq_of_inter {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μS A ∘L μS B = μS (A ∩ B) := by
  nth_rw 1 [← inter_union_sdiff B A, ← inter_union_sdiff A B]
  simp only [μS.of_union, hA.inter hB, hB.inter hA, hA.diff hB, hB.diff hA,
    disjoint_sdiff_inter.symm, add_comp, comp_add]
  rw [inter_comm B A, μS.comp_of_disjoint disjoint_sdiff_inter (hA.diff hB) (hA.inter hB),
    inter_comm A B, μS.comp_of_disjoint disjoint_sdiff_inter.symm (hB.inter hA) (hB.diff hA)]
  simp [μS.comp_of_disjoint disjoint_sdiff_sdiff (hA.diff hB) (hB.diff hA)]

lemma commute (A B : Set α) : Commute (μS A) (μS B) := by
  by_cases hAB : MeasurableSet A ∧ MeasurableSet B
  · simp [commute_iff_eq, mul_def, comp_eq_of_inter, hAB, inter_comm]
  · rcases not_and_or.mp hAB with hA | hB <;> simp [μS.not_measurable, *]

/-!
## C. The measure of a vector
-/

/-- `⟪x, μS A x⟫ = ‖μS A x‖²`. -/
lemma re_inner_apply (A : Set α) (x : H) : RCLike.re ⟪x, μS A x⟫_ℂ = ‖μS A x‖ ^ 2 := by
  rw [apply_norm_sq_eq_inner_adjoint_right, ← star_eq_adjoint,
    (μS.isStarProjection A).isSelfAdjoint.star_eq, ← mul_def,
    (μS.isStarProjection A).isIdempotentElem.eq]

/-- The values `⟪x, μS A x⟫` form a signed measure. -/
def toSignedMeasure (x : H) : SignedMeasure α :=
  ComplexMeasure.re (μS.toVectorMeasure.mapRange
    ((innerSL ℂ x).comp (PointwiseConvergenceCLM.evalCLM _ H x)).toAddMonoidHom
    ((innerSL ℂ x).comp (PointwiseConvergenceCLM.evalCLM _ H x)).continuous)

lemma toSignedMeasure_apply (x : H) (A : Set α) : μS.toSignedMeasure x A = ‖μS A x‖ ^ 2 := by
  rw [← re_inner_apply]
  rfl

/-- The measure `A ↦ ‖μS A x‖²` of a vector `x`. -/
def distribution (x : H) : Measure α :=
  (μS.toSignedMeasure x).toMeasureOfZeroLE Set.univ MeasurableSet.univ
    ((VectorMeasure.le_restrict_univ_iff_le _ _).mpr fun A _ ↦ by simp [toSignedMeasure_apply])

instance (x : H) : IsFiniteMeasure (μS.distribution x) := by
  unfold distribution
  infer_instance

lemma distribution_real_apply (x : H) {A : Set α} (hA : MeasurableSet A) :
    (μS.distribution x).real A = ‖μS A x‖ ^ 2 := by
  rw [distribution, SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hA, univ_inter,
    toSignedMeasure_apply]

/-- The measure of a vector `x` has total mass `‖x‖²`. -/
lemma distribution_real_univ (x : H) : (μS.distribution x).real Set.univ = ‖x‖ ^ 2 := by
  simp [distribution_real_apply]

/-- The measure of a unit vector is a probability measure. -/
lemma isProbabilityMeasure_distribution {x : H} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (μS.distribution x) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, distribution_real_univ, hx]
  simp

/-!
## D. The spectral measure of a Hilbert basis
-/

variable {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- The spectral measure of a Hilbert basis `bᵢ` sends a set `A` to the orthogonal projection onto
  the closed span of the basis vectors `bᵢ` with `i ∈ A`. -/
def ofHilbertBasis (b : HilbertBasis ι ℂ H) : SpectralMeasure ι H where
  measureOf' A := toUniformConvergenceCLM _ _ _
    (Submodule.span ℂ (b '' A)).topologicalClosure.starProjection
  empty' := by simp
  not_measurable' A hA := (hA (.of_discrete)).elim
  m_iUnion' A _ h := by
    refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun x ↦ ?_
    simp only [sum_apply]
    exact ((Set.unionEqSigmaOfDisjoint h).symm.hasSum_iff.mpr
      (b.hasSum_starProjection (⋃ n, A n) x)).sigma fun n ↦ b.hasSum_starProjection (A n) x
  isStarProjection' A := by simp
  univ' := by simp [b.dense_span, Submodule.starProjection_top']

lemma ofHilbertBasis_apply (b : HilbertBasis ι ℂ H) (A : Set ι) :
    ofHilbertBasis b A = (Submodule.span ℂ (b '' A)).topologicalClosure.starProjection := rfl

/-- The spectral measure of a Hilbert basis projects a vector onto its component along `bᵢ`. -/
lemma ofHilbertBasis_singleton (b : HilbertBasis ι ℂ H) (i : ι) (x : H) :
    ofHilbertBasis b {i} x = ⟪b i, x⟫_ℂ • b i :=
  ((b.hasSum_starProjection {i} x).unique (hasSum_fintype _)).trans (by simp)

/-- The measure of `x` gives each index `i` the weight `|⟪bᵢ, x⟫|²`. -/
lemma distribution_ofHilbertBasis_singleton (b : HilbertBasis ι ℂ H) (i : ι) (x : H) :
    ((ofHilbertBasis b).distribution x).real {i} = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  simp [distribution_real_apply _ _ (.of_discrete), ofHilbertBasis_singleton, norm_smul,
    b.orthonormal.1 i]

end SpectralMeasure

end
