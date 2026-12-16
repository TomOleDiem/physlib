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
public import Physlib.Mathematics.ForMathlib.HilbertSpace.HilbertBasis
/-!

# Spectral measures

## i. Overview

A spectral measure `μS` on a measurable space `α` is a strongly σ-additive function
`Set α → H →L[ℂ] H` such that each set is mapped to a star projection on `H`, the empty set and
non-measurable sets are mapped to zero, and `univ` is mapped to the identity.
This is implemented as a structure extending `VectorMeasure α (H →Lₚₜ[ℂ] H)` with additional
fields constraining `μS A` to be a star projection for each set `A` and `μS univ = 1`.

For each `x : H` there is an associated measure `μₓ` given by `μₓ A = ‖μS A x‖² = ⟪x, μS A x⟫ ≤ 1`.

Every Hilbert basis gives a spectral measure on its index set, for example the number states of
the harmonic oscillator.

## ii. Key results

- `SpectralMeasure` : A star projection-valued measure.
- `comp_eq_of_inter` : For a spectral measure `μS` and measurable sets `A` and `B`,
    the composition `μS A ∘ μS B = μS (A ∩ B)`.
- `measure` : The measure `μₓ` of a vector `x`.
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

/-- A _spectral measure_ on a measurable space `α` is a strongly σ-additive function
  `Set α → H →L[ℂ] H` such that each set is mapped to a star projection on `H`, the empty set and
  non-measurable sets are mapped to zero, and `univ` is mapped to the identity. -/
structure SpectralMeasure
    (α : Type*) [MeasurableSpace α]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    extends VectorMeasure α (H →Lₚₜ[ℂ] H) where
  isStarProjection' : ∀ A, IsStarProjection ((toUniformConvergenceCLM _ _ _).symm (measureOf' A))
  univ' : (toUniformConvergenceCLM _ _ _).symm (measureOf' univ) = 1

namespace SpectralMeasure

variable {α : Type*} [MeasurableSpace α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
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

/-- The projections of disjoint sets add up at every vector. -/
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

lemma inner_apply_self (A : Set α) (x : H) : ⟪x, μS A x⟫_ℂ = ‖μS A x‖ ^ 2 := calc
  ⟪x, μS A x⟫_ℂ = ⟪x, μS A (μS A x)⟫_ℂ := by
    rw [← mul_apply_eq_comp, (μS.isStarProjection A).isIdempotentElem.eq]
  _ = ⟪μS A x, μS A x⟫_ℂ := ((μS.isStarProjection A).isSelfAdjoint.isSymmetric _ _).symm
  _ = ‖μS A x‖ ^ 2 := inner_self_eq_norm_sq_to_K _

/-- The signed measure `A ↦ ⟪x, μS A x⟫`. -/
def toSignedMeasure (x : H) : SignedMeasure α :=
  ComplexMeasure.re (μS.toVectorMeasure.mapRange
    ((innerSL ℂ x).comp (PointwiseConvergenceCLM.evalCLM _ H x)).toAddMonoidHom
    ((innerSL ℂ x).comp (PointwiseConvergenceCLM.evalCLM _ H x)).continuous)

lemma toSignedMeasure_apply (x : H) (A : Set α) : μS.toSignedMeasure x A = ‖μS A x‖ ^ 2 := by
  rw [show μS.toSignedMeasure x A = RCLike.re ⟪x, μS A x⟫_ℂ from rfl, inner_apply_self]
  norm_cast

/-- The measure `μₓ A = ‖μS A x‖²` of a vector `x`. -/
def measure (x : H) : Measure α :=
  (μS.toSignedMeasure x).toMeasureOfZeroLE Set.univ MeasurableSet.univ
    ((VectorMeasure.le_restrict_univ_iff_le _ _).mpr fun A _ ↦ by simp [toSignedMeasure_apply])

instance (x : H) : IsFiniteMeasure (μS.measure x) := by
  unfold measure
  infer_instance

lemma measure_real_apply (x : H) {A : Set α} (hA : MeasurableSet A) :
    (μS.measure x).real A = ‖μS A x‖ ^ 2 := by
  rw [measure, SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hA, univ_inter,
    toSignedMeasure_apply]

/-- The measure of `x` has total mass `‖x‖²`. -/
lemma measure_real_univ (x : H) : (μS.measure x).real Set.univ = ‖x‖ ^ 2 := by
  simp [measure_real_apply]

/-- The measure of a unit vector is a probability measure. -/
lemma isProbabilityMeasure_measure {x : H} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (μS.measure x) := by
  simp [isProbabilityMeasure_iff_real, measure_real_univ, hx]

/-!
## D. The spectral measure of a Hilbert basis
-/

/-- The spectral measure of a Hilbert basis projects onto the closed span of the `bᵢ` with
  `i ∈ A`. -/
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

/-- A single index projects onto the basis vector `bᵢ`. -/
lemma ofHilbertBasis_singleton (b : HilbertBasis ι ℂ H) (i : ι) (x : H) :
    ofHilbertBasis b {i} x = ⟪b i, x⟫_ℂ • b i :=
  ((b.hasSum_starProjection {i} x).unique (hasSum_fintype _)).trans (by simp)

/-- The measure of `x` gives `{i}` the mass `|⟪bᵢ, x⟫|²`. -/
lemma measure_ofHilbertBasis_singleton (b : HilbertBasis ι ℂ H) (i : ι) (x : H) :
    ((ofHilbertBasis b).measure x).real {i} = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  simp [measure_real_apply _ _ (.of_discrete), ofHilbertBasis_singleton, norm_smul,
    b.orthonormal.1 i]

end SpectralMeasure

end
