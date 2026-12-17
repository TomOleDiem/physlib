/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Physlib.Mathematics.ForMathlib.Exponential
public import Physlib.ProbabilisticTheory.Channel.Convex
public import Physlib.ProbabilisticTheory.Channel.Norm

/-!
# Relaxation of a system

A channel that acts at random times with a constant rate.

## i. Overview

Let `Δ` be a channel that has the same effect when it is applied twice. Suppose that `Δ` hits a
system at random times with rate `γ`. The system is untouched up to the time `t` with probability
`exp (-γ t)`. Otherwise `Δ` has acted on it. So the evolution up to the time `t` is the channel
`exp (-γ t) id + (1 - exp (-γ t)) Δ`.

These channels form a semigroup with the generator `γ (Δ - id)`. The system relaxes exponentially
fast to the outputs of `Δ`.

## ii. Key results

- `Channel.relaxation` : the relaxation of a system under an idempotent channel.
- `Channel.toContinuousLinearMap_relaxation` : the relaxation is the exponential of its generator.
- `Channel.hasDerivWithinAt_relaxation` : the evolution equation.
- `Channel.tendsto_relaxation` : the relaxation converges to the idempotent channel.

## iii. Table of contents

- A. The relaxation semigroup
- B. The generator
- C. The limit of long times

## iv. References

* None.

-/

@[expose] public section

open Filter ProbabilisticTheory Topology
open scoped NNReal

namespace Channel

variable {P : ProbabilisticTheory} {Δ : Channel P P}

/-! ## A. The relaxation semigroup -/

/-- Applying `Δ` with two independent probabilities multiplies the probabilities `s` and `t` that
nothing happens. -/
lemma mix_id_mul_mix_id (hΔ : IsIdempotentElem Δ) (s t : unitInterval) :
    mix (.id P) Δ s * mix (.id P) Δ t = mix (.id P) Δ (s * t) := by
  ext A
  have h : Δ (Δ A) = Δ A := congr($hΔ A)
  simp only [mul_apply, mix_apply, id_apply, map_add, map_smul, h, Set.Icc.coe_mul]
  module

/-- The relaxation of a system on which the idempotent channel `Δ` acts at random times with rate
`γ`. -/
noncomputable def relaxation (hΔ : IsIdempotentElem Δ) (γ : ℝ≥0) : AddChar ℝ≥0 (Channel P P) where
  toFun t := mix (.id P) Δ
    ⟨Real.exp (-(γ * t)), Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by simp; positivity)⟩
  map_zero_eq_one' := by
    ext A
    simp
  map_add_eq_mul' s t := by
    rw [mix_id_mul_mix_id hΔ]
    congr 1
    ext
    simp [mul_add, Real.exp_add, mul_comm]

variable (hΔ : IsIdempotentElem Δ) (γ t : ℝ≥0)

@[simp]
lemma relaxation_apply (A : P.Observables) : relaxation hΔ γ t A =
    Real.exp (-(γ * t)) • A + (1 - Real.exp (-(γ * t))) • Δ A := rfl

/-! ## B. The generator -/

/-- The relaxation is the exponential of `t γ (Δ - id)`. -/
lemma toContinuousLinearMap_relaxation : (relaxation hΔ γ t).toContinuousLinearMap =
    NormedSpace.exp ((t * γ : ℝ) • (Δ.toContinuousLinearMap - 1)) := by
  have h : IsIdempotentElem Δ.toContinuousLinearMap := by
    ext A
    exact congr($hΔ A)
  rw [← neg_smul_neg, neg_sub, h.one_sub.exp_smul]
  ext A
  simp only [toContinuousLinearMap_apply, relaxation_apply, add_apply, smul_apply, sub_apply,
    one_apply_eq_self, mul_comm (γ : ℝ)]
  module

/-- The evolution equation `d/dt Φₜ(A) = γ (Δ (Φₜ A) - Φₜ A)` of the relaxation `Φₜ`. -/
lemma hasDerivWithinAt_relaxation (A : P.Observables) :
    HasDerivWithinAt (fun s : ℝ ↦ relaxation hΔ γ s.toNNReal A)
      ((γ : ℝ) • (Δ (relaxation hΔ γ t A) - relaxation hΔ γ t A)) (Set.Ici 0) t := by
  have hA : Δ (Δ A) = Δ A := congr($hΔ A)
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (-(γ * s))) (Real.exp (-(γ * t)) * -γ) t :=
    HasDerivAt.exp (hasDerivAt_const_mul (γ : ℝ)).fun_neg
  have h' : HasDerivAt (fun s : ℝ ↦ Δ A + Real.exp (-(γ * s)) • (A - Δ A)) _ t :=
    (h.smul_const (A - Δ A)).const_add (Δ A)
  refine (h'.hasDerivWithinAt.congr_deriv ?_).congr ?_ ?_
  · simp only [relaxation_apply, map_add, map_smul, hA]
    module
  · intro s hs
    simp only [relaxation_apply, Real.coe_toNNReal s hs]
    module
  · simp only [relaxation_apply, Real.toNNReal_coe]
    module

/-! ## C. The limit of long times -/

/-- The relaxation converges to `Δ` in norm. -/
lemma tendsto_relaxation {γ : ℝ≥0} (hγ : 0 < γ) :
    Tendsto (fun t ↦ (relaxation hΔ γ t).toContinuousLinearMap) atTop
      (𝓝 Δ.toContinuousLinearMap) := by
  have h : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(γ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
      (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (NNReal.coe_pos.mpr hγ)
  convert (h.smul_const (1 : P.Observables →L[ℝ] P.Observables)).add
    ((h.const_sub 1).smul_const Δ.toContinuousLinearMap) using 1
  · ext t A
    simp
  · simp

end Channel
