/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.Isomorphisms
public import Physlib.ProbabilisticTheory.OrderUnit.Basic
public import Physlib.ProbabilisticTheory.State.Basic

/-!
# States with prescribed expectation values

## i. Overview

Measurements give the expectation values of some observables only. They belong to a state of the
system if every positive combination of these observables has a positive expectation value.

## ii. Key results

- `ProbabilisticTheory.State.exists_forall_apply_eq` : a state with prescribed expectation values.

## iii. Table of contents

- A. Existence of a state

## iv. References

* None.
-/

@[expose] public section

namespace ProbabilisticTheory.State

variable {P : ProbabilisticTheory} {κ : Type*}

/-! ## A. Existence of a state -/

/-- Prescribed expectation values `m k` of observables `a k` are those of a state if every positive
combination of the observables has a positive expectation value. -/
lemma exists_forall_apply_eq (a : κ → P.Observables) (m : κ → ℝ) {k₀ : κ} (ha : a k₀ = 1)
    (hm : m k₀ = 1) (h : ∀ c : κ →₀ ℝ, 0 ≤ Finsupp.linearCombination ℝ a c →
      0 ≤ Finsupp.linearCombination ℝ m c) : ∃ ω : P.State, ∀ k, ω (a k) = m k := by
  let L := Finsupp.linearCombination ℝ a
  let M := Finsupp.linearCombination ℝ m
  have hker : LinearMap.ker L ≤ LinearMap.ker M := by
    intro c hc
    have hc : L c = 0 := hc
    exact le_antisymm (by simpa using h (-c) (by rw [map_neg]; exact (neg_eq_zero.mpr hc).ge))
      (h c hc.ge)
  let f : LinearMap.range L →ₗ[ℝ] ℝ :=
    (LinearMap.ker L).liftQ M hker ∘ₗ L.quotKerEquivRange.symm.toLinearMap
  have hf (c : κ →₀ ℝ) : f ⟨L c, c, rfl⟩ = M c :=
    congrArg _ (L.quotKerEquivRange_symm_apply_image c ⟨c, rfl⟩)
  have hL (k : κ) : L (Finsupp.single k 1) = a k := by simp [L]
  have hM (k : κ) : M (Finsupp.single k 1) = m k := by simp [M]
  obtain ⟨g, hg, hg0⟩ := riesz_extension (.positive ℝ P.Observables) ⟨LinearMap.range L, f⟩
    (by
      rintro ⟨_, c, rfl⟩ hc
      exact (h c hc).trans_eq (hf c).symm)
    (by
      intro A
      obtain ⟨r, hr⟩ := exists_real_shift_nonneg A
      exact ⟨⟨r • 1, r • Finsupp.single k₀ 1, by rw [map_smul, hL, ha]⟩, hr⟩)
  have hgL (k : κ) : g (a k) = m k := by
    rw [← hL, ← hM, ← hf]
    exact hg ⟨_, _, rfl⟩
  exact ⟨.ofLinearMap g hg0 (by rw [← ha, hgL, hm]), hgL⟩

end ProbabilisticTheory.State
