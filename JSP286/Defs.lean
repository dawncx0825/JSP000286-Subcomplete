/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.

The three interface definitions below are adapted from Formal Conjectures,
685248b9d6c7d694d8f07fa39723ebd7d4c32768:
FormalConjecturesForMathlib/Data/Set/CountUpTo.lean
FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean
Imports and comments changed. No problem file is imported.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable def Set.countUpTo (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 N).ncard

def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

def IsSubcomplete (A : Set ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, a + k * d ∈ subsetSums A

namespace JSP286
open Finset

/-- At rank n the positive enumeration counts exactly the first n indices. -/
theorem count_enum (a : ℕ → ℕ) (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (n x : ℕ) (hl : ∀ i < n, a i ≤ x) (hu : x < a n) :
    (Set.range a).countUpTo x = n := by
  have he : Set.range a ∩ Set.Icc 1 x = (↑((range n).image a) : Set ℕ) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Icc, mem_coe, mem_image, mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩, _, hi⟩
      exact ⟨i, ha.lt_iff_lt.mp (hi.trans_lt hu), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hp i, hl i hi⟩
  rw [Set.countUpTo, he, Set.ncard_coe_finset, card_image_of_injective _ ha.injective, card_range]

end JSP286
