/-
Copyright 2025, 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
Statements and definitions adapted from Formal Conjectures. See NOTICE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace StatementReview

open Filter

/-- Number of positive elements of A at most N. -/
noncomputable def countUpTo (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 N).ncard

/-- All sums of finite subsets of A, with each element used at most once. -/
def sums (A : Set ℕ) : Set ℕ :=
  {n | ∃ B : Finset ℕ, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

/-- A single infinite arithmetic progression with positive step lies in the subset sums. -/
def subcomplete (A : Set ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, a + k * d ∈ sums A

/-- Erdős 344. One positive absolute constant suffices for every set. -/
theorem solve344 :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set ℕ,
      (∀ᶠ N : ℕ in atTop, C * Real.sqrt N ≤ countUpTo A N) → subcomplete A :=
  by sorry

/-- The sharp square-root-two variant of Erdős 344. -/
theorem sqrt_two :
    ∀ A : Set ℕ, (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) ≤ countUpTo A N) →
      subcomplete A :=
  by sorry

end StatementReview
