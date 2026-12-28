module

public import Liu343.Main
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Indices of the retained terms and the interface to the two pairing arguments. -/

namespace JSP286
open Finset

open Classical in
noncomputable def pref (R : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range n).filter (· ∈ R)

@[simp] theorem mem_pref {R : Set ℕ} {n i : ℕ} :
    i ∈ pref R n ↔ i < n ∧ i ∈ R := by
  classical
  simp [pref]

def HasPairs (a : ℕ → ℕ) : Prop :=
  ∃ (p q : ℕ → ℕ) (R : Set ℕ),
    Function.Injective p ∧ Function.Injective q ∧
    (∀ i j, p i ≠ q j) ∧ (∀ i, p i ∉ R) ∧ (∀ i, q i ∉ R) ∧
    (∀ i, a (p i) < a (q i)) ∧ R.Infinite ∧
    (∃ G : ℕ, ∀ n ∈ R, a n ≤ (∑ i ∈ pref R n, a i) + G) ∧
    SmallDensity.Progression (fun i => a (q i) - a (p i))

end JSP286
