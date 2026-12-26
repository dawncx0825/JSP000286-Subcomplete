import JSP286

/-!
Standalone type and axiom audit. The two public problem statements are
restated below with the counting and representation predicates expanded.
This file does not import a challenge statement or supply hypotheses.
-/

open Filter

#print Set.countUpTo
#print subsetSums
#print IsSubcomplete
#print JSP286.Test

#check Erdos343.erdos_343_eventually
#check SmallDensity.progression_of_dense
#check JSP286.transfer_segments
#check JSP286.majorant
#check JSP286.criterion
#check JSP286.criterion_gaps
#check JSP286.bounded_loss
#check Erdos344.erdos_344.variants.sqrt_two
#check Erdos344.erdos_344
#check JSP286.divergent_loss
#check JSP286.not_subcomplete_of_gaps

example : ∃ C : ℝ, 0 < C ∧ ∀ A : Set ℕ,
    (∀ᶠ N : ℕ in atTop, C * Real.sqrt (N : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ)) →
    ∃ b d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ A ∧ b + k * d = ∑ i ∈ S, i :=
  Erdos344.erdos_344

example : ∀ A : Set ℕ,
    (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * (N : ℝ)) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ)) →
    ∃ b d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ A ∧ b + k * d = ∑ i ∈ S, i :=
  Erdos344.erdos_344.variants.sqrt_two

example : ∀ C : ℝ, 0 ≤ C → ∀ A : Set ℕ,
    (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * (N : ℝ)) - C ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ)) →
    ∃ b d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ A ∧ b + k * d = ∑ i ∈ S, i :=
  JSP286.bounded_loss

example : ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
    ∃ A : Set ℕ, A.Infinite ∧
      (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * (N : ℝ)) - h N ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ)) ∧
      (∀ L B : ℕ, ∃ m ≥ B, ∀ x : ℕ, m < x → x ≤ m + L →
        ¬ ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ A ∧ x = ∑ i ∈ S, i) ∧
      ¬ ∃ b d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ S : Finset ℕ,
        (↑S : Set ℕ) ⊆ A ∧ b + k * d = ∑ i ∈ S, i :=
  JSP286.divergent_loss

#print axioms Erdos343.erdos_343_eventually
#print axioms SmallDensity.progression_of_dense
#print axioms JSP286.count_enum
#print axioms JSP286.transfer_segments
#print axioms JSP286.transfer
#print axioms JSP286.labelled_linear
#print axioms JSP286.sparse_pairs
#print axioms JSP286.crossing_general
#print axioms JSP286.majorant
#print axioms JSP286.progression_range
#print axioms JSP286.quadratic
#print axioms JSP286.normalize_failure
#print axioms JSP286.jump
#print axioms JSP286.comparison
#print axioms JSP286.criterion
#print axioms JSP286.criterion_gaps
#print axioms JSP286.bounded_loss
#print axioms Erdos344.erdos_344.variants.sqrt_two
#print axioms Erdos344.erdos_344
#print axioms JSP286.divergent_loss
#print axioms JSP286.not_subcomplete_of_gaps
