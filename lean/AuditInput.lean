import Erdos343

#check Erdos343.erdos_343_eventually
#print Erdos343.CountAtLeast
#print Erdos343.IsSubcomplete
#print axioms Erdos343.erdos_343_eventually

example (f : ℕ → ℕ) (positive : ∀ i, 0 < f i)
    (c : ℝ) (hc : 0 < c)
    (cnt : ∃ M : ℕ, ∀ N ≥ M, ∃ s : Finset ℕ,
      c * (N : ℝ) ≤ (s.card : ℝ) ∧ ∀ i ∈ s, f i ≤ N) :
    ∃ b d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ s : Finset ℕ, ∑ i ∈ s, f i = b + k * d :=
  Erdos343.erdos_343_eventually f positive c hc cnt

#print axioms SmallDensity.make_pairs
#print axioms SmallDensity.order_cut
#print axioms SmallDensity.boost
#print axioms SmallDensity.denseFinite
#print axioms SmallDensity.make_seed
#print axioms SmallDensity.split_separated
#print axioms SmallDensity.near_block
#print axioms SmallDensity.lock_block
#print axioms SmallDensity.free_scale
#print axioms SmallDensity.from_seed
#print axioms SmallDensity.progression_of_dense
