/-
The two final statements are adapted from FormalConjectures/ErdosProblems/344.lean
at 685248b9d6c7d694d8f07fa39723ebd7d4c32768.
Copyright 2026 The Formal Conjectures Authors. Apache 2.0 (see LICENSE).
The proof terms and the strengthened theorem are new to this project.
-/
module

public import JSP286.Positive

@[expose] public section

open Filter

namespace JSP286

/-- Counting starts at one, regardless of whether zero belongs to A. -/
private theorem positive_count (A : Set ℕ) (x : ℕ) :
    (A ∩ Set.Ici 1).countUpTo x = A.countUpTo x := by
  unfold Set.countUpTo
  congr 1
  ext
  simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
  tauto

private theorem infinite_positive (A : Set ℕ) (C : ℝ) (N : ℕ)
    (h : ∀ x ≥ N, Real.sqrt (2*(x : ℝ)) - C ≤ (A.countUpTo x : ℝ)) :
    (A ∩ Set.Ici 1).Infinite := by
  let T := A ∩ Set.Ici 1
  intro hfin
  obtain ⟨m,hm⟩ := exists_nat_gt (C + (T.ncard : ℝ))
  let x := N + m^2
  have hcount : A.countUpTo x ≤ T.ncard := by
    rw [← positive_count A]
    exact Set.ncard_le_ncard Set.inter_subset_left hfin
  have hu : (A.countUpTo x : ℝ) ≤ T.ncard := by exact_mod_cast hcount
  have hs : (m : ℝ) ≤ Real.sqrt (2*(x : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show m^2 ≤ 2*x by dsimp [x]; omega)
  linarith [h x (by unfold x; omega)]

/-- The only use of the lower count is at x = a n - 1. -/
private theorem at_rank (A : Set ℕ) (C : ℝ) (N : ℕ)
    (h : ∀ x ≥ N, Real.sqrt (2*(x : ℝ)) - C ≤ (A.countUpTo x : ℝ))
    (a : ℕ → ℕ) (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hr : Set.range a = A ∩ Set.Ici 1) (n : ℕ) (hn : n ≥ N+1) :
    2*a n ≤ (n+⌈C⌉₊)^2+2 := by
  let x := a n - 1
  have hx : x+1 = a n := Nat.sub_add_cancel (hp n)
  have hN : x ≥ N := by have := ha.le_apply (x := n); omega
  have hc : A.countUpTo x = n := by
    rw [← positive_count A, ← hr]
    exact count_enum a ha hp n x (fun i hi => by have := ha hi; omega) (by omega)
  have hs := h x hN
  rw [hc] at hs
  have hm : Real.sqrt (2*(x : ℝ)) ≤ (n : ℝ) + (⌈C⌉₊ : ℝ) := by
    linarith [Nat.le_ceil C]
  have ht : 2*x ≤ (n+⌈C⌉₊)^2 := by exact_mod_cast (Real.sqrt_le_iff.mp hm).2
  omega

/-- Corollary 2, bounded loss. The threshold can depend on both C and A. -/
theorem bounded_loss (C : ℝ) (_hC : 0 ≤ C) (A : Set ℕ)
    (h : ∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) - C ≤ A.countUpTo N) :
    IsSubcomplete A := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let T := A ∩ Set.Ici 1
  have hi : (Set.ofPred (fun i => i ∈ T)).Infinite := infinite_positive A C N hN
  let a := Nat.nth (fun i => i ∈ T)
  have ha : StrictMono a := Nat.nth_strictMono hi
  have hp : ∀ i, 0 < a i := fun i => (show a i ∈ T from Nat.nth_mem_of_infinite hi i).2
  have hr : Set.range a = T := Nat.range_nth_of_infinite hi
  obtain ⟨b,d,hd,hs⟩ := quadratic a ha (hp 0) ⌈C⌉₊ (N+1) (at_rank A C N hN a ha hp hr)
  refine ⟨b,d,hd,fun k => ?_⟩
  obtain ⟨s,hsub,he⟩ := hs k
  rw [hr] at hsub
  exact ⟨s,hsub.trans Set.inter_subset_left,he⟩

end JSP286

namespace Erdos344

theorem erdos_344.variants.sqrt_two :
    ∀ A : Set ℕ, (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) ≤ A.countUpTo N) →
      IsSubcomplete A := by
  intro A h
  apply JSP286.bounded_loss 0 le_rfl A
  simpa only [sub_zero] using h

theorem erdos_344 :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set ℕ,
      (∀ᶠ N : ℕ in atTop, C * Real.sqrt N ≤ A.countUpTo N) → IsSubcomplete A := by
  refine ⟨Real.sqrt 2, by positivity, fun A h => erdos_344.variants.sqrt_two A ?_⟩
  filter_upwards [h] with n hn
  rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

end Erdos344
