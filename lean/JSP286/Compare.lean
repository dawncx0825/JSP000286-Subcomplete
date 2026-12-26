import JSP286.Defs

/-!
# Reduction to a natural-valued comparison sequence

Take positive parts in the bounded-deficit case. In the linear-deficit case
the excess of the enumeration over its rank tends to infinity, so that a
fixed increase of the comparison sequence is eventually allowed.
-/

namespace JSP286
open Filter Finset

/-- Absorb rounding and the finitely many unchecked ranks into one constant. -/
private theorem all_ranks (a u : ℕ → ℕ) (ha : StrictMono a) (C : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (∑ i ∈ range n, (u i : ℝ)) + C) :
    ∃ B : ℕ, ∀ n : ℕ, a n ≤ (∑ i ∈ range n, u i) + B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨b, hb⟩ := exists_nat_gt C
  refine ⟨b + a N, fun n => ?_⟩
  rcases le_total n N with hn | hn
  · have := ha.monotone hn
    omega
  · have h₁ : (a n : ℝ) ≤ (∑ i ∈ range n, (u i : ℝ)) + b :=
      (hN n hn).trans (add_le_add le_rfl hb.le)
    have h₂ : a n ≤ (∑ i ∈ range n, u i) + b := by exact_mod_cast h₁
    omega

/-- Both alternatives of the growth criterion give the hypotheses needed
by the pairing argument when the enumeration is not eventually consecutive. -/
theorem comparison (a : ℕ → ℕ) (ha : StrictMono a) (f : ℕ → ℤ) (g : ℕ → ℝ)
    (hfO : ∃ H : ℕ, ∀ n : ℕ, f n ≤ (H : ℤ)*((n : ℤ)+1))
    (hlim : ∀ D : ℕ, ∃ N, ∀ n ≥ N, n+D ≤ a n)
    (hb : ∀ᶠ n : ℕ in atTop, f n ≤ (a n : ℤ) ∧ (a n : ℝ) ≤ g n)
    (ht : (∃ C : ℝ, ∀ n : ℕ, g n ≤ (∑ i ∈ range n, (f i : ℝ)) + C) ∨
      ((∃ D : ℤ, ∀ n : ℕ, f n ≤ (n : ℤ) + D) ∧
       (∃ C : ℝ, ∀ n : ℕ, g n ≤ (∑ i ∈ range n, (f i : ℝ)) + C * ((n : ℝ)+1)))) :
    ∃ (u : ℕ → ℕ) (H C : ℕ), (∀ i, u i ≤ H*(i+1)) ∧
      (∃ N, ∀ n ≥ N, u n ≤ a n) ∧ (∀ n : ℕ, a n ≤ (∑ i ∈ range n, u i) + C) := by
  rcases ht with ⟨C, hC⟩ | ⟨⟨D, hD⟩, ⟨C, hC⟩⟩
  · obtain ⟨H, hH⟩ := hfO
    let u (i : ℕ) := (f i).toNat
    have hup : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (∑ i ∈ range n, (u i : ℝ)) + C := by
      filter_upwards [hb] with n hn
      refine (hn.2.trans (hC n)).trans (add_le_add (sum_le_sum ?_) le_rfl)
      intro i _
      exact_mod_cast Int.self_le_toNat (f i)
    obtain ⟨B, hB⟩ := all_ranks a u ha C hup
    refine ⟨u, H, B, ?_, ?_, hB⟩
    · intro i
      apply Int.toNat_le.mpr
      push_cast
      exact hH i
    · obtain ⟨N, hN⟩ := eventually_atTop.mp hb
      exact ⟨N, fun n hn => Int.toNat_le.mpr (hN n hn).1⟩
  · obtain ⟨b, hb'⟩ := exists_nat_gt C
    let M := D.toNat + b
    let u (i : ℕ) := i + M
    have hpoint (i : ℕ) : (f i : ℝ) + C ≤ (u i : ℝ) := by
      have hi : (f i : ℝ) ≤ (i : ℝ) + (D.toNat : ℝ) := by
        exact_mod_cast (hD i).trans (add_le_add le_rfl (Int.self_le_toNat D))
      simp only [u, M, Nat.cast_add, ← add_assoc]
      exact add_le_add hi hb'.le
    have hup : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (∑ i ∈ range n, (u i : ℝ)) + C := by
      filter_upwards [hb] with n hn
      have hs := sum_le_sum (s := range n) (fun i _ => hpoint i)
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
      refine (hn.2.trans (hC n)).trans ?_
      linarith only [hs]
    obtain ⟨B, hB⟩ := all_ranks a u ha C hup
    refine ⟨u, M+1, B, ?_, hlim M, hB⟩
    intro i
    dsimp only [u]
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

end JSP286
