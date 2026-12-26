import JSP286.Defs

/-!
# Reduction of the failed growth test to positive integer bounds

We use zero-based indices. The ceiling `g n` bounds the next term after
the first `n` terms. Truncating the real ceiling loses less than one.
Replacing `f n` by its maximum with `n+1` costs at most a linear total,
and only a bounded total if `f n - n` is unbounded.
-/

open Filter Finset

namespace JSP286

/-- The growth test of Theorem 1. At bounded offsets, `n+1` in place of
`n` includes rank zero without changing the test on positive ranks. -/
def Test (f : ℕ → ℤ) (g : ℕ → ℝ) : Prop :=
  (∃ C : ℝ, ∀ n : ℕ, g n ≤ (∑ i ∈ range n, (f i : ℝ)) + C) ∨
    ((∃ D : ℤ, ∀ n : ℕ, f n ≤ (n : ℤ) + D) ∧
      (∃ C : ℝ, ∀ n : ℕ, g n ≤ (∑ i ∈ range n, (f i : ℝ)) + C * ((n : ℝ) + 1)))

namespace Normalize

variable (f : ℕ → ℤ) (g : ℕ → ℝ)

private def lower (n : ℕ) := max (n + 1) (f n).toNat

private lemma step (hf : StrictMono f) : StrictMono (lower f) := by
  intro i j hij
  have := hf hij
  unfold lower
  omega

private lemma linear (hfO : ∃ H : ℕ, ∀ n : ℕ, f n ≤ (H : ℤ) * ((n : ℤ) + 1)) :
    ∃ H : ℕ, ∀ n, lower f n ≤ H * (n + 1) := by
  obtain ⟨H, hH⟩ := hfO
  refine ⟨H + 1, fun n => max_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) ?_⟩
  have ha : (f n).toNat ≤ H * (n + 1) := Int.toNat_le.mpr (by exact_mod_cast hH n)
  exact ha.trans (Nat.mul_le_mul_right _ (Nat.le_succ H))

private lemma offset (hf : StrictMono f) (D : ℤ) (k : ℕ) (hk : (k : ℤ) + D ≤ f k)
    (n : ℕ) (hn : k ≤ n) : (n : ℤ) + D ≤ f n := by
  induction n, hn using Nat.le_induction with
  | base => exact hk
  | succ n hn ih =>
    have : f n < f (n + 1) := hf (Nat.lt_succ_self n)
    omega

private lemma cost_linear (hf : StrictMono f) :
    ∃ K : ℕ, ∀ n : ℕ, ((∑ i ∈ range n, lower f i : ℕ) : ℝ) ≤
      (∑ i ∈ range n, (f i : ℝ)) + (K : ℝ) * n := by
  let K := (1 - f 0).toNat
  refine ⟨K, ?_⟩
  intro n
  have hb (i : ℕ) : (lower f i : ℝ) ≤ (f i : ℝ) + K := by
    have hi := offset f hf (f 0) 0 (by simp) i (Nat.zero_le _)
    have he : (lower f i : ℤ) ≤ f i + K := by unfold lower K; omega
    exact_mod_cast he
  rw [Nat.cast_sum, mul_comm (K : ℝ)]
  calc
    _ ≤ ∑ i ∈ range n, ((f i : ℝ) + K) := sum_le_sum (fun i _ => hb i)
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

private lemma cost_constant (hf : StrictMono f)
    (unb : ¬ ∃ D : ℤ, ∀ n : ℕ, f n ≤ (n : ℤ) + D) :
    ∃ K : ℝ, ∀ n : ℕ, ((∑ i ∈ range n, lower f i : ℕ) : ℝ) ≤
      (∑ i ∈ range n, (f i : ℝ)) + K := by
  push Not at unb
  obtain ⟨k, hk⟩ := unb 1
  obtain ⟨B, hB⟩ := cost_linear f hf
  refine ⟨(B : ℝ) * k, ?_⟩
  intro n
  by_cases hn : k ≤ n
  · induction n, hn using Nat.le_induction with
    | base => exact hB k
    | succ n hn ih =>
      have hi := offset f hf 1 k hk.le n hn
      have he : (lower f n : ℤ) = f n := by unfold lower; omega
      have her : (lower f n : ℝ) = (f n : ℝ) := by exact_mod_cast he
      rw [sum_range_succ, Nat.cast_add, her, sum_range_succ]
      linarith
  · exact (hB n).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hn)) (by positivity)) _)

private lemma dichotomy (hf : StrictMono f) (hfail : ¬ Test f g) :
    ((∀ D : ℕ, ∃ N, ∀ n ≥ N, n + D ≤ lower f n) ∧
     (∀ C : ℕ, ∃ n, (∑ i ∈ range n, lower f i) + C < ⌊g n⌋₊)) ∨
    (∀ C : ℕ, ∃ n, (∑ i ∈ range n, lower f i) + C * (n + 1) < ⌊g n⌋₊) := by
  by_cases hb : ∃ D : ℤ, ∀ n : ℕ, f n ≤ (n : ℤ) + D
  · right
    intro C
    by_contra! small
    obtain ⟨K, hK⟩ := cost_linear f hf
    refine hfail (.inr ⟨hb, (C : ℝ) + K + 1, ?_⟩)
    intro n
    have hs : (⌊g n⌋₊ : ℝ) ≤ ((∑ i ∈ range n, lower f i : ℕ) : ℝ) +
        (C : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast small n
    linarith [Nat.lt_floor_add_one (g n), hK n, Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) K]
  · left
    refine ⟨?_, ?_⟩
    · intro D
      push Not at hb
      obtain ⟨k, hk⟩ := hb D
      refine ⟨k, fun n hn => ?_⟩
      have := offset f hf D k hk.le n hn
      unfold lower
      omega
    · intro C
      by_contra! small
      obtain ⟨K, hK⟩ := cost_constant f hf hb
      refine hfail (.inl ⟨K + C + 1, ?_⟩)
      intro n
      have hs : (⌊g n⌋₊ : ℝ) ≤ ((∑ i ∈ range n, lower f i : ℕ) : ℝ) + C := by
        exact_mod_cast small n
      linarith [Nat.lt_floor_add_one (g n), hK n]

private lemma eventual_room
    (hg : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ g n ∧ g n + 1 ≤ g (n + 1))
    (large : ∀ C : ℕ, ∃ n, (∑ i ∈ range n, lower f i) + C < ⌊g n⌋₊) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  let G := fun i => ⌊g i⌋₊
  obtain ⟨k, hk⟩ := large ((range N).sup G)
  have hNk : N ≤ k := by
    by_contra! h
    have hbound : ⌊g k⌋₊ ≤ (range N).sup G := le_sup (f := G) (mem_range.mpr h)
    omega
  have hs : k ≤ ∑ i ∈ range k, lower f i := by
    calc
      k = ∑ _i ∈ range k, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => le_trans (Nat.succ_pos i) (le_max_left _ _))
  have hk' : k + 1 ≤ ⌊g k⌋₊ := by omega
  have hstart := (Nat.le_floor_iff' (Nat.succ_ne_zero k)).mp hk'
  refine eventually_atTop.mpr ⟨k, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_succ] using hstart
  | succ n hn ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_left ih 1).trans (hN n (hNk.trans hn)).2

end Normalize

open Normalize in
/-- A failed real-valued test gives positive integral bounds suitable for
the recursive jump construction, with the corresponding excess unbounded. -/
theorem normalize_failure (f : ℕ → ℤ) (g : ℕ → ℝ) (hf : StrictMono f)
    (hfO : ∃ H : ℕ, ∀ n : ℕ, f n ≤ (H : ℤ) * ((n : ℤ) + 1))
    (hg : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ g n ∧ g n + 1 ≤ g (n + 1))
    (hfail : ¬ Test f g) :
    ∃ F G : ℕ → ℕ, StrictMono F ∧ 0 < F 0 ∧
      (∃ H : ℕ, ∀ n, F n ≤ H * (n + 1)) ∧
      (∀ᶠ n : ℕ in atTop, F n ≤ G n ∧ G n + 1 ≤ G (n + 1) ∧
        f n ≤ (F n : ℤ) ∧ (G n : ℝ) ≤ g n) ∧
      (((∀ D : ℕ, ∃ N, ∀ n ≥ N, n + D ≤ F n) ∧
       (∀ C : ℕ, ∃ n, (∑ i ∈ range n, F i) + C < G n)) ∨
       (∀ C : ℕ, ∃ n, (∑ i ∈ range n, F i) + C * (n + 1) < G n)) := by
  have he := dichotomy f g hf hfail
  refine ⟨lower f, fun n => ⌊g n⌋₊, step f hf, Nat.succ_pos 0 |>.trans_le (le_max_left _ _),
    linear f hfO, ?_, he⟩
  have hlarge : ∀ C : ℕ, ∃ n, (∑ i ∈ range n, lower f i) + C < ⌊g n⌋₊ := by
    rcases he with ⟨_, h⟩ | h
    · exact h
    · intro C
      obtain ⟨n, hn⟩ := h C
      exact ⟨n, lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_right C
        (Nat.succ_pos n)) _) hn⟩
  filter_upwards [hg, eventual_room f g hg hlarge] with n hn room
  have hn0 : 0 ≤ g n := le_trans (by positivity) room
  have hnext : ⌊g n⌋₊ + 1 ≤ ⌊g (n + 1)⌋₊ := by
    rw [← Nat.floor_add_one hn0]
    exact Nat.floor_mono hn.2
  refine ⟨max_le (Nat.le_floor (by simpa using room)) ?_, hnext, ?_, Nat.floor_le hn0⟩
  · rw [Int.toNat_le]
    by_cases hpos : 0 ≤ f n
    · have hle : ((f n).toNat : ℝ) ≤ g n := by
        have eq : ((f n).toNat : ℝ) = (f n : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hpos
        exact eq.le.trans hn.1
      exact Int.toNat_le.mp (Nat.le_floor hle)
    · omega
  · unfold lower
    omega

end JSP286
