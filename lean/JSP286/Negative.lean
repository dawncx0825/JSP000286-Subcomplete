import JSP286.Defs

/-!
# Divergent losses

A direct construction for the negative half of Corollary 2. At each rank we
try to place the next term beyond the sum of all preceding terms. A jump is
made only if a bound valid on the entire future tail permits it. Otherwise
we append a consecutive integer. The construction uses no density theorem.
-/

open Finset Filter

namespace JSP286

/-- An infinite progression of step `d` meets every interval of `d` consecutive
integers above its start. -/
theorem not_subcomplete_of_gaps {A : Set ℕ}
    (hg : ∀ L B : ℕ, ∃ m ≥ B, ∀ x : ℕ, m < x → x ≤ m + L → x ∉ subsetSums A) :
    ¬ IsSubcomplete A := by
  rintro ⟨b, d, hd, h⟩
  obtain ⟨m, hmb, gap⟩ := hg d b
  have hrem := Nat.mod_lt (m - b) hd
  have hsum := Nat.mod_add_div (m - b) d
  rw [Nat.mul_comm d] at hsum
  refine gap _ ?_ ?_ (h ((m - b) / d + 1))
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

namespace Loss

variable (h : ℕ → ℝ)

/-- Test for choosing `s + n + 1` as term of index `n` (indices start at zero).
The cutoff `2` matters only on a finite initial segment when `h` diverges. -/
private def ready (n s : ℕ) : Prop :=
  ∀ x : ℕ, n ≤ x → 2 * ((s : ℝ) + n + 1) ≤ ((n : ℝ) + max 2 (h x)) ^ 2

/-- The current term and the sum up to and including that term. -/
private noncomputable def state : ℕ → ℕ × ℕ := by
  classical
  exact Nat.rec (1, 1) (fun n t =>
    let b := if ready h (n + 1) t.2 then t.2 + (n + 1) + 1 else t.1 + 1
    (b, t.2 + b))

private noncomputable def a (n : ℕ) := (state h n).1

private lemma state_sum (n : ℕ) :
    (state h n).2 = ∑ i ∈ range (n + 1), a h i := by
  induction n with
  | zero => simp [a, state]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

private lemma jump_step (n : ℕ)
    (hr : ready h (n + 1) (∑ i ∈ range (n + 1), a h i)) :
    a h (n + 1) = (∑ i ∈ range (n + 1), a h i) + (n + 1) + 1 := by
  rw [← state_sum] at hr ⊢
  exact ite_eq_left hr

private lemma fill_step (n : ℕ)
    (hr : ¬ ready h (n + 1) (∑ i ∈ range (n + 1), a h i)) :
    a h (n + 1) = a h n + 1 := by
  rw [← state_sum] at hr
  exact ite_eq_right hr

private lemma increasing : StrictMono (a h) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hr : ready h (n + 1) (∑ i ∈ range (n + 1), a h i)
  · rw [jump_step h n hr]
    have hl : a h n ≤ ∑ i ∈ range (n + 1), a h i :=
      single_le_sum (f := a h) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    omega
  · rw [fill_step h n hr]
    omega

private lemma rank_lt (n : ℕ) : n < a h n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (increasing h (Nat.lt_succ_self n))

/-- The same bound propagates over a consecutive step and is enforced by
the test at a jump. Testing an entire tail accommodates dips of `h`. -/
private lemma square_bound (n x : ℕ) (hx : n ≤ x) :
    2 * (a h n : ℝ) ≤ ((n : ℝ) + max 2 (h x)) ^ 2 := by
  have ht : (2 : ℝ) ≤ max 2 (h x) := le_max_left _ _
  induction n with
  | zero =>
    rw [show a h 0 = 1 from rfl]
    push_cast
    nlinarith
  | succ n ih =>
    by_cases hr : ready h (n + 1) (∑ i ∈ range (n + 1), a h i)
    · rw [jump_step h n hr]
      have hb := hr x hx
      push_cast at hb ⊢
      exact hb
    · rw [fill_step h n hr]
      push_cast
      nlinarith [ih (by omega), Nat.cast_nonneg (α := ℝ) n]

/-- If every term is at most its index plus `K`, an eventual tail
lower bound of `K + 2` on the loss permits a jump. -/
private lemma jump_cost (K : ℕ) (hb : ∀ i, a h i ≤ i + K) (n : ℕ) :
    2 * ((∑ i ∈ range n, a h i) + n + 1) ≤ (n + (K + 2)) ^ 2 := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty]
    nlinarith [Nat.zero_le K, Nat.zero_le (K ^ 2)]
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith [hb n]

private lemma late_jump (hh : Tendsto h atTop atTop) (B : ℕ) :
    ∃ n ≥ B, ready h (n + 1) (∑ i ∈ range (n + 1), a h i) := by
  by_contra! no
  have linear : ∀ i, a h i ≤ i + a h B := by
    intro i
    by_cases hi : B ≤ i
    · induction i, hi using Nat.le_induction with
      | base => omega
      | succ i hi ih =>
        rw [fill_step h i (no i hi)]
        omega
    · have := (increasing h).monotone (show i ≤ B by omega)
      omega
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hh.eventually
    (eventually_ge_atTop (((a h B + 2 : ℕ) : ℝ))))
  let n := max N B
  apply no n (le_max_right _ _)
  intro x hx
  have hsmall := jump_cost h (a h B) linear (n + 1)
  have hc : 2 * (((∑ i ∈ range (n + 1), a h i : ℕ) : ℝ) + ↑(n + 1) + 1) ≤
      (((n + 1 : ℕ) : ℝ) + ((a h B + 2 : ℕ) : ℝ)) ^ 2 := by
    exact_mod_cast hsmall
  refine hc.trans (pow_le_pow_left₀ (by positivity) (add_le_add_right ?_ _) _)
  have hNx : N ≤ x := (le_max_left N B).trans ((Nat.le_succ n).trans hx)
  exact (hN x hNx).trans (le_max_right _ _)

private lemma counted (hh : Tendsto h atTop atTop) :
    ∀ᶠ x : ℕ in atTop, Real.sqrt (2 * (x : ℝ)) - h x ≤
      ((Set.range (a h)).countUpTo x : ℝ) := by
  filter_upwards [hh.eventually (eventually_ge_atTop 2)] with x hx
  have hex : ∃ n, x < a h n := ⟨x, rank_lt h x⟩
  let n := Nat.find hex
  have hn : n ≤ x := Nat.find_min' hex (rank_lt h x)
  have hu : x < a h n := Nat.find_spec hex
  have hl : ∀ i < n, a h i ≤ x := fun _ hi => le_of_not_gt (Nat.find_min hex hi)
  have hp : ∀ i, 0 < a h i := fun i => lt_of_le_of_lt (Nat.zero_le _) (rank_lt h i)
  rw [count_enum (a h) (increasing h) hp n x hl hu, sub_le_iff_le_add]
  have hsq := square_bound h n x hn
  rw [max_eq_right hx] at hsq
  refine Real.sqrt_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu.le) (by norm_num)).trans hsq

private lemma permanent (n x : ℕ) (low : (∑ i ∈ range n, a h i) < x)
    (high : x < a h n) : x ∉ subsetSums (Set.range (a h)) := by
  rintro ⟨s, hs, rfl⟩
  have hsub : s ⊆ (range n).image (a h) := by
    intro y hy
    obtain ⟨i, rfl⟩ := hs hy
    have hl : a h i ≤ ∑ t ∈ s, t :=
      single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
    have hi : i < n := (increasing h).lt_iff_lt.mp (hl.trans_lt high)
    exact mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have hle : (∑ t ∈ s, t) ≤ ∑ t ∈ (range n).image (a h), t :=
    sum_le_sum_of_subset hsub
  rw [sum_image (increasing h).injective.injOn] at hle
  exact (not_le_of_gt low) hle

private lemma gaps (hh : Tendsto h atTop atTop) :
    ∀ L B : ℕ, ∃ m ≥ B, ∀ x : ℕ, m < x → x ≤ m + L →
       x ∉ subsetSums (Set.range (a h)) := by
  intro L B
  obtain ⟨n, hn, hready⟩ := late_jump h hh (max L B)
  have hl : a h n ≤ ∑ i ∈ range (n + 1), a h i :=
    single_le_sum (f := a h) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  refine ⟨_, (le_max_right L B).trans (hn.trans ((rank_lt h n).le.trans hl)), ?_⟩
  intro x hlow hhigh
  apply permanent h (n + 1) x hlow
  rw [jump_step h n hready]
  omega

end Loss

/-- An arbitrarily slowly diverging additive loss permits permanent gaps of
every length, arbitrarily far out. No monotonicity of the loss is assumed. -/
theorem divergent_loss (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    ∃ A : Set ℕ, A.Infinite ∧
      (∀ᶠ n : ℕ in atTop, Real.sqrt (2 * (n : ℝ)) - h n ≤ (A.countUpTo n : ℝ)) ∧
      (∀ L B : ℕ, ∃ m ≥ B, ∀ x : ℕ, m < x → x ≤ m + L → x ∉ subsetSums A) ∧
      ¬ IsSubcomplete A := by
  have hg := Loss.gaps h hh
  exact ⟨Set.range (Loss.a h), Set.infinite_range_of_injective (Loss.increasing h).injective,
    Loss.counted h hh, hg, not_subcomplete_of_gaps hg⟩

end JSP286
