import JSP286.Negative

/-!
# The converse to the growth criterion

Use zero-based ranks. At a jump, choose the ceiling itself and remember
the rank of this jump as the minimum gap required at the next one.
If jumps stopped, the ordinary continuation would have bounded cumulative
excess over the floor, or at worst linearly growing excess when the floor
stays within a constant of the rank.
-/

namespace JSP286
open Finset Filter

namespace Jump

variable (f g : ℕ → ℕ) (T : ℕ)

/-- Current term, inclusive prefix sum and most recent jump rank.
Before the common threshold T we simply take the floor sequence. -/
private def state : ℕ → ℕ × ℕ × ℕ :=
  Nat.rec (f 0, f 0, 0) fun n s =>
    if T ≤ n ∧ s.2.1 + s.2.2 < g (n+1) then
      (g (n+1), s.2.1 + g (n+1), n+1)
    else
      let b := max (s.1 + 1) (f (n+1))
      (b, s.2.1 + b, s.2.2)

private def a (n : ℕ) := (state f g T n).1
private def last (n : ℕ) := (state f g T n).2.2
private def ready (n : ℕ) : Prop :=
  T ≤ n ∧ (∑ i ∈ range (n+1), a f g T i) + last f g T n < g (n+1)

private theorem state_sum (n : ℕ) :
    (state f g T n).2.1 = ∑ i ∈ range (n+1), a f g T i := by
  induction n with
  | zero => simp [state, a]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    unfold a
    rw [show state f g T (n+1) =
          if T ≤ n ∧ (state f g T n).2.1 + (state f g T n).2.2 < g (n+1) then
            (g (n+1), (state f g T n).2.1 + g (n+1), n+1)
          else
            let b := max ((state f g T n).1 + 1) (f (n+1))
            (b, (state f g T n).2.1 + b, (state f g T n).2.2) from rfl]
    split <;> rfl

private theorem step (n : ℕ) (hr : ready f g T n) :
    a f g T (n+1) = g (n+1) ∧ last f g T (n+1) = n+1 := by
  unfold ready last at hr
  rw [← state_sum] at hr
  have e : state f g T (n+1) = (g (n+1), (state f g T n).2.1 + g (n+1), n+1) :=
    ite_eq_left hr
  simp [a, last, e]

private theorem fill (n : ℕ) (hr : ¬ready f g T n) :
    a f g T (n+1) = max (a f g T n + 1) (f (n+1)) ∧
    last f g T (n+1) = last f g T n := by
  unfold ready last at hr
  rw [← state_sum] at hr
  let b := max ((state f g T n).1 + 1) (f (n+1))
  have e : state f g T (n+1) = (b, (state f g T n).2.1 + b, (state f g T n).2.2) :=
    ite_eq_right hr
  simp [a, last, e, b]

private theorem increasing : StrictMono (a f g T) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hr : ready f g T n
  · rw [(step f g T n hr).1]
    have h : a f g T n ≤ ∑ i ∈ range (n+1), a f g T i :=
      single_le_sum (f := a f g T) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    exact lt_of_le_of_lt (h.trans (Nat.le_add_right ..)) hr.2
  · rw [(fill f g T n hr).1]
    omega

private theorem last_mono : Monotone (last f g T) := by
  have bd (n : ℕ) : last f g T n ≤ n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      by_cases hr : ready f g T n
      · exact (step f g T n hr).2.le
      · rw [(fill f g T n hr).2]
        omega
  apply monotone_nat_of_le_succ
  intro n
  by_cases hr : ready f g T n
  · rw [(step f g T n hr).2]
    exact (bd n).trans (Nat.le_succ _)
  · exact (fill f g T n hr).2.ge

private theorem sandwich (hf : StrictMono f)
    (hg : ∀ n ≥ T, f n ≤ g n ∧ g n + 1 ≤ g (n+1)) :
    ∀ᶠ n : ℕ in atTop, f n ≤ a f g T n ∧ a f g T n ≤ g n := by
  have bd (n : ℕ) : f n ≤ a f g T n ∧
      (n ≤ T → a f g T n = f n) ∧ (T ≤ n → a f g T n ≤ g n) := by
    induction n with
    | zero =>
      exact ⟨le_rfl, fun _ => rfl, fun h => (hg 0 h).1⟩
    | succ n ih =>
      by_cases hr : ready f g T n
      · rw [(step f g T n hr).1]
        have ht := hr.1
        exact ⟨(hg (n+1) (by omega)).1, by omega, fun _ => le_rfl⟩
      · rw [(fill f g T n hr).1]
        by_cases h : T ≤ n
        · exact ⟨le_max_right _ _, by omega, fun hn =>
            max_le ((Nat.succ_le_succ (ih.2.2 h)).trans (hg n h).2) (hg (n+1) hn).1⟩
        · rw [ih.2.1 (by omega), max_eq_right (Nat.succ_le_of_lt (hf (Nat.lt_succ_self n)))]
          exact ⟨le_rfl, fun _ => rfl, fun hn => (hg (n+1) hn).1⟩
  exact eventually_atTop.mpr ⟨T, fun n hn => ⟨(bd n).1, (bd n).2.2 hn⟩⟩


/-- If the jumps stop, the ceiling cannot exceed the constructed prefix
sum by more than a constant, and the terms can be bounded using one offset. -/
private theorem stopped (B : ℕ) (no : ∀ n ≥ B, ¬ ready f g T n)
    (hf : StrictMono f) :
    ∃ C D : ℕ, (∀ n, g n ≤ (∑ i ∈ range n, a f g T i) + C) ∧
      ∀ i, a f g T i ≤ max (i + D) (f i) := by
  let J := ∑ i ∈ range (B+T+1), g i
  refine ⟨J + last f g T B, a f g T B, ?_, ?_⟩
  · have hlast (n : ℕ) (h : B ≤ n) : last f g T n = last f g T B := by
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact (fill f g T n (no n hn)).2.trans ih
    intro n
    by_cases h : n ≤ B+T
    · have : g n ≤ J :=
        single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      omega
    cases n with
    | zero => omega
    | succ n =>
      have hle : g (n+1) ≤ (∑ i ∈ range (n+1), a f g T i) + last f g T n :=
        le_of_not_gt (fun h' => no n (by omega) ⟨by omega, h'⟩)
      rw [hlast n (by omega)] at hle
      omega
  · intro i
    by_cases hi : B ≤ i
    · induction i, hi using Nat.le_induction with
      | base => exact le_trans (Nat.le_add_left ..) (le_max_left _ _)
      | succ i hi ih =>
        rw [(fill f g T i (no i hi)).1]
        have hfi : f i < f (i+1) := hf (Nat.lt_succ_self i)
        omega
    · exact ((increasing f g T).monotone (show i ≤ B by omega)).trans
        ((Nat.le_add_left ..).trans (le_max_left _ _))

private theorem late_jump (hf : StrictMono f)
    (hfail : ((∀ D : ℕ, ∃ N, ∀ n ≥ N, n+D ≤ f n) ∧
      (∀ C : ℕ, ∃ n, (∑ i ∈ range n, f i) + C < g n)) ∨
      (∀ C : ℕ, ∃ n, (∑ i ∈ range n, f i) + C*(n+1) < g n)) (B : ℕ) :
    ∃ n ≥ B, ready f g T n := by
  by_contra! no
  obtain ⟨C, D, cost, linear⟩ := stopped f g T B no hf
  rcases hfail with ⟨hD, fail⟩ | fail
  · obtain ⟨N, hN⟩ := hD D
    let E := ∑ i ∈ range N, a f g T i
    have excess (n : ℕ) :
        (∑ i ∈ range n, a f g T i) ≤ (∑ i ∈ range n, f i) + E := by
      induction n with
      | zero => simp
      | succ n ih =>
        by_cases hn : n < N
        · have hl : (∑ i ∈ range (n+1), a f g T i) ≤ E :=
            sum_le_sum_of_subset (range_mono hn)
          exact hl.trans (Nat.le_add_left ..)
        · have hi := (linear n).trans (max_le (hN n (by omega)) le_rfl)
          rw [sum_range_succ, sum_range_succ]
          omega
    obtain ⟨n, hn⟩ := fail (C+E)
    have := excess n
    have := cost n
    omega
  · have excess (n : ℕ) :
        (∑ i ∈ range n, a f g T i) ≤ (∑ i ∈ range n, f i) + D*n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hii : n ≤ f n := hf.id_le n
        have := linear n
        rw [sum_range_succ, sum_range_succ, Nat.mul_succ]
        omega
    obtain ⟨n, hn⟩ := fail (C+D)
    have := cost n
    have := excess n
    rw [Nat.mul_succ, Nat.add_mul] at hn
    omega

/-- A jump opens a permanent gap. All admissible summands below the new
term belong to the preceding prefix, whose whole sum is too small. -/
private theorem gaps (late : ∀ b : ℕ, ∃ n ≥ b, ready f g T n) :
    ∀ L B : ℕ, ∃ m ≥ B, ∀ x : ℕ, m < x → x ≤ m + L →
      x ∉ subsetSums (Set.range (a f g T)) := by
  intro L B
  obtain ⟨s, hs, hr⟩ := late (max L B)
  obtain ⟨n, hn, hn'⟩ := late (s+1)
  have hlast : L ≤ last f g T n := by
    have := (last_mono f g T) hn
    rw [(step f g T s hr).2] at this
    omega
  have hi := increasing f g T
  have hlarge : B ≤ ∑ i ∈ range (n+1), a f g T i := by
    have h : n ≤ a f g T n := hi.id_le n
    refine le_trans (show B ≤ a f g T n by omega) ?_
    exact single_le_sum (f := a f g T) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  refine ⟨_, hlarge, ?_⟩
  intro x hx hu
  have hupper : x < a f g T (n+1) := by
    rw [(step f g T n hn').1]
    exact (hu.trans (Nat.add_le_add_left hlast _)).trans_lt hn'.2
  rintro ⟨V, hv, rfl⟩
  have hsub : V ⊆ (range (n+1)).image (a f g T) := by
    intro y hy
    obtain ⟨i, rfl⟩ := hv hy
    have hle : a f g T i ≤ ∑ t ∈ V, t :=
      single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
    exact mem_image.mpr ⟨i, mem_range.mpr (hi.lt_iff_lt.mp (hle.trans_lt hupper)), rfl⟩
  have hle : (∑ t ∈ V, t) ≤ ∑ t ∈ (range (n+1)).image (a f g T), t :=
    sum_le_sum_of_subset hsub
  rw [sum_image hi.injective.injOn] at hle
  exact (not_le_of_gt hx) hle

end Jump

/-- Converse of Theorem 1 in zero-based ranks. The ceiling itself is an
admissible value at a jump, so this direction needs no growth bound on f. -/
theorem jump (f g : ℕ → ℕ) (hf : StrictMono f) (hf0 : 0 < f 0)
    (_hfO : ∃ H : ℕ, ∀ n, f n ≤ H*(n+1))
    (hg : ∀ᶠ n : ℕ in atTop, f n ≤ g n ∧ g n + 1 ≤ g (n+1))
    (hfail : ((∀ D : ℕ, ∃ N, ∀ n ≥ N, n+D ≤ f n) ∧
      (∀ C : ℕ, ∃ n, (∑ i ∈ range n, f i) + C < g n)) ∨
      (∀ C : ℕ, ∃ n, (∑ i ∈ range n, f i) + C*(n+1) < g n)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧
      (∀ᶠ n : ℕ in atTop, f n ≤ a n ∧ a n ≤ g n) ∧
      (∀ L B : ℕ, ∃ m ≥ B, ∀ x : ℕ, m < x → x ≤ m + L →
        x ∉ subsetSums (Set.range a)) := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp hg
  exact ⟨Jump.a f g T, Jump.increasing f g T, hf0, Jump.sandwich f g T hf ht,
    Jump.gaps f g T (Jump.late_jump f g T hf hfail)⟩

end JSP286
