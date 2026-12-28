module

public import JSP286.Base

@[expose] public section

/-!
A sequence with quadratically bounded prefix sums has linearly many
small labelled entries. We apply this fact to differences of adjacent
terms of the odd-rank subsequence. Even ranks are left for extension.
-/

namespace JSP286
open Finset SmallDensity

/-- Applications of Liu's positive-density theorem use its integer interface
with a finite witness of distinct indices at every large scale. -/
theorem labelled_linear (a : ℕ → ℕ) (hp : ∀ i, 0 < a i)
    (M D : ℕ) (h : ∀ n, a n ≤ M*n + D) : Progression a := by
  apply progression_of_dense a (4 * (M+1)) (by omega) hp
  refine ⟨4*(M+1)+2*D, ?_⟩
  intro X hX
  let m := X / (2 * (M+1))
  have hfloor : X < (m+1) * (2*(M+1)) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*(M+1))).mp (Nat.lt_succ_self m)
  refine ⟨range m, fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rw [card_range]
    nlinarith
  · intro i hi
    have hm : m * (2*(M+1)) ≤ X := Nat.div_mul_le_self _ _
    have hi' := Nat.mul_le_mul_left M (mem_range.mp hi).le
    nlinarith [h i]

private theorem diff_density (v : ℕ → ℕ) (hp : ∀ i, 0 < v i)
    (P D : ℕ) (hs : ∀ m, ∑ i ∈ range m, v i ≤ P*m^2 + D) :
    Progression v := by
  let Q := 4 * (P+1)
  have hQ : Q > 0 := by unfold Q; omega
  apply progression_of_dense v (4*Q) (by omega) hp
  refine ⟨Q*(D+2), ?_⟩
  intro X hX
  let m := X / Q
  let good := (range m).filter (fun i => v i ≤ X)
  let bad := (range m).filter (fun i => ¬ v i ≤ X)
  have hm : m*Q ≤ X := Nat.div_mul_le_self _ _
  have hm' : X < (m+1)*Q := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self m)
  have hm2 : D+2 ≤ m := (Nat.le_div_iff_mul_le hQ).mpr (by rwa [Nat.mul_comm])
  have hc : good.card + bad.card = m := by
    simpa only [card_range] using card_filter_add_card_filter_not (s := range m)
      (fun i => v i ≤ X)
  have hu : bad.card * X ≤ P*m^2 + D := calc
    _ = ∑ _i ∈ bad, X := by simp
    _ ≤ ∑ i ∈ bad, v i := sum_le_sum fun i hi =>
      (lt_of_not_ge (mem_filter.mp hi).2).le
    _ ≤ ∑ i ∈ range m, v i := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := hs m
  have hb : 2*bad.card ≤ m := by
    by_contra! hh
    have h1 := Nat.mul_le_mul_right X hh.le
    have h2 := Nat.mul_le_mul_left m hm
    dsimp only [Q] at h2
    nlinarith [Nat.mul_le_mul_left m (show 1 ≤ m by omega)]
  refine ⟨good, fun _ _ => Set.mem_univ _, ?_, fun _ hi => (mem_filter.mp hi).2⟩
  nlinarith [Nat.mul_le_mul_right Q hb, Nat.mul_le_mul_right Q (show 1 ≤ m by omega),
    Nat.mul_le_mul_right Q hc.le]

private theorem diff_progression (a : ℕ → ℕ) (ha : StrictMono a)
    (B D : ℕ) (hb : ∀ n, a n ≤ B*n^2+D) :
    Progression (fun i => a (4*i+3) - a (4*i+1)) := by
  apply diff_density _ (fun i => Nat.sub_pos_of_lt (ha (by omega))) (16*B) D
  intro m
  have hsum : ∑ i ∈ range m, (a (4*i+3) - a (4*i+1)) ≤ a (4*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hl := ha (show 4*m < 4*m+1 by omega)
      have hu := ha (show 4*m+3 < 4*(m+1) by omega)
      have := ha (show 4*m < 4*(m+1) by omega)
      omega
  exact hsum.trans ((hb _).trans (by nlinarith))

private def evens : Set ℕ := {i | i % 2 = 0}

private theorem even_step (a : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ pref evens (2*(m+1)), a i) =
      a (2*m) + ∑ i ∈ pref evens (2*m), a i := by
  have h : pref evens (2*(m+1)) = insert (2*m) (pref evens (2*m)) := by
    ext i
    simp only [mem_pref, evens, Set.mem_ofPred_eq, mem_insert]
    omega
  rw [h, sum_insert (by simp)]

theorem sparse_pairs (a : ℕ → ℕ) (ha : StrictMono a)
    (B D : ℕ) (hb : ∀ n, a n ≤ B*n^2+D)
    (N : ℕ) (hlarge : ∀ n ≥ N, 16*B*n ≤ a n) : HasPairs a := by
  refine ⟨fun i => 4*i+1, fun i => 4*i+3, evens,
    fun i j e => by dsimp at e; omega, fun i j e => by dsimp at e; omega, fun i j => by dsimp; omega,
    fun i => ?_, fun i => ?_, fun i => ha (by dsimp; omega), ?_, ?_, diff_progression a ha B D hb⟩
  · change ¬ (4*i+1)%2 = 0
    omega
  · change ¬ (4*i+3)%2 = 0
    omega
  · refine (Set.infinite_range_of_injective (f := fun i : ℕ => 2*i)
        (by intro i j e; dsimp at e; omega)).mono ?_
    rintro _ ⟨i, rfl⟩
    change (2*i)%2 = 0
    omega
  · let T := 4*B*(N+1)^2
    have hsum (m : ℕ) : 4*B*m^2 ≤ (∑ i ∈ pref evens (2*m), a i) + T := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [even_step]
        by_cases hm : N+1 ≤ m
        · nlinarith [hlarge (2*m) (by omega), Nat.mul_le_mul_left B (show 1 ≤ m by omega)]
        · have : 4*B*(m+1)^2 ≤ T := by unfold T; gcongr; omega
          omega
    refine ⟨T+D, fun n hn => ?_⟩
    change n%2 = 0 at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
    nlinarith [hsum m, hb (2*m)]

end JSP286
