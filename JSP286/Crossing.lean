module

public import JSP286.Base

@[expose] public section

/-!
# Repeated crossings of a linear bound

At the first return to the region below a line, use the last two ranks as
a pair. The preceding rank alone covers all three terms of the comparison
sequence. This local estimate replaces geometric thinning in Lemma 4.
-/

namespace JSP286
open Finset SmallDensity

private theorem crossing_blocks (a : ℕ → ℕ) (ha : StrictMono a) (K : ℕ)
    (hbig : ∀ N : ℕ, ∃ n ≥ N, 2*K*n < a n)
    (hsmall : ∀ N : ℕ, ∃ n ≥ N, a n ≤ K*n) (N : ℕ) :
    ∃ r > N + 2, K*r < a r ∧ K*(r+1) < a (r+1) ∧ a (r+2) ≤ K*(r+2) := by
  obtain ⟨h, hh, hb⟩ := hbig (N + 4)
  have ex := hsmall (h + 1)
  let j := Nat.find ex
  have hj : h + 1 ≤ j ∧ a j ≤ K*j := Nat.find_spec ex
  have h2 : 2*h < j := by
    by_contra! he
    have hm := ha.monotone (show h ≤ j by omega)
    have hu := Nat.mul_le_mul_left K he
    rw [show K * (2*h) = 2*K*h by ring] at hu
    omega
  have before : ∀ i, h < i → i < j → K*i < a i := by
    intro i hi hij
    exact lt_of_not_ge fun hle => Nat.find_min ex hij ⟨hi, hle⟩
  refine ⟨j - 2, by omega, before _ (by omega) (by omega),
    before _ (by omega) (by omega), ?_⟩
  rw [show j - 2 + 2 = j by omega]
  exact hj.2

private theorem kept_step (R : Set ℕ) (a : ℕ → ℕ) {m n : ℕ} (hm : m ∈ R)
    (hmn : m < n) :
    (∑ i ∈ pref R m, a i) + a m ≤ ∑ i ∈ pref R n, a i := by
  have hsub : insert m (pref R m) ⊆ pref R n := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_pref.mpr ⟨hmn,hm⟩
    · obtain ⟨hlt, hmem⟩ := mem_pref.mp hi
      exact mem_pref.mpr ⟨hlt.trans hmn, hmem⟩
  have hi : (∑ i ∈ insert m (pref R m), a i) ≤ ∑ i ∈ pref R n, a i :=
    sum_le_sum_of_subset hsub
  rw [sum_insert (by simp), add_comm] at hi
  exact hi

/-- Each discarded rank is the second or third rank of a triple whose
first rank is retained and covers the entire triple. -/
private theorem kept_sum (R : Set ℕ) (a f : ℕ → ℕ) (N : ℕ)
    (hlo : ∀ n ≥ N, f n ≤ a n)
    (hcover : ∀ n ∉ R, ∃ m ∈ R, m < n ∧ n ≤ m + 2 ∧
      f m + f (m + 1) + f (m + 2) ≤ a m) (n : ℕ) :
    (∑ i ∈ range n, f i) ≤
      (∑ i ∈ pref R n, a i) + ∑ i ∈ range N, f i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hN : n ≤ N
    · exact le_trans (sum_le_sum_of_subset (range_mono hN)) (Nat.le_add_left ..)
    cases n with
    | zero => omega
    | succ n =>
      by_cases hn : n ∈ R
      · have h₁ := ih n (by omega)
        have h₂ := kept_step R a hn (show n < n + 1 by omega)
        have h₃ := hlo n (by omega)
        rw [sum_range_succ]
        omega
      · obtain ⟨m, hm, hmn, hn', hcost⟩ := hcover n hn
        have h₁ := ih m (by omega)
        have h₂ := kept_step R a hm (show m < n + 1 by omega)
        have h₃ : (∑ i ∈ range (n+1), f i) ≤
            ∑ i ∈ range (m+3), f i :=
          sum_le_sum_of_subset (range_mono (by omega))
        refine h₃.trans ?_
        rw [sum_range_succ, sum_range_succ, sum_range_succ]
        omega

private theorem crossing_triple (a f : ℕ → ℕ) (ha : StrictMono a) (K : ℕ)
    (htrip : ∀ m ≥ 3, f m + f (m + 1) + f (m + 2) ≤ K*m)
    (hlo : ∃ N, ∀ n ≥ N, f n ≤ a n)
    (hhi : ∃ C : ℕ, ∀ n : ℕ, a n ≤ (∑ i ∈ range n, f i) + C)
    (hbig : ∀ N : ℕ, ∃ n ≥ N, 2*K*n < a n)
    (hsmall : ∀ N : ℕ, ∃ n ≥ N, a n ≤ K*n) : HasPairs a := by
  choose nextBlock hf hs using crossing_blocks a ha K hbig hsmall
  let r : ℕ → ℕ := Nat.rec (nextBlock 0) (fun _ x => nextBlock x)
  have hstep (i : ℕ) : r i + 2 < r (i+1) := hf (r i)
  have hmono : StrictMono r := strictMono_nat_of_lt_succ fun i => by
    have := hstep i
    omega
  have sep (i j : ℕ) (h : i < j) : r i + 2 < r j :=
    lt_of_lt_of_le (hstep i) (hmono.monotone h)
  have disj (i j u v : ℕ) (hu : u < v) (hv : v ≤ 2) : r i + u ≠ r j + v := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := sep i j hij
      omega
    · omega
    · have := sep j i hij
      omega
  have good (i : ℕ) : K*r i < a (r i) ∧ K*(r i+1) < a (r i+1) ∧
      a (r i+2) ≤ K*(r i+2) := by
    cases i with
    | zero => exact hs 0
    | succ i => exact hs (r i)
  let R : Set ℕ := {m | ¬ ∃ i, m = r i + 1 ∨ m = r i + 2}
  have kept (i : ℕ) : r i ∈ R := by
    rintro ⟨j, hj | hj⟩
    · exact disj i j 0 1 (by decide) (by decide) hj
    · exact disj i j 0 2 (by decide) (by decide) hj
  have hcover : ∀ n ∉ R, ∃ m ∈ R, m < n ∧ n ≤ m + 2 ∧
      f m + f (m + 1) + f (m + 2) ≤ a m := by
    intro n hn
    obtain ⟨i, hi⟩ := not_not.mp (show ¬ ¬ ∃ i, n = r i + 1 ∨ n = r i + 2 from hn)
    refine ⟨r i, kept i, by omega, by omega, ?_⟩
    have hri : 3 ≤ r i := le_trans (show 3 ≤ r 0 from hf 0) (hmono.monotone (Nat.zero_le i))
    exact le_trans (htrip _ hri) (good i).1.le
  refine ⟨(fun i => r i + 1), (fun i => r i + 2), R,
    fun _ _ h => hmono.injective (Nat.add_right_cancel h),
    fun _ _ h => hmono.injective (Nat.add_right_cancel h),
    fun i j => disj i j 1 2 (by decide) (by decide),
    fun i h => h ⟨i, Or.inl rfl⟩, fun i h => h ⟨i, Or.inr rfl⟩,
    fun i => ha (Nat.lt_succ_self _), ?_, ?_, ?_⟩
  · apply (Set.infinite_range_of_injective hmono.injective).mono
    rintro _ ⟨i, rfl⟩
    exact kept i
  · obtain ⟨N, hN⟩ := hlo
    obtain ⟨C, hC⟩ := hhi
    refine ⟨(∑ i ∈ range N, f i) + C, fun n _ => ?_⟩
    have := kept_sum R a f N hN hcover n
    have := hC n
    omega
  · apply progression_of_dense _ 1 (by decide)
    · intro i
      exact Nat.sub_pos_of_lt (ha (Nat.lt_succ_self _))
    · refine ⟨K, fun X hX => ⟨range X, fun _ _ => Set.mem_univ _, by simp, ?_⟩⟩
      intro i _
      obtain ⟨_, h₁, h₂⟩ := good i
      rw [show K*(r i+2) = K*(r i+1)+K by ring] at h₂
      dsimp
      omega

/-- A comparison sequence of at most linear growth can be retained in the
prefix estimates by taking blocks at sufficiently steep crossings. -/
theorem crossing_general (a f : ℕ → ℕ) (ha : StrictMono a) (H K : ℕ) (hk : 6*H+4 < K)
    (hf : ∀ i, f i ≤ H*(i+1))
    (hlo : ∃ N, ∀ n ≥ N, f n ≤ a n)
    (hhi : ∃ C : ℕ, ∀ n : ℕ, a n ≤ (∑ i ∈ range n, f i) + C)
    (hbig : ∀ N : ℕ, ∃ n ≥ N, 2*K*n < a n)
    (hsmall : ∀ N : ℕ, ∃ n ≥ N, a n ≤ K*n) : HasPairs a := by
  refine crossing_triple a f ha K ?_ hlo hhi hbig hsmall
  intro m hm
  calc
    _ ≤ H * (m + 1) + H * (m + 1 + 1) + H * (m + 2 + 1) :=
      Nat.add_le_add (Nat.add_le_add (hf m) (hf _)) (hf _)
    _ = H * (3*m + 6) := by ring
    _ ≤ H * (6*m) := Nat.mul_le_mul_left H (by omega)
    _ = 6*H*m := by ring
    _ ≤ K*m := Nat.mul_le_mul_right m (by omega)

/-- Specialization to the comparison n + H used for bounded loss. -/
theorem crossing (a : ℕ → ℕ) (ha : StrictMono a) (H K : ℕ) (hk : 2*H+4 < K)
    (hlo : ∃ N, ∀ n ≥ N, n + H ≤ a n)
    (hhi : ∃ C : ℕ, ∀ n : ℕ, a n ≤ (∑ i ∈ range n, (i + H)) + C)
    (hbig : ∀ N : ℕ, ∃ n ≥ N, 2*K*n < a n)
    (hsmall : ∀ N : ℕ, ∃ n ≥ N, a n ≤ K*n) : HasPairs a := by
  refine crossing_triple a (fun i => i + H) ha K ?_ hlo hhi hbig hsmall
  intro m hm
  have hmul := Nat.mul_le_mul (show 2*H + 2 ≤ K - 3 by omega) hm
  rw [Nat.sub_mul, Nat.mul_comm (2*H+2) 3] at hmul
  omega

end JSP286
