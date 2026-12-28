module

public import JSP286.Crossing
public import JSP286.Sparse
public import JSP286.Transfer
public import JSP286.Defs

@[expose] public section

/-!
# From a comparison sequence to subcompleteness

Ranks start at zero. A prefix of length n ends just before a n. The
progression supplied by the labelled theorem becomes a progression of
set sums because the increasing enumeration is injective.
-/

namespace JSP286
open Finset SmallDensity

theorem progression_range {a : ℕ → ℕ} (ha : StrictMono a)
    (h : Progression a) : IsSubcomplete (Set.range a) := by
  obtain ⟨b, d, hd, hs⟩ := h
  refine ⟨b, d, hd, fun k => ?_⟩
  obtain ⟨s, eq⟩ := hs k
  refine ⟨s.image a, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact ⟨i, rfl⟩
  · rw [sum_image ha.injective.injOn, eq]

private theorem of_pairs {a : ℕ → ℕ} (ha : StrictMono a) (h : HasPairs a) :
    Progression a := by
  obtain ⟨p,q,R,hp,hq,hpq,hpr,hqr,hl,hr,hgap,hdiff⟩ := h
  apply transfer a p q R hp hq hpq hpr hqr hl _ hgap hdiff
  intro t
  obtain ⟨j, hj, ht⟩ := hr.exists_gt t
  refine ⟨j+1, ht.le.trans (ha.le_apply.trans ?_)⟩
  exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_pref.mpr ⟨by omega, hj⟩)

/-- Lemma 4 for natural comparison sequences. Initial exceptions are allowed
in the lower bound, and absorbed into a constant in the upper bound. -/
theorem majorant (a f : ℕ → ℕ) (ha : StrictMono a) (hp : 0 < a 0)
    (H C : ℕ) (hf : ∀ i, f i ≤ H*(i+1))
    (hlo : ∃ N, ∀ n ≥ N, f n ≤ a n)
    (hhi : ∀ n, a n ≤ (∑ i ∈ range n, f i) + C) :
    IsSubcomplete (Set.range a) := by
  apply progression_range ha
  let K := 16*H+5
  by_cases hbig : ∀ N : ℕ, ∃ n ≥ N, 2*K*n < a n
  · apply of_pairs ha
    by_cases hsmall : ∀ N : ℕ, ∃ n ≥ N, a n ≤ K*n
    · exact crossing_general a f ha H K (by unfold K; omega) hf hlo ⟨C,hhi⟩ hbig hsmall
    push Not at hsmall
    obtain ⟨N, hN⟩ := hsmall
    refine sparse_pairs a ha H C ?_ N ?_
    · intro n
      have hs : (∑ i ∈ range n, f i) ≤ ∑ _i ∈ range n, H*n := by
        exact sum_le_sum fun i hi => (hf i).trans (Nat.mul_le_mul_left H (mem_range.mp hi))
      rw [sum_const, card_range, smul_eq_mul, show n * (H*n) = H*n^2 by ring] at hs
      exact (hhi n).trans (Nat.add_le_add_right hs _)
    · intro n hn
      exact (Nat.mul_le_mul_right n (show 16*H ≤ K by unfold K; omega)).trans (hN n hn).le
  · push Not at hbig
    obtain ⟨N, hN⟩ := hbig
    refine labelled_linear a (fun i => hp.trans_le (ha.monotone (Nat.zero_le i))) (2*K) (a N) ?_
    intro n
    rcases le_total n N with hn | hn
    · exact (ha.monotone hn).trans (Nat.le_add_left ..)
    · exact (hN n hn).trans (Nat.le_add_right ..)

/-- If the excess over the rank does not diverge, it is bounded above:
strict increase makes this excess nondecreasing. -/
theorem growth_split (a : ℕ → ℕ) (ha : StrictMono a) (hp : 0 < a 0) :
    IsSubcomplete (Set.range a) ∨ (∀ D : ℕ, ∃ N, ∀ n ≥ N, n+D ≤ a n) := by
  by_cases hi : ∀ D : ℕ, ∃ n : ℕ, n+D ≤ a n
  · right
    intro D
    obtain ⟨N,hN⟩ := hi D
    refine ⟨N, ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hN
    | succ i _ ih =>
      have : a i < a (i+1) := ha (Nat.lt_succ_self i)
      omega
  · push Not at hi
    obtain ⟨D,hD⟩ := hi
    exact Or.inl (progression_range ha
      (labelled_linear a (fun i => hp.trans_le (ha.monotone (Nat.zero_le i))) 1 D
        (fun n => by simpa using (hD n).le)))

/-- Zero-indexed growth formulation of the bounded-loss result. -/
theorem quadratic (a : ℕ → ℕ) (ha : StrictMono a) (hp : 0 < a 0)
    (L N : ℕ) (h : ∀ n ≥ N, 2*a n ≤ (n+L)^2+2) :
    IsSubcomplete (Set.range a) := by
  rcases growth_split a ha hp with done | grow
  · exact done
  let H := L+1
  refine majorant a (fun i => i+H) ha hp (H+1) (a N + L^2 + 2)
    (fun i => by nlinarith) (grow H) ?_
  intro n
  by_cases hn : N ≤ n
  · have hs : 2*(∑ i ∈ range n, (i + H)) + n = n^2 + 2*n*H := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        nlinarith
    dsimp [H] at hs ⊢
    nlinarith [h n hn]
  · have := ha.monotone (show n ≤ N by omega)
    omega

end JSP286
