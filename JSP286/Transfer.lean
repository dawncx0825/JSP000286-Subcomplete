module

public import JSP286.Base

@[expose] public section

/-!
# From paired differences to one infinite progression

Lemma 3 of the accompanying paper. We use Folkman's pairing argument in
the form of Guo, *Subcompleteness under subexponential perturbations*,
Lemmas 2.1 and 2.3. The finite representatives below let us correct
residues without any assumption on which classes occur in the reserve.
-/

namespace JSP286

open Finset SmallDensity

/-- An interval of width G above each prefix subset sum covers all targets
from zero through the prefix sum plus G. -/
private theorem cover_prefix (a : ℕ → ℕ) (R : Set ℕ) (G : ℕ)
    (gap : ∀ n ∈ R, a n ≤ (∑ i ∈ pref R n, a i) + G) (n t : ℕ)
    (ht : t ≤ (∑ i ∈ pref R n, a i) + G) :
    ∃ U ⊆ pref R n, (∑ i ∈ U, a i) ≤ t ∧ t ≤ (∑ i ∈ U, a i) + G := by
  induction n generalizing t with
  | zero =>
    have h : pref R 0 = ∅ := by ext i; simp
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    rwa [h] at ht
  | succ n ih =>
    by_cases hn : n ∈ R
    · have hs : pref R (n+1) = insert n (pref R n) := by
        ext i
        simp only [mem_pref, mem_insert]
        by_cases hi : i = n
        · subst i; simp [hn]
        · simp [hi, show i < n + 1 ↔ i < n by omega]
      have fresh : n ∉ pref R n := by simp
      rw [hs, sum_insert fresh] at ht
      rw [hs]
      by_cases small : t < a n
      · obtain ⟨U, hu, hlo, hhi⟩ := ih t (small.le.trans (gap n hn))
        exact ⟨U, hu.trans (subset_insert _ _), hlo, hhi⟩
      · obtain ⟨U, hu, hlo, hhi⟩ := ih (t - a n) (by omega)
        refine ⟨insert n U, insert_subset_insert _ hu, ?_⟩
        rw [sum_insert (fun h => fresh (hu h))]
        omega
    · have hs : pref R (n+1) = pref R n := by
        ext i
        simp only [mem_pref]
        by_cases hi : i = n
        · subst i; simp [hn]
        · rw [show i < n + 1 ↔ i < n by omega]
      rw [hs] at ht ⊢
      exact ih t ht

/-- There is a finite pool of indices representing every residue that
can be attained by a finite sum of reserve terms. -/
private theorem residue_pool (a : ℕ → ℕ) (R : Set ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ P : Finset ℕ, (∀ i ∈ P, i ∈ R) ∧
      ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ R) →
        ∃ W ⊆ P, (∑ i ∈ W, a i) % d = (∑ i ∈ S, a i) % d := by
  classical
  have pick (r : ℕ) : ∃ W : Finset ℕ, (∀ i ∈ W, i ∈ R) ∧
      ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ R) →
        (∑ i ∈ S, a i) % d = r → (∑ i ∈ W, a i) % d = r := by
    by_cases h : ∃ V : Finset ℕ, (∀ i ∈ V, i ∈ R) ∧ (∑ i ∈ V, a i) % d = r
    · obtain ⟨V, hv, eq⟩ := h
      exact ⟨V, hv, fun _ _ _ => eq⟩
    · exact ⟨∅, by simp, fun S hs he => (h ⟨S, hs, he⟩).elim⟩
  choose W hW using pick
  refine ⟨(range d).biUnion W, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, _, h⟩ := mem_biUnion.mp hi
    exact (hW r).1 i h
  · intro S hs
    let r := (∑ i ∈ S, a i) % d
    refine ⟨W r, ?_, (hW r).2 S hs rfl⟩
    intro i hi
    exact mem_biUnion.mpr ⟨r, mem_range.mpr (Nat.mod_lt _ hd), hi⟩

/-- For a sum outside the pool, represent its negative residue in the pool.
Induction uses a new representative at each step, so the same outside sum
can be used to move between residues without repeating an index in any sum. -/
private theorem cancel_residue (a : ℕ → ℕ) (R : Set ℕ) (d : ℕ) (hd : 0 < d)
    (P Y : Finset ℕ) (hp : ∀ i ∈ P, i ∈ R) (hy : ∀ i ∈ Y, i ∈ R)
    (hdis : Disjoint P Y)
    (reps : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ R) →
        ∃ W ⊆ P, (∑ i ∈ W, a i) % d = (∑ i ∈ S, a i) % d) :
    ∃ W ⊆ P, d ∣ ((∑ i ∈ W, a i) + ∑ i ∈ Y, a i) := by
  let y := ∑ i ∈ Y, a i
  have mul (m : ℕ) : ∃ W ⊆ P, (∑ i ∈ W, a i) % d = (m * y) % d := by
    induction m with
    | zero => exact ⟨∅, empty_subset _, by simp⟩
    | succ m ih =>
      obtain ⟨W, hw, eq⟩ := ih
      obtain ⟨V, hv, e⟩ := reps (W ∪ Y) (by
        intro i hi
        exact (mem_union.mp hi).elim (fun h => hp i (hw h)) (hy i))
      refine ⟨V, hv, e.trans ?_⟩
      rw [sum_union (hdis.mono_left hw), Nat.succ_mul, Nat.add_mod, eq,
        ← Nat.add_mod]
  obtain ⟨W, hw, eq⟩ := mul (d-1)
  refine ⟨W, hw, Nat.dvd_of_mod_eq_zero ?_⟩
  change ((∑ i ∈ W, a i) + y) % d = 0
  rw [Nat.add_mod, eq, ← Nat.add_mod, ← Nat.succ_mul,
    show (d-1).succ = d by omega, Nat.mul_mod_right]

/-- Subset sums divisible by d meet a fixed-width neighborhood of every
target. The chosen set of indices is entirely in the reserve. -/
private theorem multiples_near (a : ℕ → ℕ) (R : Set ℕ) (d : ℕ) (hd : 0 < d)
    (hub : ∀ t : ℕ, ∃ n : ℕ, t ≤ ∑ i ∈ pref R n, a i)
    (hgap : ∃ G : ℕ, ∀ n ∈ R, a n ≤ (∑ i ∈ pref R n, a i) + G) :
    ∃ B : ℕ, ∀ t : ℕ, ∃ U : Finset ℕ, (∀ i ∈ U, i ∈ R) ∧
      d ∣ (∑ i ∈ U, a i) ∧ (∑ i ∈ U, a i) ≤ t + B ∧ t ≤ (∑ i ∈ U, a i) + B := by
  obtain ⟨G, gap⟩ := hgap
  obtain ⟨P, hp, reps⟩ := residue_pool a R d hd
  refine ⟨G + ∑ i ∈ P, a i, ?_⟩
  intro t
  obtain ⟨n, hn⟩ := hub t
  obtain ⟨S, hs, hlo, hhi⟩ := cover_prefix a R G gap n t (by omega)
  let Y := S \ P
  have sub : Y ⊆ S := sdiff_subset
  have hy : ∀ i ∈ Y, i ∈ R := by
    intro i hi
    have h := hs (sub hi)
    simp only [mem_pref] at h
    exact h.2
  have dis : Disjoint P Y := sdiff_disjoint.symm
  obtain ⟨W, hw, hdiv⟩ := cancel_residue a R d hd P Y hp hy dis reps
  have lower : (∑ i ∈ S, a i) ≤ (∑ i ∈ P, a i) + ∑ i ∈ Y, a i := by
    rw [← sum_union dis]
    apply sum_le_sum_of_subset
    intro i hi
    by_cases hi' : i ∈ P
    · exact mem_union_left _ hi'
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi, hi'⟩)
  have wy : (∑ i ∈ W, a i) ≤ ∑ i ∈ P, a i := sum_le_sum_of_subset hw
  have ys : (∑ i ∈ Y, a i) ≤ ∑ i ∈ S, a i := sum_le_sum_of_subset sub
  refine ⟨W ∪ Y, ?_, ?_⟩
  · intro i hi
    exact (mem_union.mp hi).elim (fun h => hp i (hw h)) (hy i)
  · rw [sum_union (dis.mono_left hw)]
    exact ⟨hdiv, by omega, by omega⟩

/-- Lift a finite part of a progression of difference sums using a common
translation. Each pair contributes exactly one of its two endpoints. -/
private theorem lift_pairs (a p q : ℕ → ℕ) (R : Set ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (hpr : ∀ i, p i ∉ R) (hqr : ∀ i, q i ∉ R)
    (hl : ∀ i, a (p i) < a (q i)) (b d L : ℕ)
    (rep : ∀ k ≤ L, ∃ T : Finset ℕ, (∑ i ∈ T, (a (q i) - a (p i))) = b + k * d) :
    ∃ u : ℕ, ∀ k ≤ L, ∃ V : Finset ℕ, (∀ i ∈ V, i ∉ R) ∧
      (∑ i ∈ V, a i) = u + k * d := by
  have pick (k : ℕ) : ∃ T : Finset ℕ, k ≤ L →
      (∑ i ∈ T, (a (q i) - a (p i))) = b + k * d := by
    by_cases hk : k ≤ L
    · obtain ⟨T, hT⟩ := rep k hk
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => (hk h).elim⟩
  choose T hT using pick
  let J := (range (L+1)).biUnion T
  refine ⟨(∑ i ∈ J, a (p i)) + b, ?_⟩
  intro k hk
  have sub : T k ⊆ J :=
    fun _ hi => mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), hi⟩
  have dis : Disjoint ((J \ T k).image p) ((T k).image q) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x, _, hx⟩ := mem_image.mp hi
    obtain ⟨y, _, hy⟩ := mem_image.mp hj
    exact hpq x y (hx.trans hy.symm)
  refine ⟨(J \ T k).image p ∪ (T k).image q, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hi
      exact hpr x
    · obtain ⟨y, _, rfl⟩ := mem_image.mp hi
      exact hqr y
  · have switch : (∑ i ∈ T k, a (q i)) =
        (∑ i ∈ T k, a (p i)) + (b + k * d) := by
      rw [← hT k hk, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (hl i).le).symm
    rw [sum_union dis, sum_image hp.injOn, sum_image hq.injOn, switch,
      ← add_assoc, sum_sdiff sub]
    omega

/-- Lemma 3. Arbitrarily long difference segments of the same step d
yield one infinite progression with that very step. -/
theorem transfer_segments (a p q : ℕ → ℕ) (R : Set ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (hpr : ∀ i, p i ∉ R) (hqr : ∀ i, q i ∉ R)
    (hl : ∀ i, a (p i) < a (q i))
    (hub : ∀ t : ℕ, ∃ n : ℕ, t ≤ ∑ i ∈ pref R n, a i)
    (hgap : ∃ G : ℕ, ∀ n ∈ R, a n ≤ (∑ i ∈ pref R n, a i) + G)
    (d : ℕ) (hd : 0 < d)
    (hdiff : ∀ L : ℕ, ∃ b : ℕ, ∀ k ≤ L, ∃ T : Finset ℕ,
      (∑ i ∈ T, (a (q i) - a (p i))) = b + k * d) :
    ∃ u : ℕ, ∀ k : ℕ, ∃ V : Finset ℕ, (∑ i ∈ V, a i) = u + k * d := by
  obtain ⟨B, near⟩ := multiples_near a R d hd hub hgap
  -- A single segment suffices for all k. Rounding its target by B steps
  -- in either direction uses at most 2B steps of this segment.
  obtain ⟨b, rep⟩ := hdiff (2*B)
  obtain ⟨u, seg⟩ := lift_pairs a p q R hp hq hpq hpr hqr hl b d (2*B) rep
  refine ⟨u + B * d, ?_⟩
  intro k
  obtain ⟨U, hu, ⟨r, he⟩, hlo, hhi⟩ := near (k * d)
  rw [Nat.mul_comm d r] at he
  have hB := Nat.le_mul_of_pos_right B hd
  have le : r ≤ k + B := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.add_mul]
    omega
  have ge : k ≤ r + B := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.add_mul]
    omega
  obtain ⟨V, hv, hsum⟩ := seg (k + B - r) (by omega)
  have dis : Disjoint V U := disjoint_left.mpr fun i hi hj => hv i hi (hu i hj)
  refine ⟨V ∪ U, ?_⟩
  rw [sum_union dis, hsum, he, add_assoc, ← Nat.add_mul, Nat.sub_add_cancel le,
    Nat.add_mul]
  omega

/-- Transfer a progression of sums of indexed differences to a fixed infinite
progression of sums of distinct indices of the original sequence. -/
theorem transfer (a p q : ℕ → ℕ) (R : Set ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (hpr : ∀ i, p i ∉ R) (hqr : ∀ i, q i ∉ R)
    (hl : ∀ i, a (p i) < a (q i))
    (hub : ∀ t : ℕ, ∃ n : ℕ, t ≤ ∑ i ∈ pref R n, a i)
    (hgap : ∃ G : ℕ, ∀ n ∈ R, a n ≤ (∑ i ∈ pref R n, a i) + G)
    (hdiff : SmallDensity.Progression (fun i => a (q i) - a (p i))) :
    SmallDensity.Progression a := by
  obtain ⟨b, d, hd, rep⟩ := hdiff
  obtain ⟨u, hu⟩ := transfer_segments a p q R hp hq hpq hpr hqr hl hub hgap d hd
    (fun _ => ⟨b, fun k _ => rep k⟩)
  exact ⟨u, d, hd, hu⟩

end JSP286
