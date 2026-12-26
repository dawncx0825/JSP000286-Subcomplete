import JSP286.Positive
import JSP286.Compare
import JSP286.Normalize
import JSP286.Jump

/-!
# Sharp enumeration criterion (Theorem 1)

Ranks are zero-based, so f n and g n bound the same term a n, and
the sum over range n stops just before that term. At rank zero the
denominator in the linear test is one. Replacing n by n+1 does not
affect boundedness above of the ratio for positive ranks.
-/

namespace JSP286
open Filter

/-- The failed test produces arbitrarily long permanent gaps. -/
theorem criterion_gaps (f : ℕ → ℤ) (g : ℕ → ℝ) (hf : StrictMono f)
    (hfO : ∃ H : ℕ, ∀ n : ℕ, f n ≤ (H : ℤ) * ((n : ℤ) + 1))
    (hg : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ g n ∧ g n + 1 ≤ g (n + 1))
    (hfail : ¬ Test f g) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧
      (∀ᶠ n : ℕ in atTop, f n ≤ (a n : ℤ) ∧ (a n : ℝ) ≤ g n) ∧
      (∀ L B : ℕ, ∃ m ≥ B, ∀ x : ℕ, m < x → x ≤ m + L →
        x ∉ subsetSums (Set.range a)) := by
  obtain ⟨F,G,hF,hF0,hFO,hG,hno⟩ := normalize_failure f g hf hfO hg hfail
  obtain ⟨a,ha,hp,hb,hgaps⟩ := jump F G hF hF0 hFO
    (hG.mono fun _ h => ⟨h.1,h.2.1⟩) hno
  refine ⟨a,ha,hp,?_,hgaps⟩
  filter_upwards [hb,hG] with n hn hm
  exact ⟨hm.2.2.1.trans (Int.ofNat_le.mpr hn.1), (Nat.cast_le.mpr hn.2).trans hm.2.2.2⟩

/-- Theorem 1. The biconditional concerns the universal assertion over all
admissible enumerations, not the subcompleteness of any one enumeration. -/
theorem criterion (f : ℕ → ℤ) (g : ℕ → ℝ) (hf : StrictMono f)
    (hfO : ∃ H : ℕ, ∀ n : ℕ, f n ≤ (H : ℤ) * ((n : ℤ) + 1))
    (hg : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ g n ∧ g n + 1 ≤ g (n + 1)) :
    (∀ a : ℕ → ℕ, StrictMono a → 0 < a 0 →
      (∀ᶠ n : ℕ in atTop, f n ≤ (a n : ℤ) ∧ (a n : ℝ) ≤ g n) →
        IsSubcomplete (Set.range a)) ↔ Test f g := by
  constructor
  · intro hall
    by_contra hfail
    obtain ⟨a,ha,hp,hb,hgaps⟩ := criterion_gaps f g hf hfO hg hfail
    exact not_subcomplete_of_gaps hgaps (hall a ha hp hb)
  · intro ht a ha hp hb
    rcases growth_split a ha hp with done | grow
    · exact done
    obtain ⟨u,H,C,hu,hlo,hhi⟩ := comparison a ha f g hfO grow hb ht
    exact majorant a u ha hp H C hu hlo hhi

end JSP286
