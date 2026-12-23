/-
The same two graphs have a first disagreement for every positive excess.
At that first order only the pairs of disjoint sets are lost.
-/
import FracDenom.Reach
import FracDenom.DelayedOrder

open Finset SimpleGraph
namespace FracDenom
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {G J : SimpleGraph V} {a b p q : V} {s k z d : ℕ}

noncomputable def spanAt (G : SimpleGraph V) (a b : V) (d : ℕ) :=
  reach (G ⊔ edge a b) 3 d

lemma Synchrony.positive_base (h : Synchrony G a b) :
    ((3:ℕ) : ℝ) < fracChromaticNumber (G ⊔ edge a b) := by simpa using h.positive

/-- A disjoint prefix gives a whole interval of intersections.
No monotonicity in the order of a coloring is assumed. -/
theorem Synchrony.fill (h : Synchrony G a b) (hz : z ≤ s)
    (he : s-z ≤ spanAt G a b d) : pairCount G a b s (3*s+d) z := by
  have hr := (pairCount.join_iff h.distinct).mpr (reach.all h.positive_base d (s-z) he)
  have ha := hr.add ((h.tight z z).mpr rfl)
  rw [Nat.sub_add_cancel hz,zero_add,show 3*(s-z)+d+3*z = 3*s+d by omega] at ha
  exact ha

theorem Synchrony.first_gap (h : Synchrony G a b)
    (hs : s ≤ spanAt G a b d + 1) (hz : z ≤ s) :
    pairCount G a b s (3*s+d) z ↔ s ≤ spanAt G a b d ∨ 0 < z := by
  refine ⟨fun g => ?_,fun _ => h.fill hz (by omega)⟩
  by_contra! hw
  have he : s = spanAt G a b d + 1 := by omega
  have hz' : z = 0 := by omega
  subst s z
  exact reach.fails h.positive_base d ((pairCount.join_iff h.distinct).mp g)

namespace DelayedEdge
variable (h : DelayedEdge G J a b p q k)
include h

theorem one : spanAt J a b 1 = k-1 := by
  have ha : k-1 ≤ spanAt J a b 1 := by
    apply (reach.iff h.new.positive_base).mpr
    intro t ht
    by_cases hp : 0 < t
    · exact (pairCount.join_iff h.new.distinct).mp (h.first.before _ hp (by omega))
    · rw [show t = 0 by omega]; exact HasFold.zero _ _
  have hb : ¬ k ≤ spanAt J a b 1 :=
    fun he => h.first.fails ((pairCount.join_iff h.new.distinct).mpr
      (reach.all h.new.positive_base 1 _ he))
  omega

theorem lengths (d : ℕ) : d * (k-1) ≤ spanAt J a b d ∧
    spanAt J a b d + d ≤ spanAt G a b d := by
  have hl : d * (k-1) ≤ spanAt J a b d := by
    rw [← h.one]; exact reach.lower h.new.positive_base d
  refine ⟨hl,(reach.iff h.old.positive_base).mpr ?_⟩
  intro t ht
  by_cases hd : d ≤ t
  · have e := h.advance (t-d) d (reach.all h.new.positive_base d _
      (show t-d ≤ spanAt J a b d by omega))
    rwa [Nat.sub_add_cancel hd] at e
  · have hle := (Nat.le_mul_of_pos_right d (show 0 < k-1 by have := h.first.starts; omega)).trans hl
    obtain ⟨A,j,hn,⟨f⟩⟩ := reach.all h.new.positive_base d t
      (show t ≤ spanAt J a b d by omega)
    exact ⟨A,j,hn,⟨f.pull id (fun _ _ e => (sup_le_sup_right h.mono (edge a b)) e)⟩⟩

theorem successive [Fintype Ω] [DecidableEq Ω] (hd : 0 < d)
    (hs : s ≤ spanAt J a b d + 1) (hn : Fintype.card Ω = 3*s+d)
    {A B : Finset Ω} (ha : A.card = s) (hb : B.card = s) :
    PairSets G a b s A B ∧ (PairSets J a b s A B ↔
      ¬ (s = spanAt J a b d + 1 ∧ Disjoint A B)) := by
  have hl := (h.lengths d).2
  have hz : (A ∩ B).card ≤ s := (card_le_card inter_subset_left).trans_eq ha
  rw [PairSets.iff ha hb,PairSets.iff ha hb,hn,h.new.first_gap hs hz,
    Finset.disjoint_iff_inter_eq_empty,← Finset.card_eq_zero]
  exact ⟨h.old.fill hz (by omega),by omega⟩

theorem successive_prices (hd : 0 < d) :
    let r := spanAt J a b d + 1
    HasFold (G ⊔ edge a b) r (3*r+d) ∧ LeastFold (J ⊔ edge a b) r (3*r+d+1) := by
  have hs := h.first.starts
  have hl := (h.lengths d).2
  exact ⟨reach.all h.old.positive_base d _ (show spanAt J a b d + 1 ≤ spanAt G a b d by omega),
    reach.next h.new.positive_base ((h.prices.1 1 (by decide) hs).2.1) d⟩

end DelayedEdge
end FracDenom
