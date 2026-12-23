/-
After observing one pair, an unrestricted second pair is
enough to hide the loss. With just one open pair the lost
tests are precisely the disjoint named lists.
-/
import FracDenom.ParityPrices

open SimpleGraph Finset
namespace FracDenom.Parity
open Diagram

variable {V Ω : Type} {j s n z D g : ℕ} {G : SimpleGraph V} {e : Fin j → V × V}
    {S T : AddSubmonoid ℕ} {A : Finset (Fin j)} {k : Fin j}

theorem unit_flexible (k : Fin j) (hp : 0 < z) (hz : z ≤ s) :
    Flexible s (fun i => if i = k then z else 0) := by
  rcases hz.eq_or_lt with rfl|hh
  · have hu : (univ.filter fun i => (if i = k then z else 0) = z) = {k} := by
      ext i
      by_cases he : i = k <;> simp [he,hp.ne]
    exact Or.inr (by rw [hu]; simp)
  · exact Or.inl ⟨k,by simp [hp,hh]⟩

namespace Installed

variable [Fintype V] [DecidableEq V] (h : Installed S T D g G e)
include h

theorem pair (hk : k ∉ A) :
    pairCount (Diagram.select G e A) (e k).1 (e k).2 s n z ↔
    z ≤ s ∧ 3*s ≤ n ∧ (n = 3*s → s ∈ S ∧ (z = 0 → insert k A = univ → s ∈ T)) := by
  have extract (w) (hw : Shows (Diagram.select G e A) e s n w) (he : w k = z) :
      pairCount (Diagram.select G e A) (e k).1 (e k).2 s n z := by
    obtain ⟨Ω,i,d,f,hn,hf⟩ := hw
    exact ⟨Ω,i,d,f,hn,fun _ => (hf k).trans he⟩
  constructor
  · rintro ⟨Ω,i,d,f,hn,hf⟩
    let w (i) := f.joint (e i).1 (e i).2
    have he : w k = z := hf ()
    obtain ⟨hl,hb,hc,ht⟩ := h.answers.mp
      (show Shows (Diagram.select G e A) e s n w from ⟨Ω,i,d,f,hn,fun _ => rfl⟩)
    refine ⟨(hb k).trans' he.symm.le,hl,fun h₁ => ⟨(ht h₁).2.1,fun h₂ h₃ => ?_⟩⟩
    have hu : w = 0 := by
      funext a
      have ha : a ∈ insert k A := by simp [h₃]
      rcases mem_insert.mp ha with rfl|ha
      · exact he.trans h₂
      · exact hc _ ha
    exact zero_table (hu ▸ ht h₁)
  · rintro ⟨hz,hl,ht⟩
    let w (i) := if i = k then z else 0
    have hb (i) : w i ≤ s := by unfold w; split <;> omega
    have hc : closed A w := fun i hi => ite_eq_right (by rintro rfl; contradiction)
    have he : w k = z := ite_eq_left rfl
    by_cases hx : insert k A = univ
    · apply extract w _ he
      refine h.answers.mpr ⟨hl,hb,hc,fun hn => ⟨hb,(ht hn).1,?_⟩⟩
      by_cases hu : z = 0
      · exact Or.inl ((ht hn).2 hu hx)
      exact Or.inr (unit_flexible k (Nat.pos_of_ne_zero hu) hz)
    obtain ⟨i,hi⟩ : ∃ i, i ∉ insert k A := by
      by_contra! hu
      exact hx (eq_univ_of_forall hu)
    simp only [mem_insert,not_or] at hi
    obtain ⟨v,hv,h₁⟩ := (h.project hi.2 hb hc).mpr ⟨hl,fun hn => (ht hn).1⟩
    exact extract v hv ((h₁ k (Ne.symm hi.1)).trans he)

theorem named (hk : k ∉ A) [Fintype Ω] [DecidableEq Ω]
    {X Y : Finset Ω} (hx : X.card = s) (hy : Y.card = s) :
    PairSets (Diagram.select G e A) (e k).1 (e k).2 s X Y ↔
    3*s ≤ Fintype.card Ω ∧ (Fintype.card Ω = 3*s →
      s ∈ S ∧ (Disjoint X Y → insert k A = univ → s ∈ T)) := by
  rw [PairSets.iff hx hy,h.pair hk,and_iff_right ((card_le_card inter_subset_left).trans_eq hx),
    card_eq_zero,← Finset.disjoint_iff_inter_eq_empty]

end Installed
end FracDenom.Parity
