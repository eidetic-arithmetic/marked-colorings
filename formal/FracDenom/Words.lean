/-
The symbols at one anchor have names. For each name one may prescribe
the entire subset of other marks on which it must occur.
-/
import FracDenom.Corner
import FracDenom.Sparsify

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I Ω : Type} {G : SimpleGraph V} {a : V} {b : I → V}
    {m n s t : ℕ} {w : Fin s → I → Bool}

namespace Spells
variable [DecidableEq Ω] {f : Fold G Ω s}

lemma constant [Fintype Ω] {u : I → Bool} (hf : ∀ i, f.joint a (b i) = Corner.counts u s i) :
    Spells f a b (fun _ => u) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥(f.colors a) = s by simp [f.size])).symm
  refine ⟨fun j => (e j).1,Subtype.val_injective.comp e.injective,fun j => (e j).2,fun j i => ?_⟩
  cases hi : u i
  · have hd : Disjoint (f.colors a) (f.colors (b i)) :=
      f.joint_zero.mp (by simpa [Corner.counts,hi] using hf i)
    exact iff_of_false (Finset.disjoint_left.mp hd (e j).2) (by simp [hi])
  · have he : f.colors a = f.colors (b i) :=
      f.joint_full.mp (by simpa [Corner.counts,hi] using hf i)
    exact iff_of_true (by rw [← he]; exact (e j).2) hi

end Spells

theorem WordOccurs.constant {u : I → Bool} :
    WordOccurs G a b (s := s) (fun _ => u) n ↔ Occurs G a b s n (Corner.counts u s) := by
  constructor
  · intro h
    have he : Direct.freq (s := s) (fun _ => u) = Corner.counts u s := by
      funext i; cases hi : u i <;> simp [Corner.counts,Direct.freq,hi]
    exact he ▸ h.occurs
  · rintro ⟨A,j,k,f,hA,hf⟩
    exact ⟨A,j,k,f,hA,Spells.constant hf⟩

lemma word_of_counts (z : I → ℕ) (hz : ∀ i, z i ≤ s) :
    ∃ w : Fin s → I → Bool, Direct.freq w = z := by
  refine ⟨Direct.middleAt z,funext fun i => ?_⟩
  simpa [Direct.middleAt,Direct.freq] using SectorProg.card_initial (hz i)

/-- Trim a cover while retaining every occurrence of each protected
symbol. The protected symbols do not need to be located at one vertex. -/
theorem Fold.trim_keep [DecidableEq Ω] (C : V → Finset Ω) (ha : ∀ v, s ≤ (C v).card)
    (hd : ∀ ⦃x y⦄, G.Adj x y → Disjoint (C x) (C y))
    (A : Finset Ω) (hA : A.card ≤ s) :
    ∃ f : Fold G Ω s, ∀ o ∈ A, ∀ v, o ∈ f.colors v ↔ o ∈ C v := by
  choose D hk hs hc using fun v => Finset.exists_subsuperset_card_eq
    (inter_subset_right : A ∩ C v ⊆ C v)
    ((card_le_card inter_subset_left).trans hA) (ha v)
  exact ⟨⟨D,hc,fun x y e => (hd e).mono (hs x) (hs y)⟩,fun _ ho v =>
    ⟨fun h => hs v h,fun h => hk v (mem_inter.mpr ⟨ho,h⟩)⟩⟩

end FracDenom
