/-
Attach a forest to a fixed set of vertices. Orient internal edges
from parents to children with strictly decreasing rank.
-/
import FracDenom.CanopyBuild

open Finset SimpleGraph
namespace FracDenom.Branch

variable {V B I : Type} {d g : ℕ}

theorem by_rank (G : SimpleGraph V) (r : V → ℕ)
    (h : ∀ x y z, G.Adj x y → G.Adj x z → r x ≤ r y → r x ≤ r z → y = z) :
    g ≤ G.egirth := by
  classical
  apply le_egirth.mpr
  intro v w hw
  obtain ⟨x,hx,hm⟩ := exists_min_image w.support.toFinset r
    ⟨v,List.mem_toFinset.mpr w.start_mem_support⟩
  let t := w.rotate x (List.mem_toFinset.mp hx)
  have ht : t.IsCycle := hw.rotate _
  have hl (i) : r x ≤ r (t.getVert i) :=
    hm _ (List.mem_toFinset.mpr ((w.mem_support_rotate_iff x _).mp (t.getVert_mem_support i)))
  exact (ht.snd_ne_penultimate
    (h _ _ _ (t.adj_snd ht.not_nil) (t.adj_penultimate ht.not_nil).symm (hl _) (hl _))).elim

structure Wood (B : Type) where
  X : Type
  fin : Fintype X
  dec : DecidableEq X
  ask : X → Finset B
  down : X → X → Prop
  rank : X → ℕ
  step : ∀ ⦃x y⦄, down x y → rank y < rank x
  parent : ∀ ⦃x y z⦄, down y x → down z x → y = z
  cap : ∀ x, {y | down x y}.ncard ≤ 2
  top : ∀ x, (ask x).Nonempty ∨ ∃ y, down y x

attribute [instance] Wood.fin Wood.dec

namespace Wood

def Bounded (T : Wood B) (d : ℕ) := ∀ x, (T.ask x).card ≤ d

variable (T : Wood B) (G : SimpleGraph B)

abbrev Site := B ⊕ T.X

def Attach : T.Site → T.Site → Prop
  | .inl a, .inl b => G.Adj a b
  | .inl a, .inr x => a ∈ T.ask x
  | .inr x, .inl a => a ∈ T.ask x
  | .inr x, .inr y => T.down x y ∨ T.down y x

def graph : SimpleGraph T.Site where
  Adj := T.Attach G
  symm := ⟨by
    intro x y
    cases x <;> cases y
    · exact Adj.symm
    · exact id
    · exact id
    · exact Or.symm⟩
  loopless := ⟨by
    rintro (x|x) e
    · exact (show G.Adj x x from e).ne rfl
    · rcases e with e|e <;> exact (lt_irrefl _ (T.step e))⟩

theorem mono {F : SimpleGraph B} (h : F ≤ G) : T.graph F ≤ T.graph G := by
  rintro (x|x) (y|y) e
  · exact h e
  all_goals exact e

theorem plus (a b : B) : T.graph (G ⊔ edge a b) = T.graph G ⊔ edge (.inl a) (.inl b) := by
  refine le_antisymm ?_ (sup_le (T.mono _ le_sup_left) ((edge_le_iff _).mpr ?_))
  · rintro (x|x) (y|y) e
    · rcases e with e|e
      · exact Or.inl e
      · right
        simpa [edge_adj] using e
    all_goals exact Or.inl e
  · by_cases h : a = b
    · exact Or.inl (by rw [h])
    · exact Or.inr (show (G ⊔ edge a b).Adj a b from
        Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩))

theorem to_base (x : T.X) : ∃ b, (T.graph G).Reachable (.inr x) (.inl b) := by
  classical
  let s := univ.filter fun y => (T.graph G).Reachable (.inr x) (.inr y)
  have hs : s.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,Reachable.refl _⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image s T.rank hs
  have hl := (mem_filter.mp hy).2
  rcases T.top y with ⟨b,hb⟩|⟨z,hz⟩
  · exact ⟨b,hl.trans (Adj.reachable (show (T.graph G).Adj (.inr y) (.inl b) from hb))⟩
  have he : (T.graph G).Adj (.inr y) (.inr z) := Or.inr hz
  exact ((T.step hz).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,hl.trans he.reachable⟩))).elim

theorem connected (hg : G.Connected) : (T.graph G).Connected := by
  obtain ⟨a⟩ := hg.nonempty
  have h (x : T.Site) : ∃ b, (T.graph G).Reachable x (.inl b) := by
    cases x with
    | inl b => exact ⟨b,.rfl⟩
    | inr u => exact T.to_base G u
  refine @Connected.mk _ _ ?_ ⟨.inl a⟩
  intro x y
  obtain ⟨b,hb⟩ := h x
  obtain ⟨c,hc⟩ := h y
  let φ : G →g T.graph G := ⟨Sum.inl,fun e => e⟩
  exact hb.trans ((Reachable.map φ (hg b c)).trans hc.symm)

end Wood
end FracDenom.Branch
