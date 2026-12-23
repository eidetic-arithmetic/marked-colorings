/-
The singletons of the input alphabets can be aligned
independently. The output has room for just one.
-/
import FracDenom.PentagonCensus

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} {D : I → ℕ} {k l : I} {i j : Site}
variable {R S : Series D} {A : Tuples D → Prop} {x : I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

def graph [Nonempty I] (D : I → ℕ) : SimpleGraph (Tuples D) where
  Adj := Apart
  symm := ⟨fun _ _ h k => (h k).symm⟩
  loopless := ⟨by
    intro X h
    obtain ⟨k⟩ := ‹Nonempty I›
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (X k).val.card by rw [(X k).property,fold]; omega)
    exact Finset.disjoint_left.mp (h k) hu hu⟩

theorem aligned {a : ℕ} (x y : Name a) :
    uses (fun i => (panel (Equiv.swap 0 x) 0 i).val) y = 1 ↔ y = x := by
  obtain ⟨v,hv⟩ := census (fun i => (panel (Equiv.swap 0 x) 0 i).val)
    (fun i => (panel (Equiv.swap 0 x) 0 i).property)
    (proper_panel _ _) (ZMod.card _)
  have he : uses (fun i => (panel (Equiv.swap 0 x) 0 i).val) x = 1 := by
    have h (i) : x ∈ (panel (Equiv.swap 0 x) 0 i).val ↔ i = 0 := by
      have hm := reads (Equiv.swap 0 x) 0 i 0
      rw [Equiv.swap_apply_left] at hm
      exact (hm.trans (reads 1 0 i 0).symm).trans (singleton_at _ _)
    simp [uses,h]
    decide +kernel
  exact (singleton_rule hv y).trans (by rw [(singleton_rule hv x).mp he])

variable [Nonempty I] {F : Fold (graph D) Ω (fold b)}

theorem count (F : Fold (graph D) Ω (fold b)) (hn : Fintype.card Ω = size b)
    (hr : Legal R) :
    ∃ u : Ω, ∀ o, uses (fun i => F.colors (row R i)) o = if o = u then 1 else 2 :=
  census _ (fun _ => F.size _) (fun i => F.separate (fun k => hr k i)) hn

theorem meeting (F : Fold (graph D) Ω (fold b)) (hn : Fintype.card Ω = size b)
    (o : Ω) : Transversal (fun X => o ∈ F.colors X) := by
  constructor
  · intro X Y e hx hy
    exact Finset.disjoint_left.mp (F.separate e) hx hy
  intro R hr
  obtain ⟨u,hu⟩ := count F hn hr
  have hv : 0 < uses (fun i => F.colors (row R i)) o := by rw [hu]; split <;> decide
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hv
  exact ⟨i,(mem_filter.mp hi).2⟩

end FracDenom.Pentagon
