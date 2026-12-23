/-
Every move keeping the unique common letter preserves
membership. The opposite departure would remove all meetings.
-/
import FracDenom.StarLeast

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

theorem travel (m : Room n k) (c : Cross k F G) (s : Stable k F)
    (u : Valid k X) (v : Valid k Y) (f : F X) (g : G Y)
    (h : Single q X Y) (e : Windows.Near X Z) (hz : Has q Z) : F Z := by
  obtain ⟨x,y,w⟩ := e.moves
  have hn : q.2 ≠ x q.1 := by
    intro he
    exact (w q.1).lost (he ▸ (show q.2 ∈ Z q.1 from hz))
  obtain ⟨a,ha,eq,he⟩ := hit m u h.1 hn
  obtain ⟨b,hb,hy,hs⟩ := spare m u v y
  obtain ⟨U,hu⟩ := move ha hb
  apply (s u f w hu he.flip hs.flip).resolve_right
  intro hh
  obtain ⟨r,hr,hry⟩ := c (valid hu u) v hh g
  obtain ⟨hr',hn'⟩ := removing hu hy hr hry
  obtain rfl := h.2.2 r hr' hry
  exact hn' eq.symm

theorem Single.step (h : Single q X Y) (e : Move x y X Z)
    (hx : Away x Y) (hy : Away y Y) : Single q Z Y := by
  refine ⟨((e q.1).entry _).mpr (Or.inr ⟨?_,h.1⟩),h.2.1,fun r hr hg =>
    h.2.2 r (removing e hy hr hg).1 hg⟩
  intro he
  exact hx _ (he ▸ (show q.2 ∈ Y q.1 from h.2.1))

theorem Single.outside (h : Single q X Y) (m : Room n k) (u : Valid k X) :
    ∃ x, In x X ∧ Away x Y := by
  classical
  choose z _ using fun i => card_pos.mp (show 0 < (X i).card by rw [u]; have := (m i).1; omega)
  obtain ⟨x,hx,hz⟩ := other m u (Function.update z q.1 q.2)
  refine ⟨x,hx,fun i hi => ?_⟩
  have he := h.2.2 ⟨i,x i⟩ (hx i) hi
  subst q
  exact hz i (by simp)

def Little (X U : Row n) := ∀ i, X i = U i ∨ Farey.Nearby (X i) (U i)

theorem Little.flip (e : Little X U) : Little U X :=
  fun i => (e i).imp Eq.symm Farey.Nearby.flip

end FracDenom.Stars
