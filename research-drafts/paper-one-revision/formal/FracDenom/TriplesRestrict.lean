/-
Enlarging a restriction on the low letters without creating a common point.
-/
import FracDenom.TriplesThird

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


noncomputable def cut (A : Finset (Finset V)) (W : Finset V) :=
  A ∩ tri W

theorem Family.cut_sub (p : Family U A) (W : Finset V) : Family W (cut A W) :=
  ⟨inter_subset_right,fun _ h _ k => p.meet (mem_inter.mp h).1 (mem_inter.mp k).1⟩

theorem root_family (h : T ∈ tri W) (g : x ∈ W) (j : x ∉ T) :
    Free W (insert T ((tri W).filter (fun e => x ∈ e ∧ Meet e T))) := by
  let B := (tri W).filter (fun e => x ∈ e ∧ Meet e T)
  have p : Family W B := ⟨filter_subset _ _,fun _ i _ l =>
    ⟨x,(mem_filter.mp i).2.1,(mem_filter.mp l).2.1⟩⟩
  refine ⟨p.grow h (fun _ i => (mem_filter.mp i).2.2),?_⟩
  intro z
  by_cases t : z ∈ T
  · have a := tri_del h t
    have c : x ∉ T.erase z := fun k => j (mem_erase.mp k).2
    obtain ⟨w,l⟩ := card_pos.mp (show 0 < (T.erase z).card by rw [size a]; decide)
    refine ⟨insert x (T.erase z),mem_insert_of_mem (mem_filter.mpr ⟨tri_add a g c,
      mem_insert_self ..,w,mem_insert_of_mem l,(mem_erase.mp l).2⟩),?_⟩
    simp [show z ≠ x by grind]
  exact ⟨T,mem_insert_self ..,t⟩

theorem Free.restrict (p : Free U A) (m : 4 ≤ W.card) :
    ∃ B, cut A W ⊆ B ∧ Full W B := by
  by_cases q : ∃ x ∈ W, Through (cut A W) x
  · obtain ⟨x,g,h⟩ := q
    obtain ⟨e,k,l⟩ := p.off x
    obtain ⟨T,t,d,r⟩ := exists_subsuperset_card_eq
      (show e ∩ W ⊆ W.erase x from fun z hz => mem_erase.mpr
        ⟨by obtain ⟨_,_⟩ := mem_inter.mp hz; grind,(mem_inter.mp hz).2⟩)
      ((card_le_card inter_subset_left).trans (size (p.sub k)).le)
      (by rw [card_erase_of_mem g]; omega)
    obtain ⟨B,b,j⟩ := (root_family (mem_powersetCard.mpr ⟨d.trans (erase_subset ..),r⟩)
      g (fun f => (mem_erase.mp (d f)).1 rfl)).complete
    refine ⟨B,Subset.trans ?_ b,j⟩
    intro f i
    obtain ⟨a,x'⟩ := mem_inter.mp i
    obtain ⟨z,c,v⟩ := p.meet a k
    exact mem_insert_of_mem (mem_filter.mpr ⟨x',h i,z,c,t (mem_inter.mpr ⟨v,down x' c⟩)⟩)
  have s : Free W (cut A W) := by
    refine ⟨p.cut_sub W,?_⟩
    intro x
    by_contra! n
    have u : Through (cut A W) x := fun _ w => n _ w
    by_cases t : (cut A W).Nonempty
    · obtain ⟨e,v⟩ := t
      exact q ⟨x,down (mem_inter.mp v).2 (u v),u⟩
    obtain ⟨z,l⟩ := card_pos.mp (show 0 < W.card by omega)
    exact q ⟨z,l,fun _ i => (t ⟨_,i⟩).elim⟩
  exact s.complete

end FracDenom.Triples
