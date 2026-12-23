/-
Pairs meeting the triangle exhaust every name open to them.
-/
import FracDenom.DoublingRule

open Finset
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t : ℕ} {Ω : Type} [Fintype Ω]
variable {Z e f : Finset (Fin (2*c))} {a b i : Fin (2*c)} {o : Ω}
variable {l : Ω → Option (Fin (2*c) ⊕ Fin c)}
variable {F H : Finset (Fin (2*c)) → Finset Ω}

noncomputable def stock (Z : Finset (Letters c)) (l : Ω → Label c) (e : Finset (Letters c)) :=
  univ.filter (Allowed Z l e)

theorem mem_stock : o ∈ stock Z l e ↔ Allowed Z l e o := by simp [stock]

theorem separate {x y : Label c} (n : x ≠ y) : Disjoint (tags l x) (tags l y) :=
  disjoint_left.mpr fun _ u v => n ((mem_tags.mp u).symm.trans (mem_tags.mp v))

theorem Rule.count (q : Rule k Z l) (p : e.card = 2) (m : Meet e Z) :
    (stock Z l e).card = 2*k+1 := by
  obtain ⟨a,u,v⟩ := m
  obtain ⟨b,h,h'⟩ := exists_mem_ne (show 1 < e.card by omega) a
  have n := h'.symm
  have he : ({a,b} : Finset (Letters c)) = e :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,u,h]) (by rw [p,card_pair n])
  subst e
  let L := tags l (some (.inl a))
  let R := tags l (some (.inl b))
  have w : (L ∪ R).card = k + R.card := by
    rw [card_union_of_disjoint (separate (by simp [n])),q.low a v]
  by_cases h : b ∈ Z
  · have f : stock Z l {a,b} = (L ∪ R) ∪ tags l none := by
      ext o
      simp [mem_stock,Allowed,mem_tags,L,R,insert_subset_iff,v,h,or_assoc]
    have d : Disjoint (L ∪ R) (tags l none) :=
      disjoint_union_left.mpr ⟨separate (by simp),separate (by simp)⟩
    rw [f,card_union_of_disjoint d,w,q.single]
    change k + (tags l (some (.inl b))).card + 1 = _
    rw [q.low b h]; omega
  have f : stock Z l {a,b} = L ∪ R := by
    ext o
    simp [mem_stock,Allowed,mem_tags,L,R,insert_subset_iff,h]
  rw [f,w]
  change k + (tags l (some (.inl b))).card = _
  rw [q.high b h]; omega

theorem Rule.exact (q : Rule k Z l) (p : e.card = 2) (m : Meet e Z)
    (s : (F e).card = 2*k+1) (d : ∀ ⦃u⦄, u ∈ F e → Allowed Z l e u) :
    F e = stock Z l e :=
  eq_of_subset_of_card_le (fun _ v => mem_stock.mpr (d v)) (by rw [q.count p m,s])

theorem Rule.forced (q : Rule k Z l) (p : Coloring k F) (g : Follows Z l F)
    (d : e.card = 2) (m : Meet e Z) : o ∈ F e ↔ Allowed Z l e o := by
  rw [q.exact (F:=F) d m (p.size _ d) (g d),mem_stock]

theorem Rule.mixed (q : Rule k Z l) (p : Coloring k F) (g : Follows Z l F)
    (u : a ∈ Z) (v : b ∉ Z) (w : l o = some (.inl b)) : o ∈ F {a,b} :=
  (q.forced p g (card_pair (show a ≠ b from fun h => v (h ▸ u)))
    ⟨a,by simp,u⟩).mpr (.inl ⟨b,by simp,w⟩)

omit [Fintype Ω] in
theorem inside (p : e ∈ pairs Z) : Meet e Z := by
  obtain ⟨w,h⟩ := mem_powersetCard.mp p
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
  exact ⟨x,hx,w hx⟩

theorem Rule.shared (q : Rule k Z l) (p : Coloring k F) (g : Follows Z l F)
    (ho : l o = none) (u : e ∈ pairs Z) : o ∈ F e :=
  (q.forced p g (mem_powersetCard.mp u).2 (inside u)).mpr
    (.inr ⟨ho,(mem_powersetCard.mp u).1⟩)

end FracDenom.Doubling
