/-
Completing a pair in four letters by any of three outside letters.
-/
import FracDenom.TripleLoadLargest

open Finset
namespace FracDenom.FourPairs

open Triples OpenPaths TripleLoad
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}
variable {C D : Finset I} {o r : I} {w : V}


theorem two_same (p : C.card = 2) (a : i ∈ C) (b : j ∈ C) (c : o ∈ C)
    (s : i ≠ o) (t : j ≠ o) : i = j :=
  card_le_one.mp (by rw [card_erase_of_mem c,p] : (C.erase o).card ≤ 1)
    _ (mem_erase.mpr ⟨s,a⟩) _ (mem_erase.mpr ⟨t,b⟩)

theorem fresh (p : 3 ≤ T.card) (x y : V) : ∃ z ∈ T, z ≠ x ∧ z ≠ y := by
  obtain ⟨z,h,n⟩ := not_subset.mp (show ¬T ⊆ {x,y} from by
    intro k
    have := (card_le_card k).trans (card_insert_le ..)
    rw [card_singleton] at this
    omega)
  exact ⟨z,h,by grind,by grind⟩

theorem opposite (p : S.card = 4) (a : e ∈ pairs S) : S \ e ∈ pairs S :=
  mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset (down a),p,size a]⟩

theorem miss (q : Disjoint S T) (a : e ⊆ S) (b : f ⊆ S)
    (n : Disjoint e f) (u : x ∈ T) (v : y ∈ T) (k : x ≠ y) :
    Disjoint (insert x e) (insert y f) := by
  have j : x ∉ f := fun l => disjoint_left.mp q (b l) u
  have t : y ∉ e := fun l => disjoint_left.mp q (a l) v
  simp [k.symm,n,j,t]

structure Row (S T : Finset V) (C : Finset I) (F : I → Finset (Finset V)) : Prop where
  four : S.card = 4
  three : T.card = 3
  sep : Disjoint S T
  two : C.card = 2
  meet : ∀ i ∈ C, Cluster (F i)
  use : ∀ ⦃e⦄, e ∈ pairs S → ∀ ⦃z⦄, z ∈ T → ∃ i ∈ C, insert z e ∈ F i

theorem Row.unique (p : Row S T C F) (h : e ∈ pairs S) (a : x ∈ T) (b : y ∈ T)
    (k : i ∈ C) (l : j ∈ C) (u : insert x e ∈ F i) (v : insert y e ∈ F j) : i = j := by
  obtain ⟨z,t,m,n⟩ := fresh p.three.ge x y
  have g := opposite p.four h
  obtain ⟨o,r,w⟩ := p.use g t
  refine two_same p.two k l r ?_ ?_
  · rintro rfl
    exact (p.meet _ k w u).not_disjoint
      (miss p.sep sdiff_subset (down h) sdiff_disjoint t a m)
  rintro rfl
  exact (p.meet _ l w v).not_disjoint
    (miss p.sep sdiff_subset (down h) sdiff_disjoint t b n)

noncomputable def owned (S T : Finset V) (F : I → Finset (Finset V)) (i : I) :=
  (pairs S).filter (fun e => ∃ z ∈ T, insert z e ∈ F i)

theorem Row.force (p : Row S T C F) (k : i ∈ C) (h : e ∈ owned S T F i)
    (u : z ∈ T) : insert z e ∈ F i := by
  obtain ⟨g,x,l,b⟩ := mem_filter.mp h
  obtain ⟨j,m,n⟩ := p.use g u
  exact p.unique g u l m k n b ▸ n

theorem Row.cluster (p : Row S T C F) (k : i ∈ C) : Cluster (owned S T F i) := by
  intro e h f l
  by_contra r
  have a := EdgeGrid.meet_iff.not.mp r
  obtain ⟨x,u,y,v,n⟩ := one_lt_card.mp (by rw [p.three]; decide : 1 < T.card)
  exact (p.meet _ k (p.force k h u) (p.force k l v)).not_disjoint
    (miss p.sep (down (mem_filter.mp h).1) (down (mem_filter.mp l).1) (not_not.mp a) u v n)

theorem Row.disjoint (p : Row S T C F) (k : i ∈ C) (l : j ∈ C) (n : i ≠ j) :
    Disjoint (owned S T F i) (owned S T F j) := by
  refine disjoint_left.mpr fun e h u => ?_
  obtain ⟨a,x,b,v⟩ := mem_filter.mp h
  obtain ⟨_,y,c,w⟩ := mem_filter.mp u
  exact n (p.unique a b c k l v w)

end FracDenom.FourPairs
