/-
At a transversal, all incident triples and both full cross families are available.
-/
import FracDenom.TriplesDeep

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


structure Duo (W : Finset V) (A : Finset (Finset V)) (x y : V) (U : Finset V) : Prop
    extends Full W A where
  many : 7 ≤ W.card
  left : x ∈ W
  right : y ∈ W
  ne : x ≠ y
  hit : Hits A {x,y}
  rest : U = W \ {x,y}

theorem Full.split (p : Full W A) (m : 7 ≤ W.card) :
    A.card ≤ 10 ∨ ∃ x y U, Duo W A x y U := by
  by_cases d : Deep W A
  · exact .inl (d.ten p.toFree (by omega))
  unfold Deep at d
  push Not at d
  obtain ⟨e,h,k⟩ := d
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (size h)
  exact .inr ⟨x,y,_,p,m,down h (by simp),down h (by simp),n,fun _ t =>
    meet_iff.mpr (fun w => k _ t w.symm),rfl⟩

theorem Duo.swap (p : Duo W A x y U) : Duo W A y x U :=
  ⟨p.toFull,p.many,p.right,p.left,p.ne.symm,by rw [pair_comm]; exact p.hit,
    by rw [pair_comm]; exact p.rest⟩

theorem Duo.pair (p : Duo W A x y U) : {x,y} ∈ pairs W := in_pair p.left p.right p.ne
theorem Duo.mem (p : Duo W A x y U) : z ∈ U ↔ z ∈ W ∧ z ≠ x ∧ z ≠ y := by
  simp [p.rest]
theorem Duo.cover (p : Duo W A x y U) : W = insert x (insert y U) := by
  ext z
  have := p.left
  have := p.right
  rw [mem_insert,mem_insert,p.mem]
  grind
theorem Duo.count (p : Duo W A x y U) : U.card = W.card-2 := by
  rw [p.rest,card_sdiff_of_subset (down p.pair),card_pair p.ne]
theorem Duo.big (p : Duo W A x y U) : 5 ≤ U.card := by
  have := p.many; rw [p.count]; omega

theorem Duo.subset (p : Duo W A x y U) : side A x y ⊆ pairs U :=
  p.rest.symm ▸ p.side_sub x y

theorem Duo.completion (p : Duo W A x y U) (h : e ∈ pairs U) (j : Hits (side A y x) e) :
    e ∈ side A x y := p.extend p.pair p.ne p.hit (p.rest ▸ h) j

theorem Duo.present (p : Duo W A x y U) : (side A x y).Nonempty := by
  obtain ⟨e,h,l⟩ := p.off y
  have a := (meet_pair.mp (p.hit h)).resolve_right l
  exact ⟨_,piece_side (piece_iff.mpr ⟨h,a,l⟩)⟩

theorem Duo.empty (p : Duo W A x y U) : away A {x,y} = ∅ :=
  eq_empty_of_forall_notMem fun _ i => (p.hit (away_iff.mp i).1).not_disjoint (away_iff.mp i).2.symm

theorem Duo.subtotal (p : Duo W A x y U) : freq A x = U.card + (side A x y).card := by
  rw [freq_eq A x y,p.above_card p.pair p.hit,p.count]

theorem Duo.total (p : Duo W A x y U) :
    A.card = U.card + (side A x y).card + (side A y x).card := by
  rw [slices A x y,p.above_card p.pair p.hit,p.count,p.empty,card_empty,add_zero]

theorem Duo.each (p : Duo W A x y U) (h : e ∈ A) :
    {x,y} ⊆ e ∨ (∃ f ∈ side A x y, e = insert x f) ∨ (∃ f ∈ side A y x, e = insert y f) := by
  rcases meet_pair.mp (p.hit h) with u|u
  · by_cases v : y ∈ e
    · exact .inl (by simp [insert_subset_iff,u,v])
    exact .inr (.inl ⟨_,piece_side (piece_iff.mpr ⟨h,u,v⟩),(insert_erase u).symm⟩)
  by_cases v : x ∈ e
  · exact .inl (by simp [insert_subset_iff,u,v])
  exact .inr (.inr ⟨_,piece_side (piece_iff.mpr ⟨h,u,v⟩),(insert_erase u).symm⟩)

theorem side_at (n : z ≠ x) : side (atLetter A z) x y = atLetter (side A x y) z := by
  ext
  simp only [side_iff,at_iff,mem_insert,n]
  tauto

theorem Duo.freq (p : Duo W A x y U) (k : z ∈ U) :
    Triples.freq A z = 1 + Triples.freq (side A x y) z + Triples.freq (side A y x) z := by
  obtain ⟨w,s,t⟩ := p.mem.mp k
  have d : above (atLetter A z) {x,y} = {{z,x,y}} := by
    ext e
    simp only [above_iff,at_iff,mem_singleton]
    constructor
    · rintro ⟨⟨h,l⟩,b⟩
      exact one_of_three (size (p.sub h)) l (b (by simp)) (b (by simp)) s t p.ne
    rintro rfl
    have h := three w p.left p.right s t p.ne
    exact ⟨⟨p.include_pair p.hit h (subset_insert ..),by simp⟩,subset_insert ..⟩
  have a : away (atLetter A z) {x,y} = ∅ := by
    rw [← subset_empty,← p.empty]
    exact filter_subset_filter _ (filter_subset _ _)
  rw [Triples.freq,slices (atLetter A z) x y,d,a,card_empty,add_zero,card_singleton,
    side_at s,side_at t]
  rfl

end FracDenom.Triples
