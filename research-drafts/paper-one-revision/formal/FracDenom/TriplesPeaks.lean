/-
Bounding incidences through a pair of maximum multiplicity.
-/
import FracDenom.TriplesDegree

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


variable {d : ℕ}

theorem Peak.low (q : Peak W A d) (p : Family W A) (h : x ∈ W)
    (y z : V) : freq (side A x y) z ≤ d := by
  by_cases l : (atLetter (Triples.side A x y) z).Nonempty
  · obtain ⟨e,m⟩ := l
    obtain ⟨f,g⟩ := at_iff.mp m
    obtain ⟨k,w⟩ := mem_sdiff.mp (down (p.side_sub _ _ f) g)
    have n : x ≠ z := by grind
    have r : atLetter (Triples.side A x y) z ⊆ (above A {x,z}).image (·.erase x) := by
      intro u hu
      obtain ⟨t,s⟩ := at_iff.mp hu
      obtain ⟨l,a,_⟩ := side_iff.mp t
      exact mem_image.mpr ⟨insert x u,above_iff.mpr ⟨l,by simp [insert_subset_iff,s]⟩,
        erase_insert a⟩
    exact (card_le_card r).trans (card_image_le.trans (q (in_pair h k n)))
  rw [freq,not_nonempty_iff_eq_empty.mp l,card_empty]
  exact Nat.zero_le _

theorem through_card (k : Through P z) : P.card = freq P z :=
  congrArg Finset.card (filter_true_of_mem (fun _ he => k he)).symm

theorem by_pair (h : ∀ ⦃g⦄, g ∈ P → Meet g e) (q : e.card = 2)
    (m : ∀ z, freq P z ≤ d) : P.card ≤ 2*d := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp q
  have s : P ⊆ atLetter P x ∪ atLetter P y := by
    intro f hf
    rcases meet_pair.mp (h hf) with l|l <;> simp [hf,l]
  exact (card_le_card s).trans ((card_union_le ..).trans (by
    have := Nat.add_le_add (m x) (m y)
    rw [← two_mul] at this
    exact this))

theorem by_two (h : P ⊆ pairs U) (j : Q ⊆ pairs U) (k : Cross Q P)
    (s : Through P z) (p : 2 ≤ P.card) (m : ∀ z, freq Q z ≤ d) :
    Q.card ≤ d+1 := by
  obtain ⟨e,a,f,b,n⟩ := one_lt_card.mp p
  obtain ⟨x,u,rfl⟩ := second (size (h a)) (s a)
  obtain ⟨y,v,rfl⟩ := second (size (h b)) (s b)
  have r : Q ⊆ insert {x,y} (atLetter Q z) := by
    intro g hg
    rcases two_meet (size (j hg)) (mt same_end.mpr n) (k hg a) (k hg b) with d|d
    · exact mem_insert_of_mem (at_iff.mpr ⟨hg,d⟩)
    exact mem_insert.mpr (.inl d)
  exact (card_le_card r).trans ((card_insert_le ..).trans (Nat.add_le_add_right (m z) 1))

theorem by_three (h : P ⊆ pairs U) (j : Q ⊆ pairs U) (k : Cross Q P)
    (s : Through P z) (p : 3 ≤ P.card) : Through Q z := by
  intro e he
  by_contra l
  have := through_cross (fun _ i => size (h i)) s (size (j he)) l (fun _ i => k.symm i he)
  omega

theorem Deep.side_three (r : Deep W A) (q : Family W A) (g : {x,y} ∈ pairs W)
    (b : (above A {x,y}).card = 3)  :
    2 ≤ (side A x y).card := by
  obtain ⟨f,h,d⟩ := r g
  have l : f ∈ away A {x,y} := away_iff.mpr ⟨h,d⟩
  have t (w) (i : w ∈ f) : ¬Through (side A x y) w := by
    intro m
    have j : y ∉ f := disjoint_left.mp d (by simp)
    obtain ⟨u,k,n⟩ := r (in_pair (down g (by simp)) (down (q.sub h) i)
      (show y ≠ w from by grind))
    have a : y ∉ u := disjoint_left.mp n (by simp)
    have s : w ∉ u := disjoint_left.mp n (by simp)
    by_cases v : x ∈ u
    · exact s (mem_erase.mp (m (piece_side (piece_iff.mpr ⟨k,v,a⟩)))).2
    have e := q.off_eq g b l (away_iff.mpr ⟨k,by simp [v,a]⟩)
    exact s (e ▸ i)
  by_contra! m
  by_cases e : (side A x y).Nonempty
  · obtain ⟨u,j⟩ := e
    obtain ⟨w,v,c⟩ := q.meet (side_iff.mp j).1 h
    have z : w ∈ u := (mem_insert.mp v).resolve_left fun n =>
      disjoint_left.mp d (by simp [n]) c
    exact t w c fun g hg => card_le_one.mp (by omega : (side A x y).card ≤ 1) _ j g hg ▸ z
  obtain ⟨w,i⟩ := card_pos.mp (show 0 < f.card by rw [size (q.sub h)]; decide)
  exact t w i fun g j => (e ⟨g,j⟩).elim

end FracDenom.Triples
