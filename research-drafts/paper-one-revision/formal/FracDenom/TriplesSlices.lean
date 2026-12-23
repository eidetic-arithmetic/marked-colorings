/-
The four parts of a family at two distinguished letters.
-/
import FracDenom.TriplesBasic

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


noncomputable def atLetter (A : Finset (Finset V)) (x : V) := A.filter (x ∈ ·)
noncomputable def freq (A : Finset (Finset V)) (x : V) := (atLetter A x).card
noncomputable def above (A : Finset (Finset V)) (e : Finset V) := A.filter (e ⊆ ·)
noncomputable def away (A : Finset (Finset V)) (e : Finset V) := A.filter (Disjoint e ·)
noncomputable def piece (A : Finset (Finset V)) (x y : V) :=
  (atLetter A x).filter (y ∉ ·)
noncomputable def side (A : Finset (Finset V)) (x y : V) :=
  (piece A x y).image (·.erase x)

@[simp] theorem at_iff : e ∈ atLetter A x ↔ e ∈ A ∧ x ∈ e := mem_filter
@[simp] theorem above_iff : e ∈ above A f ↔ e ∈ A ∧ f ⊆ e := mem_filter
@[simp] theorem away_iff : e ∈ away A f ↔ e ∈ A ∧ Disjoint f e := mem_filter
@[simp] theorem piece_iff : e ∈ piece A x y ↔ e ∈ A ∧ x ∈ e ∧ y ∉ e := by
  simp [piece,and_assoc]

@[simp] theorem side_iff : e ∈ side A x y ↔ insert x e ∈ A ∧ x ∉ e ∧ y ∉ insert x e := by
  constructor
  · intro h
    obtain ⟨f,m,rfl⟩ := mem_image.mp h
    obtain ⟨k,u,v⟩ := piece_iff.mp m
    rw [insert_erase u]
    exact ⟨k,by simp,v⟩
  intro h
  exact mem_image.mpr ⟨insert x e,piece_iff.mpr ⟨h.1,mem_insert_self ..,h.2.2⟩,
    erase_insert h.2.1⟩

theorem piece_side (h : e ∈ piece A x y) : e.erase x ∈ side A x y :=
  mem_image.mpr ⟨e,h,rfl⟩

theorem erase_inj (h : ∀ e ∈ A, x ∈ e) : Set.InjOn (·.erase x) (A : Set (Finset V)) := by
  intro e he f hf d
  simpa only [insert_erase (h e he),insert_erase (h f hf)] using congrArg (insert x) d

theorem side_card (A : Finset (Finset V)) (x y : V) :
    (side A x y).card = (piece A x y).card :=
  card_image_of_injOn (erase_inj fun _ h => (piece_iff.mp h).2.1)

theorem freq_eq (A : Finset (Finset V)) (x y : V) :
    freq A x = (above A {x,y}).card + (side A x y).card := by
  have h : (atLetter A x).filter (y ∈ ·) = above A {x,y} := by
    ext; simp [insert_subset_iff, and_assoc]
  rw [side_card,piece,← h,card_filter_add_card_filter_not,freq]

theorem slices (A : Finset (Finset V)) (x y : V) :
    A.card = (above A {x,y}).card + (side A x y).card + (side A y x).card +
      (away A {x,y}).card := by
  rw [← freq_eq,side_card]
  have r : ((A.filter (x ∉ ·)).filter (y ∈ ·)) = piece A y x := by
    ext; simp; tauto
  have s : ((A.filter (x ∉ ·)).filter (y ∉ ·)) = away A {x,y} := by
    ext; simp [and_assoc]
  rw [← r,← s,add_assoc,card_filter_add_card_filter_not,freq,atLetter,
    card_filter_add_card_filter_not]

theorem Family.side_sub (p : Family W A) (x y : V) : side A x y ⊆ pairs (W \ {x,y}) := by
  intro e h
  obtain ⟨k,l,r⟩ := side_iff.mp h
  have q := p.sub k
  have d := size q
  rw [card_insert_of_notMem l] at d
  refine mem_powersetCard.mpr ⟨?_,by omega⟩
  intro z hz
  exact mem_sdiff.mpr ⟨down q (mem_insert_of_mem hz),by grind⟩

theorem Family.cross (p : Family W A) (x y : V) : Cross (side A x y) (side A y x) := by
  intro e h f k
  obtain ⟨i,_,j⟩ := side_iff.mp h
  obtain ⟨a,_,b⟩ := side_iff.mp k
  obtain ⟨z,c,d⟩ := p.meet i a
  exact ⟨z,by grind,by grind⟩

theorem Full.extend (p : Full W A) (ab : {x,y} ∈ pairs W) (n : x ≠ y)
    (h : Hits A {x,y}) (g : e ∈ pairs (W \ {x,y})) (q : Hits (side A y x) e) :
    e ∈ side A x y := by
  have k := down g
  have l : x ∉ e := by grind
  have r : y ∉ insert x e := by grind
  refine side_iff.mpr ⟨p.add (tri_add (mem_powersetCard.mpr
    ⟨k.trans sdiff_subset,size g⟩) (down ab (mem_insert_self ..)) l) ?_,l,r⟩
  intro f hf
  by_cases a : x ∈ f
  · exact ⟨x,a,mem_insert_self ..⟩
  have d := (meet_pair.mp (h hf)).resolve_left a
  obtain ⟨z,hz,w⟩ := q (piece_side (piece_iff.mpr ⟨hf,d,a⟩))
  exact ⟨z,(mem_erase.mp hz).2,mem_insert_of_mem w⟩

end FracDenom.Triples
