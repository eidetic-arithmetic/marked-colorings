/-
Using two copies of the root colors on opposite private differences.
-/
import FracDenom.RootDemandBound

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

open Neighborhood.Node
variable [DecidableEq Ω] {A B C : Finset Ω} {u : V → ℕ}

variable {L R : V → Finset Ω} {D : V ⊕ W → Finset Ω}


structure Private (F : SimpleGraph (V ⊕ W)) (A B C : Finset Ω) (u : V → ℕ)
    (L R : V → Finset Ω) : Prop where
  center : C ⊆ A ∪ B
  inL : ∀ i, L i ⊆ B \ A
  inR : ∀ i, R i ⊆ A \ B
  missL : ∀ i, Disjoint C (L i)
  missR : ∀ i, Disjoint C (R i)
  sizeL : ∀ i, #(L i) = u i
  sizeR : ∀ i, #(R i) = u i
  sepL : ∀ ⦃i j⦄, (ordinary F).Adj i j → Disjoint (L i) (L j)
  sepR : ∀ ⦃i j⦄, (ordinary F).Adj i j → Disjoint (R i) (R j)

theorem choose (ha : #A = s) (hb : #B = s) (hd : #(A \ B) = d)
    (p : Serves (ordinary F) u (d/2)) :
    ∃ C L R, #C = s ∧ Private F A B C u L R := by
  obtain ⟨C,X,Y,hc,v⟩ := choose_inside (t := fun _ : Unit => d/2) ha hb hd
    (by simp; omega)
  obtain ⟨L,l,k,z⟩ := relocate p (X ()) (v.left.count ()).ge
  obtain ⟨R,r,q,g⟩ := relocate p (Y ()) (v.right.count ()).ge
  exact ⟨C,L,R,hc,v.center,fun i => (l i).trans (v.left.inside ()),
    fun i => (r i).trans (v.right.inside ()),fun i => (v.avoidX ()).mono_right (l i),
    fun i => (v.avoidY ()).mono_right (r i),k,q,z,g⟩

theorem inside (p : Private F A B C u L R) (i : Node V W) :
    inner A B C L R i ⊆ A ∪ B := by
  cases i with
  | a => exact subset_union_left
  | b => exact subset_union_right
  | c => exact p.center
  | left i => exact ((p.inL i).trans sdiff_subset).trans subset_union_right
  | right i => exact ((p.inR i).trans sdiff_subset).trans subset_union_left
  | key _ => exact empty_subset _

theorem separate (p : Private F A B C u L R) {i j} (h : (doubled F).Adj i j) :
    Disjoint (inner A B C L R i) (inner A B C L R j) := by
  have ax (i) : Disjoint A (L i) := (sdiff_disjoint.mono_left (p.inL i)).symm
  have br (i) : Disjoint B (R i) := (sdiff_disjoint.mono_left (p.inR i)).symm
  have lr (i j) : Disjoint (L i) (R j) := (br j).mono_left ((p.inL i).trans sdiff_subset)
  cases i <;> cases j <;> simp [adjacent,joined,Neighborhood.inner] at h ⊢
  all_goals first
    | exact ax _
    | exact br _
    | exact (ax _).symm
    | exact (br _).symm
    | exact p.missL _
    | exact p.missR _
    | exact (p.missL _).symm
    | exact (p.missR _).symm
    | exact lr _ _
    | exact (lr _ _).symm
    | exact p.sepL h
    | exact p.sepR h


end FracDenom.RootDemand
