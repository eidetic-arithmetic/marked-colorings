/-
Every named pair, including the case of zero demand.
-/
import FracDenom.RootDemandFill

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

open Neighborhood.Node
variable [DecidableEq Ω] {A B C : Finset Ω} {u : V → ℕ}


lemma lists (h : d ≤ s) (l : s+d ≤ n) :
    ∃ A B : Finset (Fin n), #A = s ∧ #B = s ∧ #(A ∩ B) = s-d := by
  obtain ⟨A,_,e⟩ := exists_subset_card_eq
    (show s ≤ #(univ : Finset (Fin n)) by simpa using (show s ≤ n by omega))
  obtain ⟨C,r,b⟩ := exists_subset_card_eq (show s-d ≤ #A by omega)
  obtain ⟨D,q,k⟩ := exists_subset_card_eq (show d ≤ #(univ \ A) by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega)
  have p : Disjoint A D := (sdiff_disjoint.mono_left q).symm
  refine ⟨A,C ∪ D,e,?_,?_⟩
  · rw [card_union_of_disjoint (p.mono_left r)]
    omega
  rw [inter_union_distrib_left,inter_eq_right.mpr r,disjoint_iff_inter_eq_empty.mp p,union_empty,b]

variable [Fintype V] [Fintype W]

theorem named [Fintype Ω] (ha : #A = s) (hb : #B = s) (hd : #(A \ B) = d) :
    PairSets (doubled F) a b s A B ↔
      s+(d+1)/2+price F s (d/2) ≤ Fintype.card Ω := by
  refine ⟨?_,fill ha hb hd (has F s (d/2))⟩
  rintro ⟨f,rfl,rfl⟩
  exact lower f hd

theorem test (h : d ≤ s) :
    pairCount (doubled F) a b s n (s-d) ↔ s+(d+1)/2+price F s (d/2) ≤ n := by
  constructor
  · rintro ⟨Ω,i,j,f,rfl,e⟩
    have v := card_sdiff_add_card_inter (f.colors a) (f.colors b)
    rw [f.size,show #(f.colors a ∩ f.colors b) = s-d from e ()] at v
    exact lower f (by omega)
  intro p
  have k := enough (has F s (d/2))
  obtain ⟨A,B,ha,hb,z⟩ := lists h (show s+d ≤ n by omega)
  have u := card_sdiff_add_card_inter A B
  have t := (named (F := F) ha hb (show #(A \ B) = d by omega)).mpr
    (show _ ≤ Fintype.card (Fin n) by simpa using p)
  have q := (PairSets.iff ha hb).mp t
  rwa [Fintype.card_fin,z] at q

end FracDenom.RootDemand
