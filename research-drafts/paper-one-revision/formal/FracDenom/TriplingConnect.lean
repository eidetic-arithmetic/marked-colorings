/-
Every row meets the center, and two triples have a common neighbor.
-/
import FracDenom.TriplingSize

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}

theorem away (h : 9 ≤ n) (p : T.card ≤ 6) :
    ∃ A : Block n, Disjoint T A.val := by
  obtain ⟨S,i,j⟩ := exists_subset_card_eq (show 3 ≤ (univ \ T).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega)
  exact ⟨⟨S,mem_powersetCard.mpr ⟨subset_univ _,j⟩⟩,Disjoint.mono_right i sdiff_disjoint.symm⟩

theorem centers (h : 9 ≤ n) (w : x = y ∨ G.Adj x y) (A B : Block n) :
    (graph C G r).Reachable (x,.inl A) (y,.inl B) := by
  obtain ⟨L,i⟩ := away h ((card_union_le A.val B.val).trans
    (by rw [size A.property,size B.property]))
  have p : (graph C G r).Adj (x,.inl A) (x,.inl L) :=
    ⟨Or.inl rfl,Disjoint.mono_left subset_union_left i⟩
  have q : (graph C G r).Adj (x,.inl L) (y,.inl B) :=
    ⟨w,(Disjoint.mono_left subset_union_right i).symm⟩
  exact p.reachable.trans q.reachable

theorem local_reach (h : 9 ≤ n) (A : Block n) (i : Cell C) :
    (graph C G r).Reachable (x,.inl A) (x,i) := by
  rcases i with B|w
  · exact centers h (.inl rfl) A B
  obtain ⟨L,j⟩ := away h ((card_union_le w.1.val w.2.2.val).trans
    (by rw [size w.1.property,size w.2.2.property]; decide))
  have p : (graph C G r).Adj (x,.inl L) (x,.inr w) :=
    ⟨rfl,Disjoint.mono_left subset_union_right j,.inl (Disjoint.mono_left subset_union_left j)⟩
  exact (centers h (.inl rfl) A L).trans p.reachable

theorem connected (h : 9 ≤ n) (u : G.Connected) (r : V) (C : Finset (Fin n)) :
    (graph C G r).Connected := by
  obtain ⟨A,_⟩ := away h (T:=∅) (by simp)
  have along (x y : V) (p : G.Walk x y) :
      (graph C G r).Reachable (x,.inl A) (y,.inl A) := by
    induction p with
    | nil => exact .rfl
    | cons e _ ih => exact (centers h (.inr e) A A).trans ih
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(r,.inl A),?_⟩
  rintro ⟨x,i⟩
  exact (along r x (u r x).some).trans (local_reach h A i)

end FracDenom.Tripling
