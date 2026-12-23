/-
Keep the three vertices that will be replaced separate from
the degree calculation. Each remaining vertex sees at most
two matchings and one spoke in addition to its old neighbors.
-/
import FracDenom.ParityWrite

open Finset SimpleGraph
namespace FracDenom.Parity
open Diagram
variable {V I : Type} {j D : ℕ} {G : SimpleGraph V} {x y : V}

theorem connected (h : G.Connected) (x y : V) (j : ℕ) : (core G x y j).Connected := by
  let φ : G →g core G x y j := ⟨old j,fun e => old_adj e x y⟩
  have fromHub (a : Vertex V j) : (core G x y j).Reachable none a := by
    rcases a with _|v|⟨i,_|_⟩
    · exact .rfl
    · exact (hub_even G x y (0 : Fin (j+1))).reachable.trans (Reachable.map φ (h x v))
    · simpa only [odd_prev,left] using (hub_odd G x y i.castSucc).reachable
    · simpa only [even_next,right] using (hub_even G x y i.succ).reachable
  exact ⟨fun a b => (fromHub a).symm.trans (fromHub b)⟩

lemma matching [Finite V] {e : I → V × V} (he : Function.Injective (endpoint e)) (A : Finset I) :
    DegLE (links e A) 1 := by
  have hx {x y} (h : (links e A).Adj x y) :
      ∃ p : I × Bool, x = endpoint e p ∧ y = endpoint e (p.1,!p.2) := by
    obtain ⟨i,_,hi⟩ := h
    rcases ((edge_adj ..).mp hi).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(i,false),rfl,rfl⟩
    · exact ⟨(i,true),rfl,rfl⟩
  intro x
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro a ha b hb
  obtain ⟨i,h₁,rfl⟩ := hx ha
  obtain ⟨k,h₂,rfl⟩ := hx hb
  rw [he (h₁.symm.trans h₂)]

lemma spoke_degree [Finite V] {v : Vertex V j} (hv : v ≠ none) (x y : V) :
    ((links (spokes x y) univ).neighborSet v).ncard ≤ 1 := by
  have hu (a) (h : (links (spokes x y) univ).Adj v a) : a = none := by
    obtain ⟨i,_,hi⟩ := h
    rcases ((edge_adj ..).mp hi).1 with ⟨he,_⟩|⟨_,he⟩
    · exact (hv he).elim
    · exact he
  exact Set.ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb =>
    (hu _ ha).trans (hu _ hb).symm

def allOn (G : SimpleGraph V) (x y : V) (j : ℕ) :=
  Diagram.select (core G x y j) (pairs V) univ

theorem limited [Fintype V] (h : DegLE G D) (ha : x ≠ y) (v : Vertex V j) (hv : v ≠ none) :
    ((allOn G x y j).neighborSet v).ncard ≤ D+3 := by
  simp only [allOn,Diagram.select,core,neighborSet_sup]
  rw [show D+3 = D+1+1+1 by omega]
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add
    ((Set.ncard_union_le ..).trans (Nat.add_le_add
      ((Set.ncard_union_le ..).trans (Nat.add_le_add (DegLE.map (old j) h _)
        (matching (apart ha) _ _)))
      (spoke_degree hv x y))) (matching pairs_inj _ _))

theorem card_vertex [Fintype V] (j : ℕ) :
    Fintype.card (Vertex V j) = Fintype.card V + j*2 + 1 := by
  simp [Vertex]

end FracDenom.Parity
