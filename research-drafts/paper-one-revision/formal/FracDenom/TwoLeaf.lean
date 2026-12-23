/-
A fresh leaf. We also use this operation on the indexing tree
when adjoining a bag that contains the two old terminals.
-/
import FracDenom.TwoRise

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {x y i : V}

def inc (V : Type) : V ↪ Option V := ⟨some,Option.some_injective V⟩

def leaf (G : SimpleGraph V) (i : V) := G.map (inc V) ⊔ edge none (some i)

@[simp] theorem old : (leaf G i).Adj (some x) (some y) ↔ G.Adj x y := by
  rw [leaf,sup_adj,map_adj]; simp [inc,edge_adj]

@[simp] theorem tip : (leaf G i).Adj none (some x) ↔ i = x := by
  rw [leaf,sup_adj,map_adj]; simp [inc,edge_adj,eq_comm]

@[simp] theorem at_tip : (leaf G i).Adj (some x) none ↔ i = x := by
  rw [adj_comm,tip]

def embed (G : SimpleGraph V) (i : V) : G →g leaf G i where
  toFun := some
  map_rel' e := old.mpr e

theorem leaf_connected (hc : G.Connected) (i : V) : (leaf G i).Connected := by
  have h (x : Option V) : (leaf G i).Reachable (some i) x := by
    cases x with
    | none => exact (at_tip.mpr rfl).reachable
    | some x => exact (hc.preconnected i x).map (embed _ _)
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

theorem leaf_tree [Fintype V] (h : G.IsTree) (i : V) : (leaf G i).IsTree := by
  classical
  refine isTree_iff_connected_and_card.mpr ⟨leaf_connected h.connected i,?_⟩
  have he : ¬(G.map (inc V)).Adj none (some i) := by rw [map_adj]; simp [inc]
  unfold leaf
  rw [Nat.card_eq_fintype_card,← edgeFinset_card,
    card_edgeFinset_sup_edge _ he (by simp),card_edgeFinset_map,h.card_edgeFinset,
    Nat.card_eq_fintype_card,Fintype.card_option]

theorem leaf_subset {A : Set V} {B : Set (Option V)}
    (h : (G.induce A).Preconnected)
    (hs : ∀ v, some v ∈ B ↔ v ∈ A) (hn : none ∈ B → i ∈ A) :
    ((leaf G i).induce B).Preconnected := by
  let f : G.induce A →g (leaf G i).induce B := {
    toFun := fun v => ⟨some v.1,(hs _).mpr v.2⟩
    map_rel' := fun e => old.mpr e }
  have reach (x : B) : ∃ a, ((leaf G i).induce B).Reachable x (f a) := by
    rcases x with ⟨_|v,hx⟩
    · exact ⟨⟨i,hn hx⟩,Adj.reachable (show (leaf G i).Adj none (some i) from tip.mpr rfl)⟩
    · exact ⟨⟨v,(hs v).mp hx⟩,Reachable.rfl⟩
  intro x y
  obtain ⟨a,ha⟩ := reach x
  obtain ⟨b,hb⟩ := reach y
  exact (ha.trans ((h a b).map f)).trans hb.symm

end FracDenom.Two
