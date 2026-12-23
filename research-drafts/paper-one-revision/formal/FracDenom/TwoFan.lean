/-
One fixed odd cycle forces every numerator. A chord from the first
mark lies in a bag of a fan based at that mark.
-/
import FracDenom.TwoArc

open Finset
open SimpleGraph hiding cycleGraph
open scoped Fin.NatCast
namespace FracDenom.Two

open FracDenom.CliqueSumOuterplanar (cycleGraph oddCycle_chi_f)

variable {V : Type} {G H : SimpleGraph V} {n k : ℕ}

theorem apex (h : PathwidthLE G k) (x : V)
    (hh : ∀ ⦃i j⦄, H.Adj i j → G.Adj i j ∨ i = x ∨ j = x) :
    PathwidthLE H (k+1) := by
  classical
  obtain ⟨t,D,he,hD⟩ := h
  refine ⟨t,⟨D.tree,D.isTree,fun i => insert x (D.bag i),fun v => ?_,fun u v huv => ?_,
    fun v => ?_⟩,he,fun i => (card_insert_le _ _).trans (Nat.succ_le_succ (hD i))⟩
  · obtain ⟨i,hi⟩ := D.vertex v
    exact ⟨i,mem_insert_of_mem hi⟩
  · rcases hh huv with e|rfl|rfl
    · obtain ⟨i,hu,hv⟩ := D.edge u v e
      exact ⟨i,mem_insert_of_mem hu,mem_insert_of_mem hv⟩
    · obtain ⟨i,hi⟩ := D.vertex v
      exact ⟨i,mem_insert_self _ _,mem_insert_of_mem hi⟩
    · obtain ⟨i,hi⟩ := D.vertex u
      exact ⟨i,mem_insert_of_mem hi,mem_insert_self _ _⟩
  · by_cases hv : v = x
    · subst hv
      have : {i | v ∈ insert v (D.bag i)} = Set.univ := by ext i; simp
      rw [this]
      exact (induceUnivIso D.tree).preconnected_iff.2 D.isTree.1.preconnected
    · have : {i | v ∈ insert x (D.bag i)} = {i | v ∈ D.bag i} := by ext i; simp [hv]
      rw [this]; exact D.connected v

theorem line (hn : 0 < n) : PathwidthLE (pathGraph n) 1 := by
  let d : Strip (pathGraph n) n 1 := {
    col := Fin.val
    small := fun i => i.isLt
    size := fun j => by
      simpa using Strip.fibers (@Fin.val n) (fun _ => ()) (fun _ _ e _ => Fin.ext e) j
    edge := by
      intro i j he
      rw [pathGraph_adj] at he
      omega }
  exact d.pathwidth hn

theorem fan [NeZero n] (hn : 1 < n) (j : Fin n) :
    PathwidthLE (cycleGraph n ⊔ edge 0 j) 2 := by
  apply apex (line (by omega : 0 < n)) 0
  have inc (i : Fin n) : (pathGraph n).Adj i (i+1) ∨ i+1 = 0 := by
    have ho : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
    by_cases h : i.val+1 < n
    · left; rw [pathGraph_adj,Fin.val_add,ho,Nat.mod_eq_of_lt h]; omega
    · right; apply Fin.ext
      rw [Fin.val_add,ho,show i.val+1 = n by omega,Nat.mod_self]; rfl
  intro i k he
  rcases he with h|h
  · rcases h.2 with rfl|rfl
    · exact (inc i).imp_right Or.inr
    · exact (inc k).imp Adj.symm Or.inl
  · rcases (edge_adj .. |>.mp h).1 with ⟨h₁,_⟩|⟨_,h₂⟩
    · exact .inr (.inl h₁)
    · exact .inr (.inr h₂)

theorem upper {p q : ℕ} (hq : 0 < q) (hp : p ≤ q) :
    ∃ j, PathwidthLE (cycleGraph (2*q+1) ⊔ edge 0 j) 2 ∧
      Forces (cycleGraph (2*q+1)) 0 j q p := by
  refine ⟨0+((2*(q-p):ℕ):Fin (2*q+1)),fan (by omega : 1 < 2*q+1) _,?_⟩
  intro f hf
  exact ((cycle_arcs hq hp 0).force f hq hp
    (hf.trans (by simpa using oddCycle_chi_f q hq))).2.2

end FracDenom.Two
