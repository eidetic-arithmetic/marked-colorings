/-
A graph drawn in columns of bounded size with edges confined to
equal or neighboring columns has a two-column path decomposition.
-/
import FracDenom.TreeDecomp

open SimpleGraph Finset
namespace FracDenom

variable {V : Type} {G H : SimpleGraph V} {t w n : ℕ}

theorem TreewidthLE.mono (e : TreewidthLE G t) (h : H ≤ G) : TreewidthLE H t := by
  obtain ⟨I,i,d,hb⟩ := e
  exact ⟨I,i,⟨d.tree,d.isTree,d.bag,d.vertex,fun u v a => d.edge u v (h a),d.connected⟩,hb⟩

def PathwidthLE (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (k : ℕ) (D : TreeDecomp G (Fin k)), D.tree = pathGraph k ∧ ∀ i, (D.bag i).card ≤ t + 1

theorem PathwidthLE.width (e : PathwidthLE G t) : TreewidthLE G t := by
  obtain ⟨k,D,_,h⟩ := e
  exact ⟨Fin k,inferInstance,D,h⟩

theorem PathwidthLE.mono (e : PathwidthLE G t) (h : H ≤ G) : PathwidthLE H t := by
  obtain ⟨k,d,he,hb⟩ := e
  exact ⟨k,⟨d.tree,d.isTree,d.bag,d.vertex,fun u v a => d.edge u v (h a),d.connected⟩,he,hb⟩

theorem PathwidthLE.sup_edge [DecidableEq V]
    (h : PathwidthLE G t) (x y : V) : PathwidthLE (G ⊔ SimpleGraph.edge x y) (t + 1) := by
  obtain ⟨k,D,he,hD⟩ := h
  refine ⟨k, ⟨D.tree, D.isTree, fun i => insert x (D.bag i), fun v => ?_, fun u v huv => ?_,
    fun v => ?_⟩, he, fun i => (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hD i))⟩
  · obtain ⟨i, hi⟩ := D.vertex v
    exact ⟨i, Finset.mem_insert_of_mem hi⟩
  · rcases huv with huv | huv
    · obtain ⟨i, hu, hv⟩ := D.edge u v huv
      exact ⟨i, Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv⟩
    · obtain ⟨i, hi⟩ := D.vertex y
      rcases ((SimpleGraph.edge_adj ..).1 huv).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hi⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _⟩
  · by_cases hv : v = x
    · subst hv
      have : {i | v ∈ insert v (D.bag i)} = Set.univ := by ext i; simp
      rw [this]
      exact (SimpleGraph.induceUnivIso D.tree).preconnected_iff.2 D.isTree.1.preconnected
    · have : {i | v ∈ insert x (D.bag i)} = {i | v ∈ D.bag i} := by ext i; simp [hv]
      rw [this]; exact D.connected v

variable [Fintype V]

structure Strip (G : SimpleGraph V) (n w : ℕ) where
  col : V → ℕ
  small : ∀ x, col x < n
  size : ∀ j, (univ.filter fun x => col x = j).card ≤ w
  edge : ∀ ⦃x y⦄, G.Adj x y → col x ≤ col y+1

namespace Strip

theorem pathwidth (d : Strip G n w) (hn : 0 < n) : PathwidthLE G (2*w-1) := by
  classical
  let B (j : ℕ) := univ.filter fun x => d.col x = j
  let A (i : Fin n) := B i.val ∪ B (i.val+1)
  have hA (i : Fin n) (x : V) : x ∈ A i ↔ d.col x = i.val ∨ d.col x = i.val+1 := by
    simp [A,B]
  refine ⟨n,⟨pathGraph n,isTree_pathGraph.mpr hn.ne',A,?_,?_,?_⟩,rfl,?_⟩
  · intro x
    exact ⟨⟨_,d.small x⟩,(hA _ x).mpr (Or.inl rfl)⟩
  · intro x y h
    have := d.edge h
    have := d.edge h.symm
    let i : Fin n := ⟨min (d.col x) (d.col y),lt_of_le_of_lt (min_le_left ..) (d.small x)⟩
    exact ⟨i,(hA i x).mpr (by unfold i; simp only; omega),
      (hA i y).mpr (by unfold i; simp only; omega)⟩
  · intro x i j
    by_cases he : i.val.val = j.val.val
    · rw [show i = j from Subtype.ext (Fin.ext he)]
    refine Adj.reachable ?_
    change (pathGraph n).Adj i.val j.val
    rw [pathGraph_adj]
    have := (hA i.val x).mp i.property
    have := (hA j.val x).mp j.property
    omega
  · intro i
    exact (card_union_le ..).trans
      ((Nat.add_le_add (d.size _) (d.size _)).trans (by omega))

theorem width (d : Strip G n w) (hn : 0 < n) : TreewidthLE G (2*w-1) := (d.pathwidth hn).width

variable {P : Type} [Fintype P]

theorem fibers (f : V → ℕ) (c : V → P)
    (h : ∀ x y, f x = f y → c x = c y → x = y) (j : ℕ) :
    (univ.filter fun x => f x = j).card ≤ Fintype.card P := by
  classical
  rw [← card_univ (α := P)]
  apply card_le_card_of_injOn c (fun _ _ => mem_univ _)
  intro x hx y hy e
  exact h x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e

end Strip
end FracDenom
