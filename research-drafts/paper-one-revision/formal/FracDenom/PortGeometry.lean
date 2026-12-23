/-
The closed neighborhoods of different first roots are triangles with no
edges between them. This is what lets all marks be adjusted in parallel.
-/
import FracDenom.Fold
import FracDenom.DirectDegree

open SimpleGraph Finset
set_option linter.unusedSectionVars false

namespace FracDenom

/-- Closed-neighborhood membership. -/
def Touch {V : Type} (G : SimpleGraph V) (v x : V) : Prop := v = x ∨ G.Adj v x

structure Ports {V I : Type} (G : SimpleGraph V) (a : V) (b : I → V) : Prop where
  left : TriangleAt G a
  right : ∀ i, TriangleAt G (b i)
  clique : ∀ i u v, G.Adj (b i) u → G.Adj (b i) v → u ≠ v → G.Adj u v
  away : ∀ i, ¬ Touch G (b i) a
  apart : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃x y⦄, Touch G (b i) x → Touch G (b j) y → ¬ Touch G x y

namespace Ports
variable {V I J : Type} {G : SimpleGraph V} {a : V} {b : I → V}

lemma injective (h : Ports G a b) : Function.Injective b := by
  intro i j he
  by_contra hne
  exact h.apart hne (Or.inl rfl) (Or.inl rfl) (Or.inl he)

lemma restrict (h : Ports G a b) {v : J → I} (hv : Function.Injective v) :
    Ports G a (b ∘ v) :=
  ⟨h.left,fun j => h.right (v j),fun j => h.clique (v j),fun j => h.away (v j),
    fun _ _ ne => h.apart (hv.ne ne)⟩

end Ports

namespace PortChain
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma first_triangle (v : V) (hn : ∃ w, G.Adj v w) : TriangleAt (graph G) (first G v) := by
  let i : Fin (slots G v) := ⟨0,slots_pos G v hn⟩
  exact ⟨cell G v i 1,cell G v i 2,
    root_adj_cell G v i 1 (by decide) 0 (Or.inl rfl),
    root_adj_cell G v i 2 (by decide) 0 (Or.inl rfl),cell_adj_cell G v i 1 2 (by decide)⟩

lemma first_cases {v : V} {x : Vertex G} (h : (graph G).Adj (first G v) x) :
    ∃ i : Fin (slots G v), i.val = 0 ∧ ∃ a, a ≠ (0 : Fin 3) ∧ x = cell G v i a := by
  obtain ⟨_,hr|hr⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp (root_rel G v 0 hr)
    refine ⟨i,?_,?_⟩
    · rcases (Finset.mem_filter.mp hi).2 with hi | hi <;>
        have he := congrArg Fin.val hi <;> simp at he
      exact he.symm
    · rcases Finset.mem_insert.mp hx with h | h
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,Finset.mem_singleton.mp h⟩
  · exact (not_rel_root G v 0 x hr).elim

lemma first_clique {v : V} {x y : Vertex G} (hx : (graph G).Adj (first G v) x)
    (hy : (graph G).Adj (first G v) y) (hne : x ≠ y) : (graph G).Adj x y := by
  obtain ⟨i,hi,c,_,rfl⟩ := first_cases G hx
  obtain ⟨j,hj,d,_,rfl⟩ := first_cases G hy
  obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
  exact cell_adj_cell G v i c d (fun h => hne (by rw [h]))

lemma touch_first {v : V} {x : Vertex G} (h : Touch (graph G) (first G v) x) :
    x.1 = v ∧ ∀ w j, x ≠ terminal G w j := by
  rcases h with rfl | h
  · exact ⟨rfl,fun _ _ => root_ne_cell G _ _ _ _ _⟩
  obtain ⟨i,_,c,hc,rfl⟩ := first_cases G h
  refine ⟨rfl,fun w j he => ?_⟩
  obtain rfl : v = w := congrArg Sigma.fst he
  exact hc ((cell_eq_cell G v i j c 0).mp he).2

lemma rel_local {x y : Vertex G} (hx : ∀ w j, x ≠ terminal G w j) (h : Rel G x y) :
    x.1 = y.1 := by
  rcases h with ⟨v,i,a,_,(rfl|rfl),rfl⟩ | ⟨v,i,a,b,_,rfl,rfl⟩ | ⟨v,w,h,he,_⟩
  · rfl
  · rfl
  · rfl
  · exact (hx _ _ he).elim

lemma first_apart {v w : V} (hne : v ≠ w) {x y : Vertex G}
    (hx : Touch (graph G) (first G v) x) (hy : Touch (graph G) (first G w) y) :
    ¬ Touch (graph G) x y := by
  obtain ⟨h1,hx'⟩ := touch_first G hx
  obtain ⟨h2,hy'⟩ := touch_first G hy
  intro h
  apply hne
  rw [← h1,← h2]
  rcases h with rfl|h
  · rfl
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h|h
  · exact rel_local G hx' h
  · exact (rel_local G hy' h).symm

theorem ports {I : Type} (a : V) (b : I → V) (hne : ∀ v, ∃ w, G.Adj v w)
    (hb : Function.Injective b) (hab : ∀ i, b i ≠ a) :
    Ports (graph G) (first G a) (fun i => first G (b i)) :=
  ⟨first_triangle G a (hne a),fun i => first_triangle G (b i) (hne _),
    fun _ _ _ => first_clique G,fun i => first_apart G (hab i) (Or.inl rfl) (Or.inl rfl),
    fun _ _ h _ _ => first_apart G (hb.ne h)⟩

end PortChain
end FracDenom
