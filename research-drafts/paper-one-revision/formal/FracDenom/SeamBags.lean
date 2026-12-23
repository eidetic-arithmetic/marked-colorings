/-
A partial tree decomposition may omit vertices. The bags holding
an omitted vertex induce the empty graph. This permits growing a
decomposition by one bag at a time on a fixed ambient vertex type.
-/
import FracDenom.Seam
import FracDenom.TwoLeaf

open SimpleGraph Finset
namespace FracDenom.Seam

structure Bags (V : Type) (t : ℕ) where
  node : Type
  finite : Fintype node
  tree : SimpleGraph node
  isTree : tree.IsTree
  bag : node → Finset V
  size : ∀ i, (bag i).card ≤ t+1
  connected : ∀ v, (tree.induce {i | v ∈ bag i}).Preconnected

attribute [instance] Bags.finite

variable {V U W : Type} {t : ℕ}

namespace Bags

def Holds (D : Bags V t) (x y : V) := ∃ i, x ∈ D.bag i ∧ y ∈ D.bag i

def Covers (D : Bags V t) (G : SimpleGraph U) (f : U → V) :=
  ∀ ⦃x y⦄, x = y ∨ G.Adj x y → D.Holds (f x) (f y)

def Keeps (D E : Bags V t) := ∀ ⦃x y⦄, D.Holds x y → E.Holds x y

theorem Keeps.trans {D E F : Bags V t} (h : D.Keeps E) (g : E.Keeps F) : D.Keeps F :=
  fun _ _ a => g (h a)

theorem Covers.width {G : SimpleGraph V} {D : Bags V t} (h : D.Covers G id) :
    TreewidthLE G t := by
  refine ⟨D.node,D.finite,⟨D.tree,D.isTree,D.bag,?_,fun _ _ e => h (.inr e),D.connected⟩,D.size⟩
  intro x
  obtain ⟨i,hi,_⟩ := h (x := x) (.inl rfl)
  exact ⟨i,hi⟩

theorem lift {G : SimpleGraph U} (h : TreewidthLE G t) (f : U ↪ V) :
    ∃ D : Bags V t, D.Covers G f ∧ ∀ i x, x ∈ D.bag i → ∃ u, f u = x := by
  classical
  obtain ⟨ι,fo,D,hD⟩ := h
  let b (i) := (D.bag i).map f
  have hb (i : ι) (x : U) : f x ∈ b i ↔ x ∈ D.bag i := mem_map' f
  have hc (v : V) : (D.tree.induce {i | v ∈ b i}).Preconnected := by
    by_cases e : ∃ x, f x = v
    · obtain ⟨x,rfl⟩ := e
      have he : {i | f x ∈ b i} = {i | x ∈ D.bag i} := Set.ext fun i => hb i x
      rw [he]; exact D.connected x
    have he : {i | v ∈ b i} = ∅ := by
      ext i
      refine iff_of_false (fun h => ?_) (by simp)
      obtain ⟨x,_,hx⟩ := mem_map.mp h
      exact e ⟨x,hx⟩
    rw [he]; exact Preconnected.of_subsingleton
  refine ⟨⟨ι,fo,D.tree,D.isTree,b,fun i => by simp [b,hD i],hc⟩,?_,?_⟩
  · rintro x y (rfl|e)
    · obtain ⟨i,hi⟩ := D.vertex x
      exact ⟨i,(hb _ _).mpr hi,(hb _ _).mpr hi⟩
    obtain ⟨i,hi,hj⟩ := D.edge _ _ e
    exact ⟨i,(hb _ _).mpr hi,(hb _ _).mpr hj⟩
  · intro i x h
    obtain ⟨u,_,hu⟩ := mem_map.mp h
    exact ⟨u,hu⟩

theorem grow (D : Bags V t) (i : D.node) (S : Finset V) (hs : S.card ≤ t+1)
    (h : ∀ x ∈ S, ∀ j, x ∈ D.bag j → x ∈ D.bag i) :
    ∃ E : Bags V t, D.Keeps E ∧ (∃ j, E.bag j = S) ∧
      (∀ j, ∃ l, E.bag l = D.bag j) ∧
      ∀ j, E.bag j = S ∨ ∃ l, E.bag j = D.bag l := by
  let b : Option D.node → Finset V
    | none => S
    | some j => D.bag j
  have hc (v : V) : ((Two.leaf D.tree i).induce {j | v ∈ b j}).Preconnected := by
    by_cases he : ∃ j, v ∈ D.bag j
    · obtain ⟨j,hj⟩ := he
      exact Two.leaf_subset (D.connected v) (fun _ => Iff.rfl) fun hv => h v hv j hj
    have hh : {j | v ∈ b j} ⊆ {none} := by
      rintro (_|j) h'
      · rfl
      exact (he ⟨j,h'⟩).elim
    have : Subsingleton {j // v ∈ b j} :=
      ⟨fun x y => Subtype.ext ((show x.val = none from hh x.property).trans
        (show y.val = none from hh y.property).symm)⟩
    exact Preconnected.of_subsingleton
  refine ⟨⟨Option D.node,inferInstance,Two.leaf D.tree i,Two.leaf_tree D.isTree i,b,?_,hc⟩,?_,
    ⟨none,rfl⟩,fun j => ⟨some j,rfl⟩,?_⟩
  · rintro (_|j)
    · exact hs
    exact D.size j
  · rintro x y ⟨j,hx,hy⟩
    exact ⟨some j,hx,hy⟩
  · rintro (_|j)
    · exact .inl rfl
    exact .inr ⟨j,rfl⟩

def single (S : Finset V) (h : S.card ≤ t+1) : Bags V t :=
  ⟨Unit,inferInstance,⊥,IsTree.of_subsingleton,fun _ => S,fun _ => h,
    fun _ => Preconnected.of_subsingleton⟩

end Bags
end FracDenom.Seam
