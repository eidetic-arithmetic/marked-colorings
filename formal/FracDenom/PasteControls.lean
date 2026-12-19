/-
Optional edges and untouched terminals on the first side of a paste.
-/
import FracDenom.PasteWide

open SimpleGraph
namespace FracDenom.Paste
open Diagram

variable {V W M J : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    {a : M → V} (ha : Function.Injective a) {b : M → W} (hb : Function.Injective b)
    {e : J → V × V}

theorem plus (b : M → W) (x y : V) :
    graph (G ⊔ edge x y) H ha b =
      graph G H ha b ⊔ edge (left V b x) (left V b y) := by
  unfold graph
  rw [sup_right_comm]
  congr 1
  refine le_antisymm (Girth.embed_extra ..) (sup_le
    (Girth.embed_mono _ le_sup_left) ((edge_le_iff _).mpr ?_))
  rcases eq_or_ne x y with he|he
  · exact Or.inl (by rw [he])
  exact Or.inr (map_adj_apply.mpr (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩)))

def keys (b : M → W) (e : J → V × V) (j : J) :=
  (left V b (e j).1,left V b (e j).2)

theorem switch (b : M → W) (e : J → V × V) (T : Finset J) :
    graph (select G e T) H ha b = select (graph G H ha b) (keys b e) T := by
  classical
  induction T using Finset.induction with
  | empty => rw [select_empty,select_empty]
  | insert j T _ ih =>
    rw [select_insert,select_insert,plus,ih]
    rfl

theorem endpoint_key (b : M → W) (e : J → V × V) (j : J × Bool) :
    endpoint (keys b e) j = left V b (endpoint e j) := by
  rcases j with ⟨j,_|_⟩ <;> rfl

include hb in
theorem untouched {x y : V} (hx : ∀ i, x ≠ a i) (h : ¬G.Adj x y) :
    ¬ (graph G H ha b).Adj (left V b x) (left V b y) := by
  rintro (e|e)
  · exact h (map_adj_apply.mp e)
  obtain ⟨u,v,_,he,_⟩ := (map_adj (right ha b) _ _ _).mp e
  obtain ⟨i,rfl⟩ : u ∈ Set.range b := by
    by_contra hh; exact apart ha hh he.symm
  rw [meet ha hb] at he
  exact hx i ((left V b).injective he.symm)

include hb in
theorem optional (ho : Optional G e) (hp : ∀ j i, (e j).1 ≠ a i) :
    Optional (graph G H ha b) (keys b e) := by
  refine ⟨fun i j he => ?_,fun j => untouched G H ha hb (hp j) (ho.absent j)⟩
  rw [endpoint_key,endpoint_key] at he
  exact ho.independent ((left V b).injective he)

end FracDenom.Paste
