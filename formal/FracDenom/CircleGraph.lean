/-
The same graph lifts every fold. Each vertex contributes two readings
and a check, each with p vertices. All edges stay inside a block or
cross a single edge of the original graph.
-/
import FracDenom.CircleTree

open Finset SimpleGraph
namespace FracDenom.Rings

abbrev Vertex (V : Type) (p : ℕ) := V × Fin 3 × ZMod p

variable {V Ω : Type} {p k s t D : ℕ} [NeZero p] {F : SimpleGraph V}

inductive Link (p k : ℕ) [NeZero p] (F : SimpleGraph V) : Vertex V p → Vertex V p → Prop
| inside (v : V) (i : Fin 3) {x y} (a : (circle p k).Adj x y) :
    Link p k F (v,i,x) (v,i,y)
| same (v : V) (i : ℕ) (hi : outer p k i) {y} (a : (circle p k).Adj i y) :
    Link p k F (v,0,i) (v,1,y)
| checkX (v : V) {y} (a : (circle p k).Adj (left p k) y) :
    Link p k F (v,0,left p k) (v,2,y)
| checkY (v : V) {y} (a : (circle p k).Adj 0 y) :
    Link p k F (v,1,2) (v,2,y)
| extra (v : V) : Link p k F (v,1,left p k) (v,0,2)
| guide (v : V) (e : F.Adj v (parent F v)) :
    Link p k F (v,1,left p k) (parent F v,1,2)
| outside {v w : V} (e : F.Adj v w) (i : ℕ) (hi : outer p k i) {y} (a : (circle p k).Adj i y) :
    Link p k F (v,0,i) (w,0,y)
| conflict {v w : V} (e : F.Adj v w) :
    Link p k F (v,0,left p k) (w,1,2)

def graph (p k : ℕ) [NeZero p] (F : SimpleGraph V) : SimpleGraph (Vertex V p) :=
  SimpleGraph.fromRel (Link p k F)

variable {x y : Vertex V p}

lemma Link.adj (h : Link p k F x y) : (graph p k F).Adj x y := by
  refine (SimpleGraph.fromRel_adj ..).mpr ⟨?_,Or.inl h⟩
  cases h with
  | inside _ _ a => exact fun e => a.ne (congrArg (fun z => z.2.2) e)
  | outside e _ _ _ | guide _ e => exact fun h => e.ne (congrArg Prod.fst h)
  | _ => simp

lemma Link.base (h : Link p k F x y) : x.1 = y.1 ∨ F.Adj x.1 y.1 := by
  cases h with
  | outside e _ _ _ | guide _ e | conflict e => exact Or.inr e
  | _ => exact Or.inl rfl

lemma base (h : (graph p k F).Adj x y) : x.1 = y.1 ∨ F.Adj x.1 y.1 := by
  rcases (SimpleGraph.fromRel_adj ..).mp h with ⟨-,a | a⟩
  · exact a.base
  · exact a.base.imp Eq.symm Adj.symm

def copy (p k : ℕ) [NeZero p] (F : SimpleGraph V) (v : V) (i : Fin 3) :
    circle p k →g graph p k F where
  toFun x := (v,i,x)
  map_rel' := fun a => (Link.inside v i a).adj

def cut (f : Fold (graph p k F) Ω s) (v : V) (i : Fin 3) : Fold (circle p k) Ω s :=
  f.pull (copy p k F v i) (fun _ _ a => (copy p k F v i).map_rel a)

theorem order (p : ℕ) [NeZero p] (V : Type) [Fintype V] :
    Fintype.card (Vertex V p) = 3*p*Fintype.card V := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,ZMod.card,mul_comm]

theorem degree_at [Finite V] (x : Vertex V p) (k : ℕ)
    (hd : (F.neighborSet x.1).ncard ≤ D) :
    ((graph p k F).neighborSet x).ncard ≤ 3*p*(D+1)-1 := by
  have hs : insert x ((graph p k F).neighborSet x) ⊆
      (insert x.1 (F.neighborSet x.1)) ×ˢ (Set.univ : Set (Fin 3 × ZMod p)) := by
    intro y hy
    refine ⟨?_,Set.mem_univ _⟩
    rcases hy with rfl | hy
    · exact Set.mem_insert _ _
    · exact (base hy).imp Eq.symm id
  have he := Set.ncard_le_ncard hs
  rw [Set.ncard_insert_of_notMem (notMem_neighborSet_self _),Set.ncard_prod,
    Set.ncard_insert_of_notMem (notMem_neighborSet_self _),Set.ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,ZMod.card,mul_comm] at he
  have := he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hd 1))
  omega

theorem degree [Finite V] (p k : ℕ) [NeZero p] (hd : DegLE F D) :
    DegLE (graph p k F) (3*p*(D+1)-1) := fun x => degree_at x k (hd x.1)

variable (h : Ratio p k)
include h

theorem within (F : SimpleGraph V) (v : V) (i : Fin 3) (a b : ZMod p) :
    (graph p k F).Reachable (v,i,a) (v,i,b) :=
  Reachable.map (copy p k F v i) (connected h a b)

lemma block (F : SimpleGraph V) (v : V) (i : Fin 3) (a : ZMod p) :
    (graph p k F).Reachable (v,0,left p k) (v,i,a) := by
  fin_cases i
  · exact within h F _ _ _ _
  · exact ((within h F v 0 _ 2).trans (Link.extra v).adj.symm.reachable).trans (within h F _ _ _ _)
  · have ha := jump h (left p k) le_rfl (by have := h.room; omega)
    exact (Link.checkX v ha).adj.reachable.trans (within h F _ _ _ _)

lemma along {v w : V} (e : F.Reachable v w) :
    (graph p k F).Reachable (v,0,left p k) (w,0,left p k) := by
  obtain ⟨path⟩ := e
  induction path with
  | nil => exact .rfl
  | cons a _ ih =>
    exact ((Link.conflict a).adj.reachable.trans (block h F _ _ _).symm).trans ih

theorem graph_connected (hc : F.Connected) : (graph p k F).Connected := by
  obtain ⟨v⟩ := hc.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(v,0,left p k),?_⟩
  rintro ⟨w,i,a⟩
  exact (along h (hc v w)).trans (block h F w i a)

end FracDenom.Rings
