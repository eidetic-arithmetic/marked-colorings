/-
Adding false twins preserves all palette prices. Only the neighbors
of the copied vertex gain degree. This lets us keep an exact order
while retaining connectivity and all the circular frames.
-/
import FracDenom.AppendTriangle
import FracDenom.FoldPrice

open SimpleGraph
namespace FracDenom

lemma Retracts.price {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : Retracts G H) (s : ℕ) : foldPrice H s = foldPrice G s :=
  le_antisymm ((e.fold ..).mpr (foldPrice.has _ _)).bound
    ((e.fold ..).mp (foldPrice.has _ _)).bound

namespace Twins
variable {V : Type} {G : SimpleGraph V} {a b : V} {d m : ℕ}

def collapse (a : V) (m : ℕ) : V ⊕ Fin m → V := Sum.elim id (fun _ => a)

def graph (G : SimpleGraph V) (a : V) (m : ℕ) := G.comap (collapse a m)

def ins (G : SimpleGraph V) (a : V) (m : ℕ) : G →g graph G a m :=
  ⟨Sum.inl,fun e => e⟩

theorem retract (G : SimpleGraph V) (a : V) (m : ℕ) : Retracts G (graph G a m) :=
  ⟨ins G a m,⟨collapse a m,fun e => e⟩,fun _ => rfl⟩

theorem connected (hc : G.Connected) (ha : G.Adj a b) (m : ℕ) :
    (graph G a m).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl b,?_⟩
  rintro (v|i)
  · exact Reachable.map (ins G a m) (hc b v)
  · exact (show (graph G a m).Adj (Sum.inl b) (Sum.inr i) from ha.symm).reachable

theorem degree [Finite V] (hd : DegLE G d)
    (he : ∀ v, G.Adj a v → (G.neighborSet v).ncard + m ≤ d) : DegLE (graph G a m) d := by
  intro x
  let v := collapse a m x
  let A := (Sum.inl : V → V ⊕ Fin m) '' (G.neighborSet v)
  let B := (Sum.inr : Fin m → V ⊕ Fin m) '' Set.univ
  have hA : A.ncard ≤ (G.neighborSet v).ncard := Set.ncard_image_le
  have hB : B.ncard ≤ m := by
    unfold B
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
  by_cases h : G.Adj a v
  · have hs : (graph G a m).neighborSet x ⊆ A ∪ B := by
      rintro (u|i) hu
      · exact Or.inl ⟨u,hu,rfl⟩
      · exact Or.inr ⟨i,Set.mem_univ _,rfl⟩
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add hA hB).trans (he v h)))
  · have hs : (graph G a m).neighborSet x ⊆ A := by
      rintro (u|i) hu
      · exact ⟨u,hu,rfl⟩
      · exact (h (show G.Adj v a from hu).symm).elim
    exact (Set.ncard_le_ncard hs).trans (hA.trans (hd v))

end Twins
end FracDenom
