/-
A path decomposition with two ends in the last bag.
-/
import FracDenom.Strip
import FracDenom.Seam

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
variable {l k w : ℕ}

structure Line (G : SimpleGraph V) (l w : ℕ) where
  bag : ℕ → Finset V
  small : ∀ i ≤ l, #(bag i) ≤ w + 1
  holds : ∀ u v, u = v ∨ G.Adj u v → ∃ i ≤ l, u ∈ bag i ∧ v ∈ bag i
  along : ∀ u i j k, i ≤ j → j ≤ k → k ≤ l → u ∈ bag i → u ∈ bag k → u ∈ bag j

namespace Line

theorem width (d : Line G l w) : PathwidthLE G w := by
  let A (i : Fin (l+1)) := d.bag i.val
  refine ⟨l+1,⟨pathGraph (l+1),isTree_pathGraph.mpr (by omega),A,?_,?_,?_⟩,rfl,
    fun i => d.small _ (by omega)⟩
  · intro x
    obtain ⟨i,h,hx,_⟩ := d.holds x x (.inl rfl)
    exact ⟨⟨i,by omega⟩,hx⟩
  · intro x y h
    obtain ⟨i,hi,hx,hy⟩ := d.holds x y (.inr h)
    exact ⟨⟨i,by omega⟩,hx,hy⟩
  · intro x i j
    let S : Set (Fin (l+1)) := {k | x ∈ A k}
    have inc (u v : S) (h : u.val.val ≤ v.val.val) :
        ((pathGraph (l+1)).induce S).Reachable u v := by
      suffices ∀ r, u.val.val ≤ r → ∀ t : S, t.val.val = r →
          ((pathGraph (l+1)).induce S).Reachable u t by
        exact this _ h _ rfl
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        intro t ht
        rw [show t = u from Subtype.ext (Fin.ext ht)]
      | succ r hr ih =>
        intro t ht
        let z : S := ⟨⟨r,by omega⟩,
          d.along x _ r _ hr (by omega) (by omega) u.property t.property⟩
        refine (ih z rfl).trans (Adj.reachable ?_)
        change (pathGraph (l+1)).Adj z.val t.val
        exact (pathGraph_adj ..).mpr (Or.inl ht.symm)
    rcases le_total i.val.val j.val.val with h|h
    · exact inc i j h
    · exact (inc j i h).symm

def Ends (d : Line G l w) (a b : V) := a ∈ d.bag l ∧ b ∈ d.bag l

theorem finish (d : Line G l w) (h : d.Ends a b) :
    PathwidthLE (G ⊔ edge a b) w := by
  apply width (l := l)
  refine ⟨d.bag,d.small,?_,d.along⟩
  rintro u v (rfl|adj|adj)
  · exact d.holds _ _ (.inl rfl)
  · exact d.holds _ _ (.inr adj)
  · rcases ((edge_adj ..).mp adj).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨l,le_rfl,h⟩
    · exact ⟨l,le_rfl,h.symm⟩

end Line

end FracDenom.Amplifier
