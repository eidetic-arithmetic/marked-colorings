/-
The scale and the actual intersection form an additive pair.
Renaming the disjoint sum of palettes suffices.
-/
import FracDenom.PairNamed
import FracDenom.FoldSum
import FracDenom.BoardSpare

open SimpleGraph Finset
namespace FracDenom.PairTable

variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {m n z w : ℕ}

theorem entry.cap (g : entry G a b m z) : z ≤ 3*m := by
  obtain ⟨F,rfl⟩ := g
  exact F.joint_le _ _

theorem entry.of_fold [Fintype Ω] [DecidableEq Ω] {s : ℕ} (F : Fold G Ω s)
    (hs : s = 3*m) (hn : Fintype.card Ω = 8*m) (e : F.joint a b = z) :
    entry G a b m z := by
  subst s
  let f := (Fintype.equivFinOfCardEq hn).toEmbedding
  refine ⟨F.rename f,?_⟩
  simp only [Fold.joint,Fold.rename,← Finset.map_inter,card_map]
  exact e

theorem entry.zero (G : SimpleGraph V) (a b : V) : entry G a b 0 0 :=
  ⟨⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩,rfl⟩

theorem entry.add (f : entry G a b m z) (g : entry G a b n w) :
    entry G a b (m+n) (z+w) := by
  obtain ⟨F,rfl⟩ := f
  obtain ⟨H,rfl⟩ := g
  exact of_fold (F.sum H) (mul_add ..).symm (by simp [mul_add]) (Fold.sum_joint ..)

def monoid (G : SimpleGraph V) (a b : V) : AddSubmonoid (ℕ × ℕ) where
  carrier := {p | entry G a b p.1 p.2}
  zero_mem' := entry.zero G a b
  add_mem' := fun {x y} => entry.add (m := x.1) (z := x.2) (n := y.1) (w := y.2)

end FracDenom.PairTable
