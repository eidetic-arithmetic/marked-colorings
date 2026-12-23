/-
The four-window rule for a product coloring. This is the
only input from the circle in the extraction of a list.
-/
import FracDenom.FareyWindows
import FracDenom.FareyPulse
import FracDenom.FareyFloor
import FracDenom.SpliceProduct

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings Interpolation Splice

variable {V W Ω : Type} {p k n t : ℕ}

def Rule [DecidableEq V] (k : ℕ) (c : Finset V → W) : Prop :=
  ∀ ⦃a b x y z w R S T⦄, Run k a b x y z w R S T →
    c (insert a R) ≠ c (insert b R) → c (insert b S) = c (insert b T)

structure Neighbors (p k n t : ℕ) : Prop where
  large : Ratio p k
  small : Ratio n t
  gap : n*k = p*t+1
  depth : 4 ≤ k
  spare : 2*k+4 ≤ p
  length : 3*n < p

def kg (p k : ℕ) (hk : 0 < k) : SimpleGraph (Palette p k) where
  Adj A B := Disjoint A.val B.val
  symm.symm _ _ h := Disjoint.symm h
  loopless.irrefl A := fun h => by
    have hh : A.val = ∅ := disjoint_self.mp h
    exact hk.ne' (A.property.symm.trans (by simp [hh]))

def listAt {G : SimpleGraph V} {hk : 0 < k}
    (f : Fold (tensor G (kg p k hk)) Ω t) (u : V) (X : Finset (Fin p)) : Finset Ω :=
  if h : X.card = k then f.colors (u,⟨X,h⟩) else ∅

theorem rule [NeZero n] [NeZero p] [Fintype Ω] [DecidableEq Ω]
    (d : Neighbors p k n t) {G : SimpleGraph V} (r : circle n t →g G)
    (hc : Fintype.card Ω = n) (f : Fold (tensor G (kg p k d.large.den)) Ω t) :
    Rule k (listAt f (r 0)) := by
  intro a b x y z w R S T e
  obtain ⟨q,h₀,h₁,h₂,h₃⟩ := windows (Fintype.card_fin p) d.large
    (by have := d.depth; omega) e
  let X (i : ZMod p) : Palette p k :=
    ⟨(arc k i).map q.toEmbedding,by rw [card_map,arc_card d.large.lt.le]⟩
  have hn := d.gap
  let u := descend d.large d.small (by omega)
  let w (i : ZMod p) := (r (u i),X i)
  have hw : ∀ ⦃i j⦄, (circle p k).Adj i j →
      (tensor G (kg p k d.large.den)).Adj (w i) (w j) := by
    intro i j e
    exact ⟨r.map_adj (u.map_adj e),(Finset.disjoint_map _).mpr (disjoint_of_adj e)⟩
  have hs := sparse d.large (by have := d.spare; omega) d.gap d.length hc (f.pull w hw)
  have he (i : ZMod p) (hi : u i = 0) :
      (f.pull w hw).colors i = listAt f (r 0) ((arc k i).map q.toEmbedding) := by
    rw [listAt,dite_eq_left (X i).property]
    change f.colors (r (u i),X i) = _
    rw [hi]
  have hh (j : ℕ) (hj : j ≤ 3) : u (j:ZMod p) = 0 := idle _ _ _ d.length j hj
  rw [he 0 (by simpa using hh 0 (by decide)),he 1 (by simpa using hh 1 (by decide)),
    he 2 (by simpa using hh 2 (by decide)),he 3 (by simpa using hh 3 le_rfl),
    h₀,h₁,h₂,h₃] at hs
  exact hs.resolve_left

end FracDenom.Farey
