/-
Move a missing mark into the last pile and keep the parity of the other reference pile.
-/
import FracDenom.WitnessScreen

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


theorem Light.trade (p : Light L W m f i j k)
    (hx : x ∈ pile (marks W f) f k) (hy : y ∈ pile (marks W f) f i)
    (e : y ∉ held (marks W f) v) :
    Score m (L v) (held (marks W f) v).card ((pile (marks W f) f k).card % 2) := by
  let A := marks W f
  let g := flip f {x,y} k i
  have hi : x ∉ pile A f i := fun h => p.left (exclusive hx h)
  have hn : x ≠ y := by rintro rfl; exact hi hy
  have q : Low L W m g := p.pair p.spread p.left hn hx (.inr hy)
  have hm : marks W g = A := p.stamp q
  have hj : pile (marks W g) g j = pile A f j := by
    rw [hm]
    exact pile_fixed _ _ _ p.right.symm p.dif.symm
  have hk : pile (marks W g) g k = {y} := by
    rw [hm,pile_flip]
    have he : pile A f k = {x} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun hz => card_le_one_iff.mp p.small hz hx,fun h => h ▸ hx⟩
    rw [he]
    ext z
    by_cases hz : z=x
    · simp [hz,hi,hn]
    by_cases hw : z=y
    · simp [hw]
      exact hy
    simp [hz,hw]
  have hg : Spread (marks W g) g := by
    refine ⟨k,j,p.right,?_,?_⟩
    · rw [hk]; exact singleton_nonempty _
    rw [hj]
    exact p.second
  have d : Disjoint (pile (marks W g) g k) (held (marks W g) v) := by
    rw [hk,hm]
    exact disjoint_singleton_left.mpr e
  have hv := q.screen hg p.dif p.left p.right d
  rw [hj,hm] at hv
  rw [p.even p.spread k j]
  exact hv

end FracDenom.Witness
