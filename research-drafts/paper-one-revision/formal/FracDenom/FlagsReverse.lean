/-
Odd labelings take sign reversal through the sum over flags.
-/
import FracDenom.FlagsSign

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}

structure Odd (n m : ℕ) (L : Finset Letter → Letter) : Prop where
  small : ∀ X, Face n X → X.Nonempty → (L X).1 < m
  reverse : ∀ X, Face n X → X.Nonempty → L (bar X) = flip (L X)
  avoid : ∀ X Y, Face n X → Y.Nonempty → Y ⊆ X → L Y ≠ flip (L X)

def rev (f : Finset Letter → ZMod 2) (X : Finset Letter) := f (bar X)

theorem rev_cone (x : Letter) (f : Finset Letter → ZMod 2) :
    rev (cone (flip x) f) = cone x (rev f) := by
  funext X
  simp only [rev,cone,mem_bar,flip_flip,bar_insert]

theorem rev_sum (f : Finset Letter → ZMod 2) (X : Finset Letter) :
    (∑ x ∈ bar X, f ((bar X).erase x)) = ∑ x ∈ X, rev f (X.erase x) := by
  unfold bar
  rw [sum_map]
  exact sum_congr rfl fun x _ => congrArg f (bar_erase x X).symm

theorem rev_d (f : Finset Letter → ZMod 2) : rev (d f) = d (rev f) :=
  funext (rev_sum f)

theorem Odd.sub_rev (h : Odd n m L) (k : ℕ) (f : Finset Letter → ZMod 2)
    (hx : Face n X) : rev (sub L k f) X = sub L k (rev f) X := by
  induction k generalizing f X with
  | zero => simp [rev,sub,bar]
  | succ k ih =>
    by_cases he : X.Nonempty
    · rw [rev,sub,rev_sum,h.reverse _ hx he,sub]
      refine sum_congr rfl ?_
      intro x _
      rw [ih _ (hx.subset (erase_subset ..)),rev_cone]
    rw [not_nonempty_iff_eq_empty.mp he]
    simp [rev,sub,bar]

end FracDenom.Flags
