/-
Choose one side of every antipodal pair. The sum of the two readings recovers the preceding coboundary.
-/
import FracDenom.FlagsWitness

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}

def half : ℕ → Finset Letter → ZMod 2
  | 0, _ => 1
  | k+1, X => if Encodable.encode X < Encodable.encode (bar X) then d (half k) X else 0

theorem d_agree (h : Face n X) (he : ∀ Y, Face n Y → f Y = g Y) : d f X = d g X :=
  sum_congr rfl fun x _ => he _ (h.subset (erase_subset x X))

theorem half_step (k : ℕ) (hx : Face n X) :
    (half (k+1) + rev (half (k+1))) X = d (half k) X := by
  suffices h : ∀ k, ∀ X, Face n X → d (half k) X = d (half k) (bar X) →
      (half (k+1) + rev (half (k+1))) X = d (half k) X by
    induction k generalizing X with
    | zero =>
      apply h _ _ hx
      change d (half 0) X = rev (d (half 0)) X
      rw [rev_d]
      rfl
    | succ k ih =>
      apply h _ _ hx
      have he := d_agree hx (f := half (k+1) + rev (half (k+1))) (g := d (half k))
        (fun Y hy => ih hy)
      rw [d_add,twice,Pi.add_apply,← rev_d,rev] at he
      exact (switch _ _).symm.trans (by rw [he,zero_add])
  intro j Y hy he
  by_cases hh : Y.Nonempty
  · have hn : Encodable.encode Y ≠ Encodable.encode (bar Y) :=
      fun e => hy.different hh (Encodable.encode_injective e)
    simp only [Pi.add_apply,rev,half,bar_bar]
    rcases lt_or_gt_of_ne hn with hr|hr
    · rw [ite_eq_left hr,ite_eq_right hr.not_gt,add_zero]
    rw [ite_eq_right hr.not_gt,ite_eq_left hr,zero_add,he]
  rw [not_nonempty_iff_eq_empty.mp hh]
  simp [half,rev,bar,d]

theorem Odd.transfer (h : Odd n m L) (k : ℕ) (hx : Face n X) :
    sub L (k+1) (half (k+1)) X + sub L (k+1) (half (k+1)) (bar X) =
      d (sub L k (half k)) X := by
  have he := h.agree (k+1) hx (f := half (k+1) + rev (half (k+1)))
    (g := d (half k)) (fun _ hy => half_step k hy)
  rwa [sub_add,Pi.add_apply,← h.sub_rev (k+1) _ hx,rev,commute] at he

end FracDenom.Flags
