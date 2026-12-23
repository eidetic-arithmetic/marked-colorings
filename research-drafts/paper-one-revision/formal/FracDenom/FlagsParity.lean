/-
Boundary cancellation over two hemispheres and the octahedral Tucker lemma.
-/
import FracDenom.FlagsSphere

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}

theorem boundary (hx : Face k X) (b : Bool) (f : Finset Letter → ZMod 2) :
    side k b (d f) X = f X + d (side k b f) X := by
  rw [side,d_insert _ (hx.omit_last b)]
  apply congrArg (f X + ·)
  apply d_agree hx
  intro Y hy
  exact ite_eq_right (hy.omit_last b)

theorem sphere_boundary (k : ℕ) (f : Finset Letter → ZMod 2) :
    sphere k (d f) = 0 := by
  induction k generalizing f with
  | zero => exact d_empty _
  | succ k ih =>
    rw [sphere]
    refine (sphere_congr k (g := d (both k f)) ?_).trans (ih _)
    intro X hx _
    rw [both,Pi.add_apply,boundary hx,boundary hx,both,d_add,Pi.add_apply]
    rw [add_add_add_comm,cancel,zero_add]

theorem hemisphere (h : ∀ X, Face (k+1) X → f X + f (bar X) = d g X) :
    sphere (k+1) f = sphere k g := by
  rw [sphere,both,sphere_add,← sphere_rev k (side k false f),← sphere_add]
  refine (sphere_congr k (g := g+d (side k true g)) ?_).trans ?_
  · intro X hx _
    have he := h _ (hx.extend true)
    rw [bar_insert] at he
    exact he.trans (boundary hx true g)
  rw [sphere_add,sphere_boundary,add_zero]

theorem Odd.parity (h : Odd n m L) (he : k ≤ n) : sphere k (sub L k (half k)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans (hemisphere (g := sub L k (half k)) ?_) (ih (by omega))
    intro X hx
    exact h.transfer k (hx.weak he)

theorem Odd.tucker (h : Odd n m L) : n ≤ m := by
  by_contra! he
  have hh : sphere n (sub L n (half n)) = sphere n (d (fun _ => 0)) := by
    apply sphere_congr
    intro X hx _
    rw [d_zero]
    by_contra hn
    obtain ⟨T,ht,hc,-⟩ := h.flag n hx hn
    exact he.not_ge (hc ▸ ht.bound)
  rw [h.parity le_rfl,sphere_boundary] at hh
  exact one_ne_zero hh

end FracDenom.Flags
