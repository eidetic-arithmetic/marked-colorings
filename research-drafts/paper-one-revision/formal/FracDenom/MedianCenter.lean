/-
Any median projects to a set of at least the required size. The word joining two centers is constant.
-/
import FracDenom.MedianTrack

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}
variable {I J : Type} [Fintype J] {P : I → List Ω} {B : J → I} {s t : ℕ}
variable {A C R : Finset Ω}
variable {D : I → I → Prop} {U V : I → Finset Ω} {Q : I → List Ω}
    {i j k l : I} {g : I → I → Ω}

theorem Track.through [Nonempty J] (h : Track D U P) (w : Pairing D U V R g)
    (u : Link D) (f : Balanced B P) (i : I) :
    ∃ j k, D j k ∧ (P j = [] ∨ move (g j k) (P j) = []) := by
  by_contra! he
  have hp (j) : P j ≠ [] := by
    obtain ⟨k,hk⟩ := u.next j
    exact (he _ _ hk).1
  have hs (j) : (P j).getLast? = (P i).getLast? := by
    apply u.law (fun t => (P t).getLast?) _ j i
    intro a b c ha hb
    exact (move_last (hp a) (he _ _ ha).2).symm.trans
      ((congrArg List.getLast? (h.next w ha hb)).trans (move_last (hp b) (he _ _ hb).2))
  cases hw : (P i).getLast? with
  | none => exact hp i (List.getLast?_eq_none_iff.mp hw)
  | some x =>
    obtain ⟨j,hj⟩ := f.somewhere x
    exact hj ((hs j).trans hw)

theorem Track.bound [Nonempty J] (h : Track D U P) (w : Pairing D U V R g)
    (u : Link D) (f : Balanced B P) (hu : ∀ i, (U i).card = t) (i : I) :
    t ≤ (root (P i) (U i)).card := by
  obtain ⟨j,k,e,hh⟩ := h.through w u f i
  rw [h.constant w u i j]
  rcases hh with ha|ha
  · rw [ha,root,hu]
  rw [root_one ha (w.fresh e),card_insert_of_notMem (w.fresh e),hu]
  exact Nat.le_succ _

def bridge (P Q : I → List Ω) (g : I → I → Ω) (i j : I) :=
  follow (P i) (move (g i j) (Q j))

theorem Track.bridge (h : Track D U P) (v : Track D V Q) (w : Pairing D U V R g)
    (u : Link D) (e : D i j) (e' : D k l) :
    Median.bridge P Q g i j = Median.bridge P Q g k l := by
  apply u.edges (Median.bridge P Q g) _ _ e e'
  · intro a b c ha hb
    unfold Median.bridge
    rw [← follow_move (v.clean c),← follow_move (v.clean c),h.next w ha hb]
  · intro a b c ha hb
    exact congrArg (follow (P a)) (v.next (w.rev u) (u.symm ha) (u.symm hb))

end FracDenom.Median
