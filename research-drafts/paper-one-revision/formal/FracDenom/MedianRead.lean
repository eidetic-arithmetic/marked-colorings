/-
Disjoint output lists by odd-sample rounding in the tree of reduced walks.
-/
import FracDenom.MedianCenter

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}
variable {I J : Type} [Fintype J] {P : I → List Ω} {B : J → I} {s t : ℕ}
variable {A C R : Finset Ω}
variable {D : I → I → Prop} {U V : I → Finset Ω} {Q : I → List Ω}
    {i j k l : I} {g : I → I → Ω}

theorem Pairing.left (w : Pairing D U V R g) (e : D j k) :
    Disjoint (insert (g j k) (U j)) (V k) := by
  rw [w.extend e]
  exact sdiff_disjoint

theorem Track.same [Nonempty J] (h : Track D U P) (v : Track D V Q)
    (w : Pairing D U V R g) (u : Link D) (hp : Balanced B P)
    (i : I) (e : D j k) (he : Median.bridge P Q g j k = []) :
    Disjoint (root (P i) (U i)) (root (Q i) (V i)) := by
  obtain ⟨a,b,hab,ha⟩ := h.through w u hp i
  have hh := (follows_nil (h.clean a) _).mp ((h.bridge v w u hab e).trans he)
  rw [h.constant w u i a,v.constant (w.rev u) u i b]
  rcases ha with ha|ha
  · have hb : move (g a b) (Q b) = [] := hh.symm.trans ha
    rw [ha,root,root_one hb (w.apart hab)]
    exact (Pairing.left (w.rev u) (u.symm hab)).symm
  have hb : Q b = [] := by rw [hh,twice (v.clean b)] at ha; exact ha
  rw [hb,root,root_one ha (w.fresh hab)]
  exact w.left hab

theorem Track.separate [Nonempty J] (h : Track D U P) (v : Track D V Q)
    (w : Pairing D U V R g) (u : Link D) (hp : Balanced B P) (hq : Balanced B Q)
    (hn : Fintype.card J = 2*s+1) (e : J ≃ J) (hw : ∀ j, D (B j) (B (e j))) (i : I) :
    Disjoint (root (P i) (U i)) (root (Q i) (V i)) := by
  obtain ⟨k,hk⟩ := u.next i
  let g' (a b) := g b a
  cases hx : (Median.bridge P Q g i k).head? with
  | none => exact h.same v w u hp i hk (List.head?_eq_none_iff.mp hx)
  | some x =>
    cases hy : (Median.bridge Q P g' k i).head? with
    | none => exact (v.same h (w.rev u) u hq i (u.symm hk) (List.head?_eq_none_iff.mp hy)).symm
    | some y =>
      obtain ⟨j,hj,hl⟩ := hp.avoid hq hn e x y
      rw [h.bridge v w u hk (hw j)] at hx
      rw [v.bridge h (w.rev u) u (u.symm hk) (u.symm (hw j))] at hy
      obtain ⟨ha,hb⟩ := avoiding_both (h.clean (B j)) (v.clean (B (e j))) (g _ _) hx hy hj hl
      rw [h.constant w u i (B j),v.constant (w.rev u) u i (B (e j)),ha,hb,root,root]
      exact disjoint_of_subset_left (subset_insert ..) (w.left (hw j))

end FracDenom.Median
