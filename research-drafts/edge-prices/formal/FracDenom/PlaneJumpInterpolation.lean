/-
One aligned block and one disjoint block determine the upper bounds at all distances.
-/
import FracDenom.PlaneJumpTest
import FracDenom.HalfMoveEmpty

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


def Block (G : SimpleGraph V) (a b : V) (q : ℕ) := HasFold (G ⊔ edge a b) q (4*q-1)

def goal (s d q : ℕ) := 3*s+d-d/q

theorem aligned (h : Ends G a b F) : pairCount G a b 1 3 1 := by
  let g : Fold G (Option (Fin 2)) 1 :=
    ⟨fun v => {F v},fun _ => card_singleton _,fun _ _ e => disjoint_singleton.mpr (h.proper e)⟩
  refine ⟨_,inferInstance,inferInstance,g,by simp,fun _ => ?_⟩
  simp [Fold.joint,g,Direct.single,h.first,h.second]

theorem missing (h : Ends G a b F) : ¬ G.Adj a b := by
  intro e
  exact h.proper e (h.first.trans h.second.symm)

theorem disjoint_one (h : Ends G a b F) : pairCount G a b 1 4 0 := by
  obtain ⟨Ω,i,j,f,t,k⟩ := aligned h
  have p : f.joint a b = 1 := k ()
  have e := HalfMove.move h.distinct (missing h) p.ge (k := 0) (Nat.zero_le _) (Nat.zero_le _)
  rwa [p,t] at e

lemma amount (hq : 0 < q) (l : d ≤ s) :
    (s-d)*3 + (d/q*(4*q-1) + d%q*4) = goal s d q := by
  have h := Nat.div_add_mod d q
  have e : d/q*(4*q-1)+d/q = 4*(q*(d/q)) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    ring
  have t : d/q ≤ d := Nat.div_le_self ..
  unfold goal
  omega

theorem upper [Fintype V] [DecidableEq V] (h : Ends G a b F)
    (u : Block G a b q) (hq : 0 < q) (l : d ≤ s) :
    pairCount G a b s (goal s d q) (s-d) := by
  have z := (pairCount.join_iff h.distinct).mpr u
  have v := (repeat_count (aligned h) (s-d)).add
    ((repeat_count z (d/q)).add (repeat_count (disjoint_one h) (d%q)))
  simp only [amount hq l,mul_one,mul_zero,add_zero] at v
  rw [mul_comm (d/q),Nat.div_add_mod,Nat.sub_add_cancel l] at v
  exact v

end FracDenom.PlaneJump
