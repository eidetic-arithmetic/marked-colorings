/-
Summing the clique bounds with marked union charged once per color.
-/
import FracDenom.PlaneJumpCover

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {L : Fin (2*q+1) → V} {D : Fin (2*q+1) → Fin q}


lemma bill (hq : 0 < q) (h : (2*q+1)*s + (s+d)*(q-1) ≤ n*q) :
    goal s d q ≤ n := by
  have e : (3*s+d)*q ≤ d+n*q := by
    have j : (s+d)*(q-1)+(s+d) = (s+d)*q := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hq]
    linarith
  have t := (Nat.le_div_iff_mul_le hq).mpr e
  rw [Nat.add_mul_div_right _ _ hq] at t
  unfold goal
  omega

theorem lower [Fintype Ω] [DecidableEq Ω] (h : Cover G a b q L D) (hq : 0 < q)
    (f : Fold G Ω s) : goal s #(f.colors a \ f.colors b) q ≤ Fintype.card Ω := by
  let T := f.colors a ∪ f.colors b
  have v (o : Ω) : #(hits f L o) + (if o ∈ T then q-1 else 0) ≤ q := by
    split
    · next p => have := marked_cap f h o p; omega
    simpa using cap f h o
  have w := sum_le_sum (s := univ) (fun o _ => v o)
  rw [sum_add_distrib,total_hits,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul] at w
  have g : #(f.colors a \ f.colors b) + s = #T := by
    simpa only [T,f.size] using card_sdiff_add_card (f.colors a) (f.colors b)
  rw [show univ.filter (· ∈ T) = T by ext; simp,← g,add_comm _ s] at w
  exact bill hq w

end FracDenom.PlaneJump
