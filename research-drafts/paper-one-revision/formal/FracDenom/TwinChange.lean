/-
One side of a step with two anchors. A change of size p*h
between successive lists subtracts exactly a*h from this
anchor's distance, with extension on arbitrary prescribed lists.
-/
import FracDenom.TwinRatio

namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

variable {p a t : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {k m h : ℕ} {X T U : State Ω k}

def changeBy (p a : ℕ) := node route.swap equal (ratio p a)

theorem change_rule (hp : p ≤ 2^t) (ha : a ≤ p) :
    Sketch (changeBy p a) (117+402*t) :=
  (route_rule.swap.node equal_rule (ratio_rule hp (ha.trans hp))).grow (by omega)

theorem change_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (g : (changeBy p a).holds false m X T U) :
    ∃ h, gap T U = p*h ∧ gap X T = gap X U + a*h := by
  obtain ⟨V,r,e,h,l,v,_⟩ := g
  have d := route_le hn hk r
  have u := equal_le hn hk e
  rw [gap_comm T X] at d
  exact ⟨h,l,by omega⟩

theorem change_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hp : 0 < p) (ha : a ≤ p) (d : gap T U = p*h) (e : gap X T = gap X U + a*h)
    (hg : p*h ≤ m) (hu : gap X U ≤ 2*m) :
    (changeBy p a).holds true m X T U := by
  have b : h ≤ m := (Nat.le_mul_of_pos_left h hp).trans hg
  have l : a*h ≤ m := (Nat.mul_le_mul_right h ha).trans hg
  obtain ⟨V,r,v,x⟩ := divide (show gap T X = a*h+gap X U by rw [gap_comm,e,add_comm])
  exact ⟨V,route_fill hn hk r (by omega) (by omega),equal_fill hn hk x.symm hu,
    h,d,v,fun _ => ⟨b,by omega,by omega⟩⟩

end FracDenom.Twin
