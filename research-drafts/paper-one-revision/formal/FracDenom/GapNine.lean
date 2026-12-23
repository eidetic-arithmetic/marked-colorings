/-
Independent intervals cannot account for every additive monoid.
No open gap in the ninth grid meets the fourth, sixth, and seventh
grids simultaneously.
-/
import FracDenom.GapData

namespace FracDenom.Rounded

variable {D : Band} {L : List Band} {k m z : ℕ}

theorem gap (h : ¬ D.fits m) : ∃ k, D.q*k < D.x*m ∧ D.y*m < D.q*(k+1) := by
  have f := height_range D.pos D.x m
  have g : D.y*m < D.q*height D.q D.x m := lt_of_not_ge (fun e => h ⟨_,f.1,e⟩)
  have u : 0 < height D.q D.x m := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt g)
  refine ⟨height D.q D.x m-1,?_,?_⟩
  · rw [Nat.mul_sub,mul_one]
    have v := Nat.mul_le_mul_right m D.sorted
    have t := Nat.le_mul_of_pos_right D.q u
    omega
  rw [Nat.sub_add_cancel u]
  exact g

theorem trap (h : D.atScale m z)
    (l : D.q*k < D.x*9) (r : D.y*9 < D.q*(k+1)) (e : 0 < m) :
    m*k < 9*z ∧ 9*z < m*(k+1) := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := D.q)
    linarith only [Nat.mul_lt_mul_of_pos_left l e,Nat.mul_le_mul_left 9 h.1]
  apply Nat.lt_of_mul_lt_mul_left (a := D.q)
  linarith only [Nat.mul_lt_mul_of_pos_left r e,Nat.mul_le_mul_left 9 h.2]

theorem no_gap {a b c : ℕ} (x : 4*k < 9*a ∧ 9*a < 4*(k+1))
    (y : 6*k < 9*b ∧ 9*b < 6*(k+1)) (z : 7*k < 9*c ∧ 9*c < 7*(k+1)) : False := by
  have g := Nat.mod_add_div k 9
  generalize h : k%9 = u at g
  have hu : u < 9 := h ▸ Nat.mod_lt _ (by decide)
  interval_cases u <;> omega

theorem Band.nine (x : D.fits 4) (y : D.fits 6) (z : D.fits 7) : D.fits 9 := by
  by_contra e
  obtain ⟨k,l,r⟩ := gap e
  obtain ⟨_,a⟩ := x
  obtain ⟨_,b⟩ := y
  obtain ⟨_,c⟩ := z
  exact no_gap (trap a l r (by decide)) (trap b l r (by decide)) (trap c l r (by decide))

theorem nine (x : Fits L 4) (y : Fits L 6) (z : Fits L 7) : Fits L 9 :=
  fun _ h => Band.nine (x _ h) (y _ h) (z _ h)

theorem missing_nine : ¬ ∃ a b c : ℕ, 9 = 4*a+6*b+7*c := by
  rintro ⟨a,b,c,e⟩
  omega

end FracDenom.Rounded
