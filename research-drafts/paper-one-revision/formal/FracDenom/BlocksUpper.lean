/-
The three column weights cannot add to more than the output fold.
-/
import FracDenom.BlocksClasses
import FracDenom.BlocksColumnSum

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

theorem weight_upper {c a b e P Q R m : ℕ} (hn : d+2 < c) (hs : P+Q+R+m = c*t+d)
    (ha : c*a ≤ P+1) (hb : c*b ≤ Q+1) (he : c*e ≤ R+1) (h : m=0 → c*a ≤ P) :
    a+b+e ≤ t := by
  by_contra! hu
  have hh := Nat.mul_le_mul_left c (show t+1 ≤ a+b+e by omega)
  simp only [mul_add,mul_one] at hh
  by_cases hm : m = 0
  · have := h hm
    omega
  omega

theorem Cube.upper (p : Cube t d W) (m : Marking W) :
    p.face.b + p.rot.face.b + p.rot.rot.face.b ≤ t :=
  weight_upper p.room.wide (m.total.trans p.room.size)
    (p.column_total m) (p.rot.column_total m.rot) (p.rot.rot.column_total m.rot.rot)
    (p.column_all m)

end FracDenom.Blocks
