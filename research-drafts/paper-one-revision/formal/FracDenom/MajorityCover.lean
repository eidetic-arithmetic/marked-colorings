/-
A residual cover with a zero in each of its three lists of plane counts.
-/
import FracDenom.MajorityIncidence

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

def spin (F : Ω → I → I → I → Prop) := fun a => turn (F a)

structure Cover (h : ℕ) (P Q R : I → ℕ) (M : Finset Ω)
    (F : Ω → I → I → I → Prop) : Prop where
  size : 3 ≤ Fintype.card I
  free : freeFamily M F
  zp : ∃ i, P i = 0
  zq : ∃ i, Q i = 0
  zr : ∃ i, R i = 0
  total : mass P + mass Q + mass R + M.card + 2 = Fintype.card I*h + Fintype.card I
  cell : ∀ x y z, h ≤ P x + Q y + R z + (hit M F x y z).card

theorem Cover.rot (p : Cover h P Q R M F) : Cover h Q R P M (spin F) where
  size := p.size
  free _ ha := (p.free _ ha).rot
  zp := p.zq
  zq := p.zr
  zr := p.zp
  total := by rw [← p.total]; omega
  cell i j k := by
    have he : hit M (spin F) i j k = hit M F k i j := by
      ext a
      rw [hit_mem,hit_mem]
      rfl
    rw [he]
    have := p.cell k i j
    omega

theorem Cover.box (p : Cover h P Q R M F) (X Y Z : Finset I) :
    X.card * (Y.card * (Z.card * h)) ≤
      Y.card * (Z.card * ∑ i ∈ X, P i) + X.card * (Z.card * ∑ j ∈ Y, Q j) +
      X.card * (Y.card * ∑ k ∈ Z, R k) +
      ∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, (hit M F i j k).card := by
  have hh := sum_le_sum (s := X) (fun i _ =>
    sum_le_sum (s := Y) (fun j _ => sum_le_sum (s := Z) (fun k _ => p.cell i j k)))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hh
  exact hh

end FracDenom.Majority
