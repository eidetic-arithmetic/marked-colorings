/-
A map between circular graphs with a prescribed constant
initial stretch. The large circle repeats the first vertex.
-/
import FracDenom.FareyFollow

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings

variable {p k t n : ℕ} [NeZero p] [NeZero n]

theorem apart (h : Ratio p k) {x y : ℕ}
    (he : (circle p k).Adj (x:ZMod p) y) (hl : x ≤ y) : x+k ≤ y := by
  by_contra! hu
  refine Finset.disjoint_left.mp (disjoint_of_adj he) ?_ (self_mem h.den _)
  exact mem_arc.mpr ⟨y-x,by omega,by rw [Nat.cast_sub hl,add_sub_cancel]⟩

omit [NeZero n] in
theorem advance (hn : p*t ≤ n*k) {x y : ℕ} (hl : x+k ≤ y) :
    x*n/p + t ≤ y*n/p := by
  apply (Nat.le_div_iff_mul_le (NeZero.pos p)).mpr
  rw [add_mul]
  refine (Nat.add_le_add (Nat.div_mul_le_self _ _) (show t*p ≤ k*n by
    rw [mul_comm t,mul_comm k]; exact hn)).trans ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ hl

def slow (p n : ℕ) [NeZero p] (a : ZMod p) : ZMod n := ↑(a.val*n/p : ℕ)

theorem ordered (h : Ratio p k) (r : Ratio n t) (hn : p*t ≤ n*k)
    {a b : ZMod p} (e : (circle p k).Adj a b) (hl : a.val ≤ b.val) :
    (circle n t).Adj (slow p n a) (slow p n b) := by
  have h₁ := advance hn (apart h (by simpa using e) hl)
  have h₂ := advance hn (apart h (by simpa using e.symm)
    (show b.val ≤ a.val+p by have := b.val_lt; omega))
  rw [add_mul,Nat.add_mul_div_left _ _ (NeZero.pos p)] at h₂
  let x := a.val*n/p
  let y := b.val*n/p
  have hx : x+t ≤ y := h₁
  have hy : y+t ≤ x+n := h₂
  have hu := jump r (x:ZMod n) (n := y-x) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : x ≤ y),add_sub_cancel] at hu
  exact hu

def descend (h : Ratio p k) (r : Ratio n t) (hn : p*t ≤ n*k) :
    circle p k →g circle n t where
  toFun := slow p n
  map_rel' {a b} e := (le_total a.val b.val).elim (ordered h r hn e)
    (fun he => (ordered h r hn e.symm he).symm)

theorem idle (h : Ratio p k) (r : Ratio n t) (hn : p*t ≤ n*k) (hp : 3*n < p)
    (i : ℕ) (hi : i ≤ 3) : descend h r hn (i:ZMod p) = 0 := by
  have hl : i*n < p := (Nat.mul_le_mul_right _ hi).trans_lt hp
  change ((↑((i:ZMod p).val*n/p : ℕ)) : ZMod n) = 0
  rw [ZMod.val_natCast_of_lt (by have := r.three; omega),Nat.div_eq_of_lt hl,Nat.cast_zero]

end FracDenom.Farey
