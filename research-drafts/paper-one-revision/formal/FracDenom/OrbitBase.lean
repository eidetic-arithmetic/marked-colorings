/-
A rational threshold and its first strict budget of excess one.
-/
import FracDenom.PentagonConverse

open Finset SimpleGraph
namespace FracDenom.Orbit


structure Band where
  q : ℕ
  h : ℕ
  n : ℕ
  m : ℕ
  big : 7 ≤ q
  rank : 2 ≤ h
  left : Rings.Ratio q h
  right : Rings.Ratio n m
  smaller : n < q
  gap : h*n = q*m+1

instance (p : Band) : NeZero p.q := ⟨by have := p.big; omega⟩
instance (p : Band) : NeZero p.n := ⟨by have := p.right.three; omega⟩
abbrev Site (p : Band) := ZMod p.q
abbrev Color (p : Band) := ZMod p.n

theorem Band.lt (p : Band) : p.m < p.h := by
  by_contra! he
  have hu := Nat.mul_lt_mul_of_pos_left p.smaller p.left.den
  have hv := Nat.mul_le_mul_left p.q he
  rw [p.gap,mul_comm p.h p.q] at hu
  omega

theorem Band.mod_q (p : Band) : (p.h:Site p)*p.n = 1 := by
  rw [← Nat.cast_mul,p.gap,Nat.cast_succ,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]

theorem Band.mod_n (p : Band) : (p.q:Color p)*p.m = -1 := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_mul,← Nat.cast_succ,Nat.succ_eq_add_one,← p.gap,Nat.cast_mul,ZMod.natCast_self,mul_zero]

theorem Band.cancel (p : Band) : Function.Injective fun i : Site p => p.n*i := by
  intro i j he
  change (p.n:Site p)*i = p.n*j at he
  linear_combination (j-i)*p.mod_q + (p.h:Site p)*he

theorem Band.sec (p : Band) : Function.Injective fun i : Color p => p.q*i := by
  intro i j he
  change (p.q:Color p)*i = p.q*j at he
  linear_combination (i-j)*p.mod_n - (p.m:Color p)*he

def length (p : Band) (d : ℕ) := (p.n*d)%p.q
def offset (p : Band) (d : ℕ) := p.q + d - length p d

theorem length_lt (p : Band) (d : ℕ) : length p d < p.q :=
  Nat.mod_lt _ (NeZero.pos _)

theorem length_one (p : Band) : length p 1 = p.n := by
  rw [length,Nat.mul_one,Nat.mod_eq_of_lt p.smaller]

structure Pace (p : Band) (d : ℕ) : Prop where
  pos : 0 < d
  room : d < length p d

theorem one (p : Band) : Pace p 1 :=
  ⟨by decide,by rw [length_one]; exact le_trans (by decide) p.right.three⟩

theorem Pace.offset_lt {p : Band} {d : ℕ} (v : Pace p d) : offset p d < p.q := by
  have := v.room
  have := length_lt p d
  unfold offset; omega

end FracDenom.Orbit
