/-
A low row would consume at least c free names in one column and too many plane names elsewhere.
-/
import FracDenom.MajorityTotals

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

variable {U V : I → ℕ} {S c B m r q v : ℕ}

theorem squeeze (hc : 3 ≤ c) (hs : S + B + 2 ≤ c*h+c) (hb : v+2*c ≤ B+2)
    (hv : c*h ≤ S+2*v) (hq : c*(c*h) ≤ c*S+c*r+2*m) (hm : m ≤ c+1)
    (hk : r+2 < 2*c) : False := by
  have ht := Nat.mul_le_mul_left c (show S+2*c ≤ c*h by omega)
  have hu := Nat.mul_le_mul_left c (show r+3 ≤ 2*c from hk)
  ring_nf at ht hu hq
  omega

structure Tracks (h : ℕ) (U R V : I → ℕ) : Prop where
  total : mass U + mass (R+V) + 2 ≤ Fintype.card I*h+Fintype.card I
  cell : ∀ x k, h ≤ U x + R k + V k
  count : ∀ k, Fintype.card I*h ≤ mass U + Fintype.card I*R k + 2*V k

theorem Tracks.many (p : Tracks h U R V) :
    Fintype.card I*(Fintype.card I*h) ≤
      Fintype.card I*mass U + Fintype.card I*mass R + 2*mass V := by
  simpa only [mass,sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum] using
    sum_le_sum (s := univ) (fun k _ => p.count k)

theorem Tracks.rich (p : Tracks h U R V) (hs : 3 ≤ Fintype.card I)
    (hk : mass R+2 < 2*Fintype.card I) (hm : mass V ≤ Fintype.card I + 1)
    (hz : R z = 0) (x : I) : h-1 ≤ U x := by
  by_contra! he
  have hb : V z+2*Fintype.card I ≤ mass (R+V)+2 := by
    have hl := sum_le_sum (s := univ.erase z)
      (show ∀ k ∈ univ.erase z, 2 ≤ (R+V) k from fun k _ => by
        rw [Pi.add_apply]; have := p.cell x k; omega)
    have ht := sum_erase_add univ (R+V) (mem_univ z)
    rw [Pi.add_apply,hz,zero_add] at ht
    rw [sum_const,smul_eq_mul] at hl
    have ha := card_erase_add_one (mem_univ z)
    rw [card_univ] at ha
    unfold mass
    omega
  have hv := p.count z
  rw [hz,mul_zero,add_zero] at hv
  exact squeeze hs p.total hb hv p.many hm hk

end FracDenom.Majority
