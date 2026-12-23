/-
A sum of three rounded prices is strictly highest on
one open semicircle, with total slope exactly eight.
-/
import FracDenom.SwingRound
import FracDenom.SwingSeparate

namespace FracDenom.Swing
open Rings

variable {p u s : ℕ}

def fee (p u s : ℕ) : ℕ :=
  if u*s%p = 0 then 0 else if 2*(u*s%p) < p then 2 else 1

theorem fee_le (p u s : ℕ) : fee p u s ≤ 2 := by unfold fee; split_ifs <;> omega

theorem fee_top : fee p u s = 2 ↔ Pass p s u := by
  unfold Pass Inside fee
  split_ifs <;> simp_all
  omega

theorem fee_zero (h : p ∣ s) (u : ℕ) : fee p u s = 0 := by
  simp [fee,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h u)]

theorem up (hp : 0 < p) (u s : ℕ) :
    roundUp (2*p+u) p s = 2*s+u*s/p+(if u*s%p = 0 then 0 else 1) := by
  have he := Nat.div_add_mod (u*s) p
  have hl := Nat.mod_lt (u*s) hp
  split <;> apply ceil_eq hp <;> simp only [add_mul,mul_add,mul_zero,mul_one,
    show 2*p*s = 2*(p*s) by ring, show p*(2*s) = 2*(p*s) by ring] <;> omega

theorem down (hp : 0 < p) (hu : u < p) (s : ℕ) :
    roundUp (4*p-2*u) p s + 2*(u*s/p) + (if 2*(u*s%p) < p then 0 else 1) = 4*s := by
  let q := roundUp (4*p-2*u) p s
  have hl : (4*p-2*u)*s ≤ p*q := (rounded hp).mp le_rfl
  have hh : p*q < (4*p-2*u)*s+p := by
    by_contra! he
    have hx : 0 < q := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
    have hj : q ≤ q-1 := (rounded hp).mpr (by rw [Nat.mul_sub,mul_one]; omega)
    omega
  have ha : 2*u*s ≤ 4*p*s := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul] at hl hh
  have he := Nat.div_add_mod (u*s) p
  have hm := Nat.mod_lt (u*s) hp
  set r := u*s/p
  change q + 2*r + _ = _
  have eq : p*(q + 2*r) = p*q + 2*(p*r) := by ring
  have eb : 4*p*s = p*(4*s) := by ring
  have ec : 2*u*s = 2*(u*s) := by ring
  split
  · have hu' : p*(4*s) < p*(q+2*r+1) := by rw [Nat.mul_succ]; omega
    have hv : p*(q+2*r) < p*(4*s+1) := by rw [Nat.mul_succ]; omega
    have := lt_of_mul_lt_mul_left hu' hp.le
    have := lt_of_mul_lt_mul_left hv hp.le
    omega
  · have hu' : p*(4*s) < p*(q+2*r+1+1) := by rw [Nat.mul_succ,Nat.mul_succ]; omega
    have hv : p*(q+2*r) < p*(4*s) := by omega
    have := lt_of_mul_lt_mul_left hu' hp.le
    have := lt_of_mul_lt_mul_left hv hp.le
    omega

theorem Price.test (hu : 0 < u) (hh : u < p) : Price (fun s => 8*s + fee p u s) := by
  have hp := hu.trans hh
  have h := Price.round hp (show 2*p < 2*p+u by omega)
  have k := Price.round hp (show 2*p < 4*p-2*u by omega)
  convert (h.add h).add k using 1
  funext s
  have hd := down hp hh s
  rw [up hp]
  unfold fee
  split_ifs at hd ⊢ <;> omega

end FracDenom.Swing
