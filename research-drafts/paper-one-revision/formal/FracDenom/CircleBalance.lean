/-
Variable bin sizes by a mechanical word. Choose the phase so the first
two increments are 0,1 whenever there is any surplus over pt.
-/
import FracDenom.CirclePositions

open Finset
namespace FracDenom.Rings

def spare (a : ℕ) := if a = 0 then 0 else 1

structure Balanced (p k s t n d : ℕ) [NeZero p] (m : ZMod p → ℕ) : Prop where
  first : m 0 = t
  second : m 1 = t+d
  third : t ≤ m 2
  total : ∑ x, m x = n
  enough : ∀ i, s ≤ ∑ x ∈ arc k i, m x

namespace Mechanical

def u (p a i : ℕ) := (a*i + (p-1-a)) / p

def bit (p a i : ℕ) := u p a (i+1) - u p a i

variable {p a k s t r : ℕ}

lemma monotone (p a : ℕ) : Monotone (u p a) :=
  fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

lemma shift (hp : 0 < p) (a i j : ℕ) :
    u p a (i+p*j) = u p a i + a*j := by
  unfold u
  rw [show a*(i+p*j) + (p-1-a) = a*i+(p-1-a) + p*(a*j) by ring,
    Nat.add_mul_div_left _ _ hp]

lemma periodic (hp : 0 < p) (a i : ℕ) : bit p a (i%p) = bit p a i := by
  have he (b : ℕ) : u p a (i+b) = u p a (i%p+b)+a*(i/p) := by
    rw [← shift hp,add_right_comm,Nat.mod_add_div]
  have h0 := he 0
  simp only [add_zero] at h0
  unfold bit
  rw [he 1,h0,Nat.add_sub_add_right]

lemma start (ha : a < p) : bit p a 0 = 0 ∧ bit p a 1 = spare a := by
  have h1 : u p a 1 = 0 := Nat.div_eq_of_lt (by rw [mul_one]; omega)
  have h0 : bit p a 0 = 0 := by simp [bit,h1]
  refine ⟨h0,?_⟩
  rw [bit,h1,Nat.sub_zero,spare]
  split
  · next e => subst a; simp [u,ha]
  · have hp : 0 < p := by omega
    unfold u
    change (a*2 + (p-1-a)) / p = 1
    apply le_antisymm
    · rw [Nat.div_le_iff_le_mul hp,one_mul]; omega
    · rw [Nat.le_div_iff_mul_le hp,one_mul]; omega

variable [NeZero p]

def sizes (p a t : ℕ) [NeZero p] (z : ZMod p) := t + bit p a z.val

omit [NeZero p] in
lemma telescope (a i k : ℕ) :
    (∑ j ∈ range k, bit p a (i+j)) + u p a i = u p a (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_right_comm,ih,bit,add_comm,
      Nat.sub_add_cancel (monotone p a (Nat.le_succ _)),Nat.add_succ]

lemma arc_sum (a t : ℕ) (hk : k ≤ p) (z : ZMod p) :
    (∑ x ∈ arc k z, sizes p a t x) + u p a z.val = k*t + u p a (z.val+k) := by
  have hp : 0 < p := NeZero.pos _
  rw [arc,sum_image (arc_inj hk _)]
  have he (j : ℕ) (hj : j ∈ range k) : sizes p a t (z+j) = t + bit p a (z.val+j) := by
    rw [sizes,ZMod.val_add,ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hk),periodic hp]
  rw [sum_congr rfl he,sum_add_distrib,sum_const,card_range,smul_eq_mul,
      add_assoc,telescope]

lemma total (p a t : ℕ) [NeZero p] : ∑ x, sizes p a t x = p*t + a := by
  have hp : 0 < p := NeZero.pos _
  have e : arc p (0 : ZMod p) = univ := by
    ext z
    simp [mem_val,ZMod.val_lt]
  have he := arc_sum a t (le_refl p) (0 : ZMod p)
  rw [e,ZMod.val_zero,show 0+p = 0+p*1 by ring,shift hp,mul_one,← add_assoc,
    add_right_comm (p*t)] at he
  exact Nat.add_right_cancel he

omit [NeZero p] in
lemma growth (hp : 0 < p) (h : p*r ≤ k*a) (i : ℕ) :
    u p a i + r ≤ u p a (i+k) := by
  unfold u
  rw [← Nat.add_mul_div_left _ _ hp]
  apply Nat.div_le_div_right
  rw [mul_add,mul_comm a k,add_right_comm (a*i) (k*a)]
  exact Nat.add_le_add_left h _

theorem balance (h : Ratio p k) (ha : a < p) (hr : p*r ≤ k*a) (t : ℕ) :
    Balanced p k (k*t+r) t (p*t+a) (spare a) (sizes p a t) := by
  have hp : 0 < p := NeZero.pos _
  have h1 : (1 : ZMod p).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (show 1 < p by have := h.three; omega))
  refine ⟨by simp [sizes,(start ha).1],by rw [sizes,h1,(start ha).2],
    Nat.le_add_right _ _,total p a t,fun i => ?_⟩
  have := arc_sum a t h.lt.le i
  have := growth hp hr i.val
  omega

end Mechanical
end FracDenom.Rings
