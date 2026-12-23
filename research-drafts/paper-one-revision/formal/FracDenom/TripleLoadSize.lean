/-
The total number of available incidences and the complete list of possible demands.
-/
import FracDenom.TripleLoadMass

open Finset
namespace FracDenom.TripleLoad

open Triples OpenPaths
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}


theorem choose_three (n : ℕ) : (n-2)*((n-1)*n) = 6*n.choose 3 := by
  have t := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
    show Nat.factorial 3 = 6 by decide,mul_one] using t

theorem choose_two (n : ℕ) : (n-1)*n = 2*n.choose 2 := by
  have t := Nat.descFactorial_eq_factorial_mul_choose n 2
  simpa only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
    show Nat.factorial 2 = 2 by decide,mul_one] using t

theorem twelve (w m h : ℕ) (j : m+4 ≤ w+h)
    (t : w.choose 3 + (w-1).choose 2*h ≤ m*(3*w-8)) : w ≤ 12 := by
  by_contra! l
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 13 ≤ w)
  have a := choose_three (13+d)
  have b := choose_two (13+d-1)
  have u := Nat.mul_le_mul_right (3*(13+d)-8) j
  rw [show 13+d-1=12+d by omega,show 13+d-2=11+d by omega] at a
  rw [show 13+d-1=12+d by omega,show 12+d-1=11+d by omega] at b
  rw [show 13+d-1=12+d by omega,show 3*(13+d)-8=31+3*d by omega] at t
  rw [show 3*(13+d)-8=31+3*d by omega] at u
  have e := congrArg (· * h) b
  linarith only [u,t,a,e,Nat.zero_le d,Nat.zero_le (d*d),Nat.zero_le (d*d*d),
    Nat.zero_le h,Nat.zero_le (d*h),Nat.zero_le (d*d*h)]

theorem Load.cap (p : Load W M F d) :
    W.card.choose 3 + (W.card-1).choose 2*(∑ x ∈ W, d x) + slack W M F d ≤
      M.card*(3*W.card-8) := by
  have q := sum_le_sum (s:=M) fun i h => (p.full i h).bound p.wide
  rwa [p.total,sum_const,smul_eq_mul] at q

theorem sizes (a : 7 ≤ n) (b : m+4 ≤ n+h)
    (k : n.choose 3 + (n-1).choose 2*h ≤ m*(3*n-8)) :
    m+4 = n+h ∧ (h = 0 ∨ h = 1 ∧ n ≤ 9 ∨ h = 2 ∧ n = 7) := by
  have v := twelve n m h b k
  interval_cases n <;> norm_num [Nat.choose] at k <;> omega

theorem Load.sizes (p : Load W M F d) :
    M.card+4 = W.card+(∑ x ∈ W, d x) ∧
      ((∑ x ∈ W, d x) = 0 ∨ (∑ x ∈ W, d x) = 1 ∧ W.card ≤ 9 ∨
       (∑ x ∈ W, d x) = 2 ∧ W.card = 7) :=
  TripleLoad.sizes p.wide p.number (le_trans (Nat.le_add_right ..) p.cap)

theorem Load.zero (p : Load W M F d) (l : ∑ x ∈ W, d x = 0) : Cover W M F := by
  have a := p.sizes.1
  exact ⟨p.wide,by omega,p.full,fun _ i => p.use i⟩

theorem Load.bound (p : Load W M F d) : W.card ≤ 9 := by
  rcases p.sizes.2 with t|⟨_,u⟩|⟨_,u⟩
  · exact (p.zero t).small.trans (by decide)
  · exact u
  omega

theorem Load.floor (p : Load W M F d) (l : i ∈ M) :
    W.card.choose 3 + (W.card-1).choose 2*(∑ x ∈ W, d x) + slack W M F d ≤
      (F i).card + (M.card-1)*(3*W.card-8) := by
  have r := sum_le_sum (s:=M.erase i) fun j h =>
    (p.full j (mem_erase.mp h).2).bound p.wide
  rw [sum_const,smul_eq_mul,card_erase_of_mem l] at r
  rw [← p.total,← add_sum_erase M _ l]
  exact Nat.add_le_add_left r _

end FracDenom.TripleLoad
