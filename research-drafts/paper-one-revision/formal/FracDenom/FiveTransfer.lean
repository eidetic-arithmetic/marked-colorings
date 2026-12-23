/-
The two complementary transfers both charge for a unit
defect at the first multiple of the denominator.
-/
import FracDenom.AtomValues

open SimpleGraph Finset
namespace FracDenom.Five
open Rings Swing

variable {p t s : ℕ}

theorem transfer (h : Ratio p t) :
    Price (fun s => roundUp p t s + if s = t then 1 else 0) := by
  classical
  obtain ⟨V,i,G,x,y,hg,hd,he⟩ := Cost.early (by decide : 0 < 2)
  let H := G ⊔ edge x y
  have hc : H.Connected := hg.mono le_sup_left
  have hl (s) : foldPrice H s = 3*s + if s = 1 then 1 else 0 := by
    rw [he.edge hd]
    simp only [charge,ite_true,first]
    split <;> split <;> omega
  have hb (s) : foldPrice H s ≤ 3*s+1 := by rw [hl]; split <;> omega
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  refine ⟨_,inferInstance,graph p t H,fun s => ?_⟩
  rw [Rings.price h hc hb,hl]
  have hm : t ∣ s ∧ 3*(s/t) < 3*(s/t)+(if s/t = 1 then 1 else 0) ↔ s = t := by
    constructor
    · rintro ⟨hs,ht⟩
      split at ht
      · rename_i ha
        simpa [ha] using (Nat.mul_div_cancel' hs).symm
      omega
    rintro rfl
    simp [Nat.div_self h.den]
  simp only [hm]

theorem first_ratio (ht : 0 < t) : Ratio (2*t+1) t := by
  refine ⟨ht,by omega,?_⟩
  simp

theorem second_ratio (ht : 1 < t) : Ratio (3*t-1) t := by
  refine ⟨by omega,by omega,?_⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.eq_one_of_dvd_one
  have ha := Nat.gcd_dvd_left (3*t-1) t
  have hb := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (3*t-1) t) 3
  simpa [show 3*t-(3*t-1) = 1 by omega] using Nat.dvd_sub hb ha

theorem complement (ht : 1 < t) (s : ℕ) :
    roundUp (2*t+1) t s + roundUp (3*t-1) t s = 5*s + off t s := by
  have hp : 0 < t := by omega
  let m := s/t
  have hm : t*m ≤ s := Nat.mul_div_le s t
  have hl : s < t*(m+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  rw [Nat.mul_succ] at hl
  have hn := Nat.div_le_self s t
  have he : (3*t-1)*s = t*(3*s) - s := by
    rw [Nat.sub_mul,one_mul,show 3*t*s = t*(3*s) by ring]
  have hw := Nat.le_mul_of_pos_left (3*s) hp
  have hb : roundUp (3*t-1) t s = 3*s - m := by
    apply ceil_eq hp <;> rw [he,Nat.mul_sub] <;> omega
  rw [hb]
  have hu : (2*t+1)*s = t*(2*s)+s := by ring
  have hj : m ≤ s := hn
  by_cases h : t ∣ s
  · have hg : t*m = s := Nat.mul_div_cancel' h
    have ha : roundUp (2*t+1) t s = 2*s+m := by
      apply ceil_eq hp <;> rw [hu,mul_add] <;> omega
    rw [ha,off,ite_eq_left h]
    omega
  have hh : t*m < s := lt_of_le_of_ne hm (fun e => h ⟨m,e.symm⟩)
  have ha : roundUp (2*t+1) t s = 2*s+m+1 := by
    apply ceil_eq hp <;> rw [hu,Nat.mul_succ,mul_add] <;> omega
  rw [ha,off,ite_eq_right h]
  omega

theorem pair (ht : 1 < t) :
    Price (fun s => 5*s + off t s + if s = t then 2 else 0) := by
  convert (transfer (first_ratio (by omega : 0 < t))).add (transfer (second_ratio ht)) using 1
  funext s
  have hh := complement ht s
  split <;> omega

end FracDenom.Five
