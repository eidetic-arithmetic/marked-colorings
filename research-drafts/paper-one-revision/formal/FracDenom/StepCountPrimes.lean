/-
At the prime steps a modular inverse produces all the required tests.
-/
import FracDenom.StepCountFirst

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem manufacture (hr : 1 < r) (hd : r < d) (hc : Nat.Coprime d r) :
    ∃ a c, Slope d a ∧ Direction d a r 1 c := by
  obtain ⟨i,k,hi,hu,he⟩ := Farey.invert hr hc
  have hl : k < d := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
    rw [mul_comm d r]
    exact (Nat.lt_succ_self _).trans_le
      (by rw [Nat.succ_eq_add_one,← he]; exact Nat.mul_le_mul_right _ hu.le)
  have hk : 0 < k := by
    have hh := Nat.le_mul_of_pos_left d hi
    exact Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at he; omega
  have hm : (d-k)*r = (r-i)*d+1 := by
    rw [Nat.sub_mul,Nat.sub_mul,mul_comm d r]
    have := Nat.mul_le_mul_right d hu.le
    omega
  exact ⟨d-k,r-i,⟨by omega,by omega,Farey.coprime hm⟩,
    ⟨by omega,by omega,by decide,CeilingTests.reduced hm,hm⟩⟩

theorem prime_extra (v : Slope d a) (h : Run d a r 1 c u m 0)
    (hr : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7) :
    Attain d a (m+bonus u r) := by
  have ht := h.aligned
  have hc := h.up
  have hl := h.under
  have hh := h.eq
  have hd := h.short
  rcases hr with rfl|rfl|rfl|rfl
  · simpa [bonus] using h.alone
  · simpa [bonus] using h.alone
  · by_cases he : u = 3
    · subst u
      have hx : c = 3 := by omega
      subst c
      simpa [bonus] using first_bonus h v (by decide) (by omega)
    simpa [bonus,Nat.mod_eq_of_lt h.early,he] using h.alone
  by_cases he : u = 4
  · subst u
    have hx : c = 5 := by omega
    subst c
    simpa [bonus] using first_bonus h v (by decide) (by omega)
  by_cases hf : u = 5
  · subst u
    have hx : c = 4 := by omega
    subst c
    simpa [bonus] using double_bonus h v
  simpa [bonus,Nat.mod_eq_of_lt h.early,he,hf] using h.alone

theorem prime_lower (hr : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7) (hd : r < d)
    (hc : Nat.Coprime d r) : Achievable d (target d r) := by
  obtain ⟨a,c,v,h⟩ := manufacture (by omega) hd hc
  obtain ⟨u,m,l,w⟩ := h.run (by omega)
  have he : l = 0 := by have := w.endval; omega
  subst l
  have hl := w.length
  rw [one_mul,mul_one,add_zero] at hl
  have hu := w.early
  have hv : target d r = m+bonus u r := by
    unfold target bonus
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num <;> first | omega | (split_ifs <;> omega)
  rw [hv]
  exact ⟨a,v,prime_extra v w hr⟩

end FracDenom.StepCount
