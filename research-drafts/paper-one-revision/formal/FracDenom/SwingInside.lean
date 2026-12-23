/-
A cyclic subgroup of order greater than two has a positive
generator in the open first half. Its image under every
successful list of tests must be this same generator.
-/
import FracDenom.SwingStep

namespace FracDenom.Swing

structure Away (p r : ℕ) : Prop where
  pos : 0 < r
  lt : r < p
  ne : 2*r ≠ p

variable {p r s u a b d t : ℕ}

theorem Away.small (h : Away p r) : Inside p (r.gcd p) := by
  have hd := Nat.gcd_pos_of_pos_right r (h.pos.trans h.lt)
  obtain ⟨x,hx⟩ := Nat.gcd_dvd_left r p
  obtain ⟨y,hy⟩ := Nat.gcd_dvd_right r p
  have hx' : 0 < x := Nat.pos_of_ne_zero fun he => h.pos.ne' (hx.trans (by rw [he,mul_zero]))
  have hy' : x < y := lt_of_mul_lt_mul_left (hx.symm.trans_lt (h.lt.trans_eq hy)) (Nat.zero_le _)
  have hh : 2 < y := by
    by_contra! he
    have : x = 1 := by omega
    rw [this,mul_one] at hx
    rw [show y = 2 by omega,mul_comm] at hy
    exact h.ne (by omega)
  exact ⟨hd,by rw [mul_comm 2]; exact (Nat.mul_lt_mul_of_pos_left hh hd).trans_eq hy.symm⟩

theorem Away.generator (h : Away p r) : ∃ u < p, u*r%p = r.gcd p := by
  have : NeZero p := ⟨(h.pos.trans h.lt).ne'⟩
  let v := (r : ZMod p)⁻¹
  refine ⟨v.val,ZMod.val_lt v,?_⟩
  rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm,
    show (r : ZMod p)*v = ↑(ZMod.val (r : ZMod p) |>.gcd p) from ZMod.mul_inv_eq_gcd _,
    ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt h.lt,Nat.mod_eq_of_lt]
  have := h.small.2
  omega

theorem cross (ht : Inside p t) : ∃ n, p ≤ 2*(n*t) ∧ n*t < p := by
  obtain ⟨ht,hh⟩ := ht
  have he : ∃ n, p ≤ 2*(n*t) := ⟨p,by have := Nat.mul_le_mul_left p ht; omega⟩
  let n := Nat.find he
  have hn : p ≤ 2*(n*t) := Nat.find_spec he
  have hp : n ≠ 0 := fun h => by rw [h,zero_mul] at hn; omega
  have hl : ¬p ≤ 2*((n-1)*t) := Nat.find_min he (show n-1 < n by omega)
  rw [Nat.sub_mul,one_mul] at hl
  exact ⟨n,hn,by omega⟩

theorem inside_equal (hd : Inside p d) (ht : Inside p t) (hm : d ∣ t)
    (hh : ∀ n, Inside p (n*d%p) → Inside p (n*t%p)) : t = d := by
  obtain ⟨k,hk⟩ := hm
  have hk' : 0 < k := Nat.pos_of_ne_zero fun e => ht.1.ne' (hk.trans (by rw [e,mul_zero]))
  by_contra he
  have hk'' : 2 ≤ k := by
    by_contra! hi
    exact he (hk.trans (by rw [show k = 1 by omega,mul_one]))
  obtain ⟨n,hn,hp⟩ := cross ht
  have hn' : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hn; have := ht.1; omega
  have heq : 2*(n*d) < p := by
    rw [mul_comm 2,mul_assoc]
    exact (Nat.mul_le_mul_left n ((Nat.mul_le_mul_left d hk'').trans_eq hk.symm)).trans_lt hp
  have hi := hh n (by rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨Nat.mul_pos hn' hd.1,heq⟩)
  rw [Nat.mod_eq_of_lt hp] at hi
  exact hi.2.not_ge hn

end FracDenom.Swing
