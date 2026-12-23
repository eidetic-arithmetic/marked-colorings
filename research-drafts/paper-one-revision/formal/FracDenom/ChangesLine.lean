/-
A common price sequence supports both terminal operations for
every choice of the two sequences of differences. We normalize
the eventual recurrence so that it already holds at its step.
-/
import FracDenom.SwingClass

namespace FracDenom.Changes
open Swing Rings

variable {p q t s k : ℕ} {d : ℕ → ℕ}

structure Line (p : ℕ) (d : ℕ → ℕ) : Prop where
  pos : 0 < p
  bound : ∀ s, d s ≤ s
  next : ∀ s ≥ p, d (s+p) = d s + d p

theorem Line.zero (hp : 0 < p) : Line p (fun _ => 0) :=
  ⟨hp,fun _ => Nat.zero_le _,by simp⟩

theorem Line.mul (h : Line p d) (n : ℕ) : d (p*n) = d p * n := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero (h.bound 0)]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    cases n with
    | zero => simp
    | succ n => rw [h.next _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),ih]

theorem Line.multiple (h : Line p d) (hk : 0 < k) : Line (p*k) d := by
  refine ⟨Nat.mul_pos h.pos hk,h.bound,?_⟩
  have he (s) (hs : p ≤ s) (n : ℕ) : d (s+p*n) = d s + d p*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.mul_succ,← add_assoc,h.next _ (by omega),ih,add_assoc]
  intro s hs
  rw [he s ((Nat.le_mul_of_pos_right _ hk).trans hs),h.mul]

theorem Line.round_bound (h : Line p d) (s : ℕ) : roundUp (d p) p s ≤ s :=
  (rounded h.pos).mpr (Nat.mul_le_mul_right s (h.bound p))

theorem Line.round_next (h : Line p d) (s : ℕ) :
    roundUp (d p) p (s+p) = roundUp (d p) p s + d p := by
  rw [show s+p=p*1+s by omega,rounded_add h.pos,mul_one,add_comm]

def center (p : ℕ) (d : ℕ → ℕ) (s : ℕ) :=
  2*p*off p s+d s-roundUp (d p) p s

theorem Line.at_multiple (h : Line p d) (hs : p ∣ s) :
    d s = roundUp (d p) p s := by
  obtain ⟨n,rfl⟩ := hs
  rw [h.mul,rounded_mul h.pos]

theorem Line.central (h : Line p d) (hs : p ∣ s) : center p d s = 0 := by
  unfold center
  rw [h.at_multiple hs]
  simp [off,hs]

theorem Line.step (h : Line p d) (hs : p ≤ s) :
    center p d (s+p) = center p d s := by
  simp only [center,h.next s hs,h.round_next,off,Nat.dvd_add_self_right]
  omega

theorem Line.range (h : Line p d) (s : ℕ) :
    center p d s ≤ 4*p ∧
    roundUp (d p) p s + center p d s = 2*p*off p s+d s := by
  by_cases hd : p ∣ s
  · rw [h.central hd,h.at_multiple hd]
    simp [off,hd]
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs : s < 2*p
    · have := h.bound s
      have := h.round_bound s
      simp only [center,off,hd,ite_false,mul_one]
      omega
    have ht : s-p+p=s := by omega
    have hh : ¬p ∣ s-p := fun e => hd (ht ▸ dvd_add e (dvd_refl p))
    have hp := h.pos
    have hu := ih (s-p) (by omega) hh
    rw [← ht,h.step (by omega),h.round_next,h.next _ (by omega)]
    simp only [off,hd,hh,ht,ite_false,mul_one] at hu ⊢
    omega

end FracDenom.Changes
