/-
Each binary digit uses at most 67 elementary operations. The
inequality holds for every coloring, and at equality every
prescription of the actual lists in the central range extends.
-/
import FracDenom.BalanceSignal

namespace FracDenom.Balance
open Excess Halves

variable {B d r : ℤ} {n t : ℕ}

theorem signed (_hB : 0 < B)
    (base : ∀ d : ℤ, 0 ≤ d → d ≤ B → Draw (signal B d r) n)
    (hd : -B ≤ d ∧ d ≤ B) : Draw (signal B d r) (n+6) := by
  by_cases h : 0 ≤ d
  · exact (base d h hd.2).grow (by omega)
  simpa using reverse_sign (by omega : 0 ≤ -d) (base (-d) (by omega) (by omega))

theorem split_digit (_hb : 0 < B) (hr : 0 ≤ r ∧ r < 2*B) :
    ∃ (s : ℤ) (i : ℕ), 0 ≤ s ∧ s < B ∧ i ≤ 1 ∧ r = s+B*i := by
  by_cases h : r < B
  · exact ⟨r,0,hr.1,h,by decide,by simp⟩
  exact ⟨r-B,1,by omega,by omega,le_rfl,by simp⟩

theorem multiply (t : ℕ) (hd : -(2^t) ≤ d ∧ d ≤ 2^t) (hr : 0 ≤ r ∧ r < 2^t) :
    Draw (signal (2^t) d r) (41+67*t) := by
  induction t generalizing d r with
  | zero =>
    rw [pow_zero] at *
    have : r = 0 := by omega
    subst r
    refine signed (n := 35) (by decide) ?_ hd
    intro c hc hu
    rcases show c = 0 ∨ c = 1 by omega with rfl|rfl
    · exact zero.grow (by decide)
    exact one
  | succ t ih =>
    rw [pow_succ',show 41+67*(t+1) = 41+67*t+61+6 by omega]
    rw [pow_succ'] at hd hr
    have hb : (0:ℤ) < 2^t := by positivity
    refine signed (by omega) ?_ hd
    intro c hc hu
    obtain ⟨s,i,hs,hh,hi,rfl⟩ := split_digit hb hr
    have hh' : -(2^t) ≤ c-2^t ∧ c-2^t ≤ 2^t := by omega
    have h := digit hb hh' ⟨hs,hh⟩ hi (ih hh' ⟨hs,hh⟩)
    rwa [show 2^t+(c-2^t) = c by omega] at h

theorem small (d r : ℕ) (hd : 0 < d) (hr : r < d) (ht : d ≤ 2^t) :
    Draw (side₁₃ (.high 32) (signal (2^(t+1)) (2*d) r)) (109+67*t) := by
  have hp : (d:ℤ) ≤ 2^t := by exact_mod_cast ht
  rw [show 109+67*t = 41+67*(t+1)+1 by omega]
  exact (multiply _ (by rw [pow_succ']; omega)
    (by rw [pow_succ']; omega)).first (by decide)

end FracDenom.Balance
