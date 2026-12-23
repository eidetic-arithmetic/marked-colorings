/-
A comparison between the sum of two counts and a prescribed
multiple of the unit. Each comparison has budget five.
-/
import FracDenom.BalanceRule

namespace FracDenom.Balance
open Excess Halves

variable {s c d : ℕ}

def lower (s c d : ℕ) : Rule :=
  ⟨fun b m A U V => apart U V ∧ cmp b (s*m) (meet A U + meet A V) ∧
    (b = true → meet A U ≤ c*m ∧ meet A V ≤ d*m)⟩

def upper (s c d : ℕ) : Rule :=
  ⟨fun b m A U V => apart U V ∧ cmp b (meet A U + meet A V) (s*m) ∧
    (b = true → c*m ≤ meet A U ∧ d*m ≤ meet A V)⟩

theorem lower_draw (hs : s ≤ 96) (hc : c+d = 96) : Draw (lower s c d) 5 := by
  have h := fan_draw (s := .low s) (t := .low c) (u := .low d)
    hs (show c ≤ 96 by omega) (show d ≤ 96 by omega)
  refine Draw.edit ?_ (h.second (t := .edge) (by decide))
  intro Ω _ _ k m hn hk A U V
  have hcd : c*m+d*m = k := by rw [← add_mul,hc,hk]
  constructor
  · rintro ⟨hd,H,ha,hu,hv⟩
    exact ⟨hd,covered hd hcd hu hv ha,by simp⟩
  rintro ⟨hd,ha,hf⟩
  obtain ⟨H,hu,hv,hh⟩ := cover_fill hd hcd (hf rfl).1 (hf rfl).2
  change s*m = _ at ha
  exact ⟨hd,H,ha.trans hh.symm,hu.symm,hv.symm⟩

theorem upper_draw (hs : 32 ≤ s ∧ s ≤ 96) (hc : c+d = 32) : Draw (upper s c d) 5 := by
  have h := fan_draw (s := .low (128-s)) (t := .high c) (u := .high d)
    (show 128-s ≤ 96 by omega) (show c ≤ 96 by omega) (show d ≤ 96 by omega)
  refine Draw.edit ?_ (h.second (t := .edge) (by decide))
  intro Ω _ _ k m hn hk A U V
  have hcd : c*m+d*m = 32*m := by rw [← add_mul,hc]
  have hs' : (128-s)*m+s*m = 128*m := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  constructor
  · rintro ⟨hd,H,ha,hu,hv⟩
    change (128-s)*m ≤ meet H A at ha
    exact ⟨hd,uncovered hd hk hcd hu hv (by omega : 128*m ≤ s*m+meet H A),by simp⟩
  rintro ⟨hd,ha,hf⟩
  obtain ⟨H,hu,hv,hh⟩ := uncover_fill hn hk hd hcd (hf rfl).1 (hf rfl).2
  change _ = s*m at ha
  exact ⟨hd,H,show (128-s)*m = meet H A by omega,hu,hv⟩

end FracDenom.Balance
