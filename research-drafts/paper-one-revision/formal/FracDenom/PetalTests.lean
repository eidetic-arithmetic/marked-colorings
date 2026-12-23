/-
The two comparisons of sum 2m, a comparison of sum 3m, and
a change of the input list in a triangle.
-/
import FracDenom.PetalUpper
import FracDenom.ScaleRule
import FracDenom.BalanceLink

namespace FracDenom.Petal
open Balance Excess Halves

abbrev Sketch := Scheme 1

variable {s c d n i : ℕ} {P Q : Rule}

theorem blank : Sketch idle 0 := .nil

theorem _root_.FracDenom.Balance.Scheme.via (p : Sketch P n) (q : Sketch Q i) :
    Sketch (via P Q) (n+i+1) := .node p q.turn blank

theorem low (hs : s ≤ 3) (hc : c+d = 3) : Sketch (lower s c d) 5 := by
  have h := scheme_fan (l := 1) (s := .low s) (t := .low c) (u := .low d)
    hs (show c ≤ 3 by omega) (show d ≤ 3 by omega)
  refine Scheme.edit ?_ (h.second (t := .edge) (by decide))
  intro Ω _ _ k m hn hk A U V
  have hcd : c*m+d*m = k := by rw [← add_mul,hc,hk]
  constructor
  · rintro ⟨hd,H,ha,hu,hv⟩
    exact ⟨hd,covered hd hcd hu hv ha,by simp⟩
  rintro ⟨hd,ha,hf⟩
  obtain ⟨H,hu,hv,hh⟩ := cover_fill hd hcd (hf rfl).1 (hf rfl).2
  change s*m = _ at ha
  exact ⟨hd,H,ha.trans hh.symm,hu.symm,hv.symm⟩

theorem high (hs : 1 ≤ s ∧ s ≤ 3) (hc : c+d = 1) : Sketch (upper s c d) 5 := by
  have h := scheme_fan (l := 1) (s := .low (4-s)) (t := .high c) (u := .high d)
    (show 4-s ≤ 3 by omega) (show c ≤ 3 by omega) (show d ≤ 3 by omega)
  refine Scheme.edit ?_ (h.second (t := .edge) (by decide))
  intro Ω _ _ k m hn hk A U V
  have hcd : c*m+d*m = m := by rw [← add_mul,hc,one_mul]
  have hs' : (4-s)*m+s*m = 4*m := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  constructor
  · rintro ⟨hd,H,ha,hu,hv⟩
    change (4-s)*m ≤ meet H A at ha
    exact ⟨hd,upper_sum hd hk hcd hu hv (by omega : 4*m ≤ s*m+meet H A),by simp⟩
  rintro ⟨hd,ha,hf⟩
  obtain ⟨H,hu,hv,hh⟩ := upper_fill hn hk hd hcd (hf rfl).1 (hf rfl).2
  change _ = s*m at ha
  exact ⟨hd,H,show (4-s)*m = meet H A by omega,hu,hv⟩


def cover := side₂₃ (.high 1) (fan .edge .edge .edge)

theorem cover_rule : Sketch cover 5 :=
  (scheme_fan (by decide) (by decide) (by decide)).second (by decide)

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {m k : ℕ} {X U V : State Ω k}

theorem cover_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : cover.holds false m X U V) : 3*m ≤ meet X U + meet X V := by
  obtain ⟨e,E,a,b,c⟩ := h
  exact across hn hk (by simpa using (show meet U V ≤ 1*m from e)) a b c

theorem fill_cover (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (X U : State Ω k) (hu : m ≤ meet X U ∧ meet X U ≤ 2*m) :
    ∃ V, cover.holds true m X U V ∧ meet X U + meet X V = 3*m := by
  obtain ⟨V,E,e,a,b,c,g⟩ := across_fill hn hk X U hu
  exact ⟨V,⟨show meet U V = 1*m by rw [e,one_mul],E,a,b,c⟩,g⟩

end FracDenom.Petal
