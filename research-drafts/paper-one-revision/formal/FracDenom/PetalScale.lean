/-
Multiply a deviation by any c / 2^t with 0 ≤ c ≤ 2^t on a
single triangle. Each digit costs at most forty operations.
-/
import FracDenom.PetalArithmetic

namespace FracDenom.Petal
open Balance Excess Halves

variable {B c n t : ℕ}

def scale (B c : ℕ) : Rule :=
  ⟨fun b m X Y Z =>
   cmp b (c*meet X Y+B*m) (B*meet X Z+c*m) ∧
   (b = true → m ≤ meet X Y ∧ meet X Y ≤ 2*m)⟩

theorem scale_zero : Sketch (scale 1 0) 1 := by
  refine Scheme.edit ?_ (blank.first (t := .low 1) (by decide))
  intro Ω _ _ k m hn hk X Y Z
  simp [scale,side₁₃,Rule.turn,require,Test.check,Balance.cmp,idle]
  tauto

theorem scale_one : Sketch (scale 1 1) 23 := by
  refine Scheme.edit ?_ line_rule
  intro Ω _ _ k m hn hk X Y Z
  simp [scale,line,Balance.cmp]

theorem skip (hb : 0 < B) (hc : c ≤ B) (p : Sketch (scale B c) n) :
    Sketch (scale (2*B) c) (n+40) := by
  refine Scheme.edit ?_ (skip_rule p)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · intro h
    obtain ⟨U,⟨a,_⟩,e⟩ := skip_le hn hk h
    exact ⟨skip_forward a e,by simp⟩
  rintro ⟨e,g⟩
  have h := g rfl
  obtain ⟨y,l,u,a,q⟩ := skip_backward hb hc h.1 (z := meet X Z) e
  apply skip_fill hn hk (by omega) q
  intro U hu
  exact ⟨by rw [hu]; exact a,g⟩

theorem use_input (hb : 0 < B) (hc : c ≤ B) (p : Sketch (scale B c) n) :
    Sketch (scale (2*B) (B+c)) (n+40) := by
  refine Scheme.edit ?_ ((mean_rule p).grow (by omega))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · intro h
    obtain ⟨U,⟨a,_⟩,e⟩ := mean_le hn hk h
    rw [meet_comm Y X] at a e
    exact ⟨use_forward a e,by simp⟩
  rintro ⟨e,g⟩
  have h := g rfl
  obtain ⟨y,_,_,a,l,u,r,s,q⟩ := use_backward hb hc h (z := meet X Z) e
  apply mean_fill hn hk ⟨l,u⟩ ⟨r,s⟩ q (meet_comm Y X) rfl
  intro U hu
  exact ⟨by rw [meet_comm Y X,hu]; exact a,by rw [meet_comm Y X]; exact g⟩

theorem multiply (hc : c ≤ 2^t) : Sketch (scale (2^t) c) (23+40*t) := by
  induction t generalizing c with
  | zero =>
    rw [pow_zero] at *
    rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
    · exact scale_zero.grow (by decide)
    exact scale_one
  | succ t ih =>
    rw [pow_succ'] at hc
    rw [pow_succ',show 23+40*(t+1) = 23+40*t+40 by omega]
    have hb : 0 < 2^t := by positivity
    by_cases h : c ≤ 2^t
    · exact skip hb h (ih h)
    have u : c-2^t ≤ 2^t := by omega
    have r := use_input hb u (ih u)
    rwa [Nat.add_sub_of_le (by omega : 2^t ≤ c)] at r

end FracDenom.Petal
