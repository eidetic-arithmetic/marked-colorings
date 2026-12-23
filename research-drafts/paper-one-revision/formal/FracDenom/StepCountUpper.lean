/-
The exact maximum is an upper bound for every numerator in every regime.
-/
import FracDenom.StepCountComposite
import FracDenom.StepCountChoices
import FracDenom.StepCountExceptions

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem short_bound (v : Slope d a) (w : Loose d a E) (h : Run d a r j c u m l)
    (hf : Few B r j) : E.card ≤ target d B := by
  rcases hf with ⟨rfl,rfl,hr⟩|⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact h.prime v w hr
  · exact h.four v w
  · exact h.eight v w
  exact h.other v w

theorem upper (v : Slope d a) (w : Loose d a E) : E.card ≤ maximum d := by
  by_cases hd : d = 2
  · subst d
    have ha : a = 1 := by have := v.pos; have := v.lt; omega
    subst a
    exact (by_scan w).trans (by decide)
  by_cases he : d = 6 ∨ d = 30 ∨ d = 90
  · exact exceptions v w he
  push Not at he
  have hl : level d < d := by
    have hx := v.pos
    have hy := v.lt
    unfold level
    split_ifs <;> omega
  have hb : 0 < level d := (by decide : 0 < 2).trans_le (limits _).1
  by_contra! hn
  obtain ⟨r,j,c,h,hc⟩ := short_step v w hb ((baseline _ _).trans_lt hn)
  have hr : 2 ≤ r := Nat.lt_of_le_of_lt h.up h.under
  have hj := h.drop
  by_cases hg : r*j ≤ level d
  · obtain ⟨u,m,l,hv⟩ := h.run (hg.trans_lt hl)
    exact hn.not_ge (short_bound v w hv (h.few v he.2.2 hg))
  obtain ⟨hs,hh⟩ := bulk v.den he.1 he.2.1 he.2.2
    ⟨r,by omega⟩ ⟨j,by omega⟩ hr hj hc (lt_of_not_ge hg)
  exact hn.not_ge ((long_bound v w h hs).trans hh)

theorem upper_tests {P : ℕ} (v : Ratio P d) (hu : P < 3*d)
    (hw : Interpolation.Universal (roundUp P d) E) (he : ∀ t ∈ E, ¬ d ∣ t) :
    E.card ≤ maximum d := by
  obtain ⟨a,h,rfl⟩ := of_ratio v hu
  exact upper h ((loose_iff h).mpr ⟨hw,he⟩)

end FracDenom.StepCount
