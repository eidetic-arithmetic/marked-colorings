/-
One new averaging operation supplies two independent binary digits.
Working back from the requested integer avoids all intermediate rounding.
-/
import FracDenom.DyadCode

namespace FracDenom.Dyad

variable {s r i j x t w : ℕ}

def At (s r w i j x : ℕ) :=
  5*s*w+2*s*i = (x+40*r)*w + 4*r*j

theorem At.bounds (he : At s r w i j x) (hw : 0 < w) (hi : i ≤ w) (hj : j ≤ w) :
    5*s ≤ x+44*r ∧ x+40*r ≤ 7*s := by
  unfold At at he
  constructor
  · apply le_of_mul_le_mul_right _ hw
    linarith only [he,Nat.mul_le_mul_left (4*r) hj,Nat.zero_le (s*i)]
  · apply le_of_mul_le_mul_right _ hw
    linarith only [he,Nat.mul_le_mul_left (2*s) hi,Nat.zero_le (r*j)]

theorem split_bit (hi : i ≤ w*2) : ∃ b ≤ 1, ∃ u ≤ w, i = u+b*w := by
  by_cases e : i ≤ w
  · exact ⟨0,by decide,i,e,by simp⟩
  · exact ⟨1,by decide,i-w,by omega,by rw [one_mul]; omega⟩

theorem bits (h : 44*r ≤ s) (hi : i ≤ 2^t) (hj : j ≤ 2^t) (he : At s r (2^t) i j x) :
    Code (4*s) (4*r) x (111+90*t) := by
  induction t generalizing i j x with
  | zero =>
    rw [pow_zero] at hi hj
    simp only [At,pow_zero,mul_one] at he
    rw [show x = digit s r i j by unfold digit; omega]
    exact digit_cases h hi hj
  | succ t ih =>
    obtain ⟨hx,hX⟩ := he.bounds (by positivity) hi hj
    rw [pow_succ] at hi hj he
    obtain ⟨b,hb,u,hu,rfl⟩ := split_bit hi
    obtain ⟨c,hc,v,hv,rfl⟩ := split_bit hj
    let y := 2*x+40*r+4*r*c-(5*s+2*s*b)
    have hb' : 2*s*b ≤ 2*s := by simpa using Nat.mul_le_mul_left (2*s) hb
    have hc' : 4*r*c ≤ 4*r := by simpa using Nat.mul_le_mul_left (4*r) hc
    have hy : y+(5*s+2*s*b) = 2*x+40*r+4*r*c := by unfold y; omega
    have he' : At s r (2^t) u v y := by
      unfold At at he ⊢
      linarith only [he,congrArg (fun z => z*2^t) hy]
    obtain ⟨hl,hh⟩ := he'.bounds (by positivity) hu hv
    have h₁ := ih hu hv he'
    have h₂ := seed_cases h hb hc
    have h₃ : 4*s+4*r ≤ seed s r b c ∧ seed s r b c ≤ 2*(4*s)+4*r ∧
        y+seed s r b c = 2*x+6*(4*r) := by unfold seed; omega
    exact (h₁.mean h₂ (by omega) h₃.1 (by omega) h₃.2.1
      (by omega) (by omega) h₃.2.2).grow (by omega)

end FracDenom.Dyad
