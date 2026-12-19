/-
Axis-parallel grid segments of the ladder. A meeting in both
coordinate ranges certifies a common endpoint.
-/
import FracDenom.LadderBox

namespace FracDenom.Ladder
noncomputable section

variable {D : ℕ} {x y u v : Pin D} {a b c d s t : ℝ}

theorem boxes (hd : 0 < D) (h : x = y ∨ (block D).Adj x y) (e : u = v ∨ (block D).Adj u v)
    (hr : Overlap (vert x) (vert y) (vert u) (vert v))
    (hc : Overlap (hor x) (hor y) (hor u) (hor v)) : Meet x y u v := by
  rcases shape hd h with a|a <;> rcases shape hd e with b|b
  · unfold vert at hr
    rw [← a.1,← b.1] at hr
    have he := (grade_strict (by omega : 0 < 6*D)).injective hr.equal
    unfold hor at hc
    rw [← a.1,← b.1,he] at hc
    rcases Overlap.common (span_pos hd _) hc a.2 b.2 with h|h|h|h
    · exact .inl (Pin.ext he h)
    · exact .inr (.inl (Pin.ext (he.trans b.1) h))
    · exact .inr (.inr (.inl (Pin.ext (a.1.symm.trans he) h)))
    · exact .inr (.inr (.inr (Pin.ext (a.1.symm.trans (he.trans b.1)) h)))
  · exact mixed hd a b hr hc
  · exact (mixed hd b a hr.symm hc.symm).symm
  · rw [← a.2.1,← b.2.1] at hc
    have he := hc.equal
    rcases Overlap.common (by omega : 0 < 6*D) hr a.1 b.1 with h|h|h|h
    · exact .inl (coords_eq hd h he)
    · exact .inr (.inl (coords_eq hd h (he.trans b.2.1)))
    · exact .inr (.inr (.inl (coords_eq hd h (a.2.1.symm.trans he))))
    · exact .inr (.inr (.inr (coords_eq hd h (a.2.1.symm.trans (he.trans b.2.1)))))

theorem stays (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ 1 := by
  constructor <;> nlinarith

theorem less_mix (ha : a < c) (hb : b < c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*a+t*b < c := by
  rcases le_total a b with h|h <;> nlinarith

theorem overlap (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : (1-s)*a+s*b = (1-t)*c+t*d) : Overlap a b c d := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have hx := less_mix h₁ h₃ hs hs'
    have hy := less_mix h₂ h₄ hs hs'
    rcases le_total c d with h|h <;> nlinarith
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have hx := less_mix h₁ h₃ ht ht'
    have hy := less_mix h₂ h₄ ht ht'
    rcases le_total a b with h|h <;> nlinarith

end
end FracDenom.Ladder
