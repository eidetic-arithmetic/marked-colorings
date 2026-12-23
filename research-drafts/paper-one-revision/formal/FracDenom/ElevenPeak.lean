/-
The baseline and the four summands singling out a fold. The
period may be as small as max (L^2) (2L+1).
-/
import FracDenom.ElevenRound

namespace FracDenom.Eleven
open Swing

variable {p s t L : ℕ}

def base (p s : ℕ) := 11*s + 2*off p s
def pitch (p t : ℕ) := p/t+1
def focus (p t s : ℕ) := 3*s + first (t+1) s + triple p (pitch p t) s

structure Window (p L : ℕ) : Prop where
  wide : 2*L < p
  square : L*L ≤ p

theorem interval (L : ℕ) : Window (max (2*L+1) (L*L)) L :=
  ⟨Nat.lt_of_succ_le (le_max_left ..),le_max_right ..⟩

theorem Window.shorten (h : Window p L) (hl : t ≤ L) : Window p t :=
  ⟨by have := h.wide; omega,(Nat.mul_le_mul hl hl).trans h.square⟩

theorem bounds (h : Window p t) (ht : 0 < t) :
    2 < pitch p t ∧ pitch p t ≤ p+1 ∧ t < pitch p t ∧
    p < pitch p t*t ∧ pitch p t*t ≤ p+t := by
  have hl := h.wide
  have hh := Nat.div_mul_le_self p t
  have hd : p < (p/t+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hy : t ≤ p/t := (Nat.le_div_iff_mul_le ht).mpr h.square
  have hx : 2 ≤ p/t := (Nat.le_div_iff_mul_le ht).mpr hl.le
  have := Nat.div_le_self p t
  unfold pitch
  rw [add_mul,one_mul] at hd ⊢
  omega

theorem early (h : Window p t) (ht : 0 < t) (hs : 0 < s) (hl : s ≤ t) :
    focus p t s = base p s + if s = t then 1 else 0 := by
  have hp := h.wide
  obtain ⟨hu,hv,hw,ha,hb⟩ := bounds h ht
  have hd : ¬p ∣ s := fun e => by have := Nat.le_of_dvd hs e; omega
  have he : s ≠ t → pitch p t*s < p := by
    intro e
    have hh := Nat.mul_le_mul_left (pitch p t) (show s+1 ≤ t by omega)
    rw [Nat.mul_succ] at hh
    omega
  have hh : pitch p t*s < p+2*s := by
    rcases eq_or_ne s t with rfl|e
    · omega
    have := he e
    omega
  rw [focus,triple_value (by omega) hu hv hs (by omega) hh,base,off,ite_eq_right hd,
    first,ite_eq_left (show 0 < s ∧ s < t+1 by omega)]
  by_cases e : s = t
  · subst s; rw [ite_eq_left ha,ite_eq_left rfl]; omega
  rw [ite_eq_right (he e).not_gt,ite_eq_right e]
  omega

theorem isolated (h : Window p t) (ht : 0 < t) :
    focus p t t = base p t+1 ∧ ∀ s, s ≠ t → focus p t s ≤ base p s := by
  refine ⟨by simpa using early h ht ht le_rfl,fun s e => ?_⟩
  by_cases he : 0 < s ∧ s < t+1
  · exact le_of_eq (by simpa [e] using early h ht he.1 (by omega))
  have hp := h.wide
  have hh := triple_max (by omega : 2 < p) (bounds h ht).2.1 s
  rw [focus,first,ite_eq_right he,base]
  omega

theorem cost (h : Window p t) (ht : 0 < t) :
    ∃ F, Cost F ∧ ∀ s, F s 0 = focus p t s := by
  have hp := h.wide
  obtain ⟨hu,hv,_⟩ := bounds h ht
  exact ⟨_,(Cost.early (Nat.succ_pos t)).add (triple_price (by omega) hu hv),fun s => by
    simp [focus,charge]⟩

end FracDenom.Eleven
