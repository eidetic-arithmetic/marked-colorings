/-
Prices under arbitrary increases through the top level, including infinite changes.
-/
import FracDenom.HigherLower

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

variable (a : Band c f h)
include a

theorem Band.sufficient (hc : 3 ≤ c) (hs : PriceSeries h) (hr : Rise h)
    (ht : Levels.Touch c f → Levels.Touch c h) : Price h := by
  obtain ⟨B,hb,hd⟩ := a.determined hs ht
  obtain ⟨u,hu,hl,he⟩ := Higher.realize_lower hc hs a.above hr hb hd
  have hm : (fun s => max (f s) (u s)) = h := by
    funext s
    refine le_antisymm (max_le (a.le s) (hl s)) ?_
    by_contra! hn
    obtain ⟨hx,hy⟩ := max_lt_iff.mp hn
    have hb := a.cap s hx
    have hh := a.floor s
    have hk := he s (h s-c*s-1) (by omega) (by omega)
    omega
  rw [← hm]
  exact a.base.maximum hu

theorem Band.iff (hc : 3 ≤ c) :
    Price h ↔ PriceSeries h ∧ Rise h ∧ (Levels.Touch c f → Levels.Touch c h) :=
  ⟨fun y => ⟨series y,rising hc y a.above,a.necessary y⟩,
    fun y => a.sufficient hc y.1 y.2.1 y.2.2⟩

theorem Band.finite (hc : 3 ≤ c) (he : ∀ i ≥ B, h i = f i) :
    Price h ↔ PriceSeries h ∧ Rise h := by rw [a.iff hc,and_iff_left (a.touch_of_tail he)]

theorem Band.rise (hc : 3 ≤ c) :
    Rise h ↔ ∀ t, f t < h t → h t = c*t+(c-1) → c*(t+1) < h (t+1) := by
  constructor
  · intro g t _ e
    have := g t
    rw [mul_add,mul_one]
    omega
  intro p t
  rcases (a.le t).eq_or_lt with e|e
  · rw [← e]
    exact (rising hc a.base a.floor t).trans (a.le _)
  have h₁ := a.cap t e
  have h₂ := a.above (t+1)
  have h₃ := p t e
  rw [mul_add,mul_one] at h₂ h₃
  omega

end FracDenom.Higher
