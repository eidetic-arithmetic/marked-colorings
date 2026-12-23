/-
Fees up to c minus one are governed by subadditivity, attainment, and predecessors of zeros.
-/
import FracDenom.HigherEdit

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

theorem strip (hc : 3 ≤ c) (hl : Floor c h) (hu : ∀ s, h s ≤ c*s+(c-1)) :
    Price h ↔ PriceSeries h ∧ Rise h ∧ Levels.Touch c h := by
  have e : Band c (fun s => c*s) h :=
    ⟨Price.linear c,fun _ => le_rfl,hl,fun s _ => hu s⟩
  rw [e.iff hc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun d => d ⟨1,by decide,rfl⟩,fun d _ => d⟩

def Predecessors (c : ℕ) (g : ℕ → ℕ) := ∀ s, g (s+1) = 0 → g s ≤ c-2

theorem fee_rise (hc : 3 ≤ c) (hu : ∀ s, g s ≤ c-1) :
    Rise (fees c g) ↔ Predecessors c g := by
  unfold Rise Predecessors fees
  simp only [mul_add,mul_one]
  constructor
  · intro h s e
    have := h s
    omega
  intro h s
  have := hu s
  have := h s
  omega

theorem charges (hc : 3 ≤ c) (hu : ∀ s, g s ≤ c-1) :
    Price (fees c g) ↔ PriceSeries g ∧ Predecessors c g ∧ ∃ p > 0, g p = 0 := by
  rw [Higher.strip (h:=fees c g) hc (fun _ => Nat.le_add_right ..)
    (fun s => Nat.add_le_add_left (hu s) _),fee_series,fee_rise hc hu]
  simp [Levels.Touch,fees]

end FracDenom.Higher
