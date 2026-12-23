/-
A bounded displacement from the rounded slope is a sum of a
fixed number of threshold functions. The subtracted sequence
does not depend on any of the thresholds.
-/
import FracDenom.ChangesLine

open Finset SimpleGraph
namespace FracDenom.Changes
open Swing Rings

variable {p q t s k : ℕ} {d : ℕ → ℕ}

def commonPrice (p s : ℕ) := 3*s+4*p*base (2*p) s+2*p*off p s
def layer (p : ℕ) (d : ℕ → ℕ) (i : ℕ) := {s : ℕ | i < center p d s}

theorem Line.pattern (h : Line p d) (i : ℕ) : Pattern (2*p) (layer p d i) := by
  have hp := h.pos
  have hk : p ∣ 2*p := dvd_mul_left ..
  have hn (s) (hs : p ≤ s) : s+p ∈ layer p d i ↔ s ∈ layer p d i := by
    change i < center p d (s+p) ↔ i < center p d s
    rw [h.step hs]
  refine ⟨by omega,fun s hs => ?_,fun s hs => block_repeat hn (by omega)
    (by omega) hk hs⟩
  have he : ¬p ∣ s%(2*p) := by
    intro he
    change i < center p d s at hs
    rw [h.central ((Nat.dvd_mod_iff hk).mp he)] at hs
    omega
  exact ⟨Nat.pos_of_ne_zero fun e => he (by rw [e]; exact dvd_zero _),
    Nat.mod_lt _ (by omega),fun e => he (by rw [show s%(2*p) = p by omega])⟩

theorem Line.indicator (h : Line p d) (i : ℕ) :
    Price (fun s => base (2*p) s + if i < center p d s then 1 else 0) := by
  classical
  obtain ⟨V,j,G,x,y,he⟩ := (h.pattern i).model
  refine ⟨V,j,G ⊔ edge x y,fun s => ?_⟩
  rw [he.edit]
  by_cases hr : i < center p d s <;> simp [layer,hr]

theorem Line.layers (h : Line p d) : Price (fun s => 4*p*base (2*p) s+center p d s) := by
  convert Price.sum (Finset.range (4*p))
    (fun i s => base (2*p) s + if i < center p d s then 1 else 0)
    (fun i _ => h.indicator i) using 1
  funext s
  have hf : {i ∈ Finset.range (4*p) | i < center p d s} = Finset.range (center p d s) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    have := (h.range s).1
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,hf,card_range,card_range,Nat.cast_id]

theorem circular (hp : 0 < p) (w : ℕ) : Price (fun s => 3*s+roundUp w p s) := by
  convert Price.round hp (show 2*p < 3*p+w by omega) using 1
  funext s
  unfold roundUp
  rw [show (3*p+w)*s+(p-1) = w*s+(p-1)+p*(3*s) by ring,Nat.add_mul_div_left _ _ hp,
    add_comm]

theorem Line.price (h : Line p d) : Price (fun s => commonPrice p s + d s) := by
  convert (circular h.pos (d p)).add h.layers using 1
  funext s
  have := (h.range s).2
  unfold commonPrice
  omega

theorem shared (hp : 0 < p) : Price (commonPrice p) := by
  simpa using (Line.zero hp).price

end FracDenom.Changes
