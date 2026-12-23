/-
Exactly which bounded excess functions occur above the integer line.
-/
import FracDenom.LevelsEdits

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

theorem strip (hc : 3 ≤ c) (hl : Floor c h) (hu : ∀ s, h s ≤ c*s+(c-2)) :
    Price h ↔ PriceSeries h ∧ Touch c h := by
  have he : Edit c (fun s => c*s) h :=
    ⟨Price.linear c,fun _ => le_rfl,hl,fun s _ => hu s⟩
  rw [he.iff hc]
  exact and_congr_right fun _ => ⟨fun e => e ⟨1,by decide,rfl⟩,fun e _ => e⟩

def fees (c : ℕ) (g : ℕ → ℕ) (s : ℕ) := c*s+g s

theorem fee_series : PriceSeries (fees c g) ↔ PriceSeries g := by
  constructor
  · intro h
    refine ⟨by simpa [fees] using h.zero,fun x y => ?_⟩
    have hh := h.add x y
    simp only [fees,mul_add] at hh
    omega
  intro h
  refine ⟨by simp [fees,h.zero],fun x y => ?_⟩
  simp only [fees,mul_add]
  have := h.add x y
  omega

theorem charges (hc : 3 ≤ c) (hu : ∀ s, g s ≤ c-2) :
    Price (fees c g) ↔ PriceSeries g ∧ ∃ p > 0, g p = 0 := by
  rw [strip (h := fees c g) hc (fun _ => Nat.le_add_right ..) (fun s => Nat.add_le_add_left (hu s) _),
    fee_series]
  simp [Touch,fees]

theorem finite (hc : 3 ≤ c) (a : Edit c f h) (he : ∀ s ≥ B, h s = f s) :
    Price h ↔ PriceSeries h := by
  refine ⟨series,fun hs => a.sufficient hc hs ?_⟩
  rintro ⟨p,hp,ht⟩
  let k := B+1
  have hk : 0 < k := by unfold k; omega
  have hl : B ≤ k*p := le_trans (Nat.le_succ B) (Nat.le_mul_of_pos_right _ hp)
  refine ⟨k*p,Nat.mul_pos hk hp,?_⟩
  rw [he _ hl]
  refine le_antisymm ?_ (a.floor _)
  exact ((series a.base).mult_le k p).trans_eq (by rw [ht,mul_left_comm])

end FracDenom.Levels
