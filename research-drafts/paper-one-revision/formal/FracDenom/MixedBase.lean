/-
The tight folds of an arbitrary graph price, and the converse
direction condition for a realization with one extra name.
-/
import FracDenom.MixedProgram
import FracDenom.DescentFull

open SimpleGraph Finset
namespace FracDenom.Mixed
open Rings Swing Tables

structure Base (f : ℕ → ℕ) (p k : ℕ) : Prop extends Ratio p k where
  price : Price f
  floor : ∀ s, p*s ≤ k*f s
  touch : ∃ s, 0 < s ∧ p*s = k*f s

variable {p k s t : ℕ} {f : ℕ → ℕ} {I V : Type}
    {G : SimpleGraph V} {a : I → V} {R : Interpolation.Record f I}

theorem Base.scale (h : Base f p k) : Low.Scale f k := Low.scale h.price h.toRatio h.floor

theorem Base.series (h : Base f p k) : PriceSeries f := by
  obtain ⟨V,i,G,u⟩ := h.price
  rw [← funext u]
  exact foldPrice.series G

def Base.tight (h : Base f p k) : AddSubmonoid ℕ where
  carrier := {s | p*s = k*f s}
  zero_mem' := by change p*0 = k*f 0; rw [h.series.zero,mul_zero,mul_zero]
  add_mem' := by
    intro s t hs ht
    refine (h.floor _).antisymm ?_
    change p*s = k*f s at hs
    change p*t = k*f t at ht
    rw [mul_add,hs,ht,← mul_add]
    exact Nat.mul_le_mul_left _ (h.price.subadd ..)

theorem Base.on (h : Base f p k) : s ∈ h.tight ↔ p*s = k*f s := Iff.rfl

theorem Base.grid (h : Base f p k) :
    s ∈ h.tight ↔ ∃ t, s = k*t ∧ f s = p*t := by
  refine ⟨fun e => Distant.grid_eq h.toRatio e,?_⟩
  rintro ⟨t,rfl,ht⟩
  rw [h.on,ht,mul_left_comm]

theorem Base.late (h : Base f p k) (m : ℕ) : ∃ s, m ≤ s ∧ s ∈ h.tight := by
  obtain ⟨s,hs,he⟩ := h.touch
  exact ⟨m*s,Nat.le_mul_of_pos_right _ hs,by simpa using h.tight.nsmul_mem (h.on.mpr he) m⟩

theorem Base.directions [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (h : Base f p k) (e : Low.Boundary G a f R) :
    Directions p k (spectrum p k G a) := by
  obtain ⟨s,hs,he⟩ := h.late (Descent.threshold p k (limit a) (height (Fintype.card I)) k)
  have hu : Descent.FreeAt G a s (f s+1) := e.extra (Nat.lt_succ_self _)
  have hv := h.on.mp he
  have hn : p*s ≤ k*(f s+1) := by rw [hv,Nat.mul_succ]; omega
  apply (full_iff h.den).mp
  exact hu.full h.toRatio hn (by rw [hv,Nat.mul_succ,Nat.add_sub_cancel_left]; exact hs)

end FracDenom.Mixed
