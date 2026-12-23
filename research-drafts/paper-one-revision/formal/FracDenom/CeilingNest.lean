/-
Take successive mediants and retain the minimal budgets of all
previous tests. The determinant remains one.
-/
import FracDenom.WindowsCeiling

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

theorem reduced (e : n*k = p*t+1) : Nat.Coprime p k :=
  (Farey.coprime (show k*n = t*p+1 by rw [mul_comm k,mul_comm t,e])).symm

theorem first (hr : 0 < r) : Stars.Pair (4*r+4) (2*r+1) (2*r+1) r := by
  have e : (2*r+1)*(2*r+1) = (4*r+4)*r+1 := by ring
  exact ⟨⟨by omega,by omega,reduced e⟩,⟨hr,by omega,Farey.coprime e⟩,
    e,by omega,by omega,by omega⟩

theorem advance (d : Stars.Pair p k n t) :
    Stars.Pair (3*p+2*n) (3*k+2*t) (n+p) (t+k) := by
  have h₁ := d.space
  have h₂ := d.small.room
  have h₃ := d.depth
  have he : (n+p)*(3*k+2*t) = (3*p+2*n)*(t+k)+1 := by
    nlinarith only [d.gap]
  exact ⟨⟨by omega,by omega,reduced he⟩,⟨by omega,by omega,Farey.coprime he⟩,
    he,by omega,by omega,by omega⟩

theorem upward (d : Stars.Pair p k n t) (s : ℕ) :
    roundUp p k s ≤ roundUp (3*p+2*n) (3*k+2*t) s :=
  Windows.compare d.large.den (advance d).large.den (by nlinarith only [d.gap]) _

theorem keep (d : Stars.Pair p k n t) (hs : s < k) :
    roundUp p k s = roundUp (3*p+2*n) (3*k+2*t) s := by
  apply (upward d s).antisymm
  rw [Windows.same d hs]
  exact Windows.compare (advance d).large.den d.small.den (by nlinarith only [d.gap]) _

theorem promote {f g : ℕ → ℕ} (hg : Price g) (h : f ≤ g) (he : f t = g t)
    (ht : Price (bump f t)) : Price (bump g t) := by
  have hh := ht.maximum hg
  have eq : (fun i => max (bump f t i) (g i)) = bump g t := by
    funext i
    by_cases e : i = t
    · simp [bump,e,he]
    simp [bump,e,h i]
  rwa [eq] at hh

end FracDenom.CeilingTests
