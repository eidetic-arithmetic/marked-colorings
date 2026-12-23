/-
Splicing at a lower rate with an exact ceiling tail.
-/
import FracDenom.TransferInterval
import FracDenom.AllCeilingsEndpoint
import FracDenom.SpliceTight

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}
open Rings Mixed
variable {P d q r k c : ℕ}

theorem keeps_base (m : Base f P d) (hu : Price u) (he : f ≤ u) (hl : FiniteChange f u) :
    Base u P d := by
  refine ⟨m.toRatio,hu,fun s => (m.floor s).trans (Nat.mul_le_mul_left _ (he s)),?_⟩
  obtain ⟨B,hB⟩ := hl
  obtain ⟨s,hs,hv⟩ := m.late (B+1)
  exact ⟨s,by omega,by rw [hB _ (by omega)]; exact m.on.mp hv⟩

theorem compare (w : Ratio P d) (m : Base h q r) (hr : P*r ≤ d*q) : roundUp P d ≤ h := by
  intro s
  rw [rounded w.den]
  apply Nat.le_of_mul_le_mul_left _ m.den
  calc
    r*(P*s) = P*r*s := by ring
    _ ≤ d*q*s := Nat.mul_le_mul_right _ hr
    _ = d*(q*s) := mul_assoc ..
    _ ≤ d*(r*h s) := Nat.mul_le_mul_left _ (m.floor s)
    _ = _ := mul_left_comm ..

theorem strictly (m : Base h q r) (hr : P*r < d*q) (hs : 0 < s) : P*s < d*h s := by
  apply lt_of_mul_lt_mul_left _ m.den.le
  calc
    r*(P*s) = P*r*s := by ring
    _ < d*q*s := Nat.mul_lt_mul_of_pos_right hr hs
    _ = d*(q*s) := mul_assoc ..
    _ ≤ d*(r*h s) := Nat.mul_le_mul_left _ (m.floor s)
    _ = _ := mul_left_comm ..

theorem lower (w : Ratio P d) (m : Base h q r) (hr : P*r ≤ d*q) (L : ℕ) :
    ∃ u, Approx (roundUp P d) h L u ∧ Same L h u ∧ Base u P d := by
  obtain ⟨u,hu,e⟩ := preserve (Price.circle w) (CeilingTests.three w) m.price (compare w m hr) L
  exact ⟨u,hu,e,keeps_base (CeilingTests.minimum w) hu.price hu.low hu.last⟩

theorem late (w : Ratio P d) (m : Base h q r) (hr : P*r < d*q) (L : ℕ) :
    ∃ u, Approx (roundUp P d) h L u ∧ Same L h u ∧ Base u P d ∧
      ∀ s, 0 < s → s ≤ L → P*s < d*u s := by
  obtain ⟨u,hu,e,b⟩ := lower w m hr.le L
  exact ⟨u,hu,e,b,fun _ hs hl => by rw [e.initial _ hl]; exact strictly m hr hs⟩

end FracDenom.Transfer
