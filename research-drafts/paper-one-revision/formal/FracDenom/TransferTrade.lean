/-
The sharp joint range of ordinary price, fractional price and independent prefix length.
-/
import FracDenom.TransferMaximum

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}
open Rings Mixed
variable {P d q r k c : ℕ}

theorem achieve (w : Ratio P d) (hl : 0 < L) (hc : 2 ≤ c) (hb : 2 ≤ L → 3 ≤ c)
    (he : P*L ≤ d*(c*L+1)) : ∃ u, Model (roundUp P d) c L u ∧ Base u P d := by
  obtain ⟨u,m⟩ := greatest (Price.circle w) (CeilingTests.three w) hl hc hb
    (compare w (top_ratio hl hc) he)
  exact ⟨u,m,keeps_base (CeilingTests.minimum w) m.range.price m.range.low m.range.last⟩

theorem trade (w : Ratio P d) (hl : 0 < L) :
    (∃ u, Base u P d ∧ u 1 = k ∧ Universal u (Icc 1 L)) ↔
      3 ≤ k ∧ (2 ≤ L → 4 ≤ k) ∧ P*L ≤ d*((k-1)*L+1) := by
  constructor
  · rintro ⟨u,b,rfl,hu⟩
    have hk := (Low.criterion ..).mp hu |>.1
    exact ⟨hk,AllCeilings.four hu,AllCeilings.rate hu (by omega) hl b.floor⟩
  rintro ⟨hk,hb,he⟩
  obtain ⟨u,m,b⟩ := achieve w hl (by omega) (fun _ => by specialize hb ‹_›; omega) he
  exact ⟨u,b,m.ordinary.trans (by omega),m.independent⟩

theorem extremal (hl : 0 < L) (hu : Universal u (Icc 1 L)) (hk : u 1 = c+1)
    (b : Base u P d) (he : P*L = d*(c*L+1)) : u = top c L := by
  refine AllCeilings.rigidity hu hl hk (fun s => ?_)
  apply Nat.le_of_mul_le_mul_left _ b.den
  calc
    d*((c*L+1)*s) = P*L*s := by rw [← mul_assoc,he]
    _ = L*(P*s) := by ring
    _ ≤ L*(d*u s) := Nat.mul_le_mul_left _ (b.floor s)
    _ = _ := mul_left_comm ..

theorem four (w : Ratio P d) (hh : P ≤ 3*d) (hl : 0 < L) :
    ∃ u, Model (roundUp P d) 3 L u ∧ Base u P d ∧ ∀ s, 0 < s → s ≤ L → P*s < d*u s := by
  have hr : P*L < d*(3*L+1) := by
    have := Nat.mul_le_mul_right L hh
    rw [Nat.mul_succ,← mul_assoc,mul_comm d 3]
    have := w.den
    omega
  obtain ⟨u,m,b⟩ := achieve w hl (by decide) (fun _ => le_rfl) hr.le
  refine ⟨u,m,b,fun s hs he => ?_⟩
  rw [m.same.initial _ he]
  exact strictly (top_ratio hl (by decide : 2 ≤ 3)) hr hs

end FracDenom.Transfer
