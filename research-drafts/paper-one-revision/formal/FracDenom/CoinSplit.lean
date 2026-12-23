/-
Subdivide a change with both prescribed totals. Each of the
two smaller changes is in precisely the same extension range.
-/
import FracDenom.CoinMode

open Finset
namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k m i j x y : ℕ} {X A B : State Ω k}

theorem Mode.split (e : Mode m X A B) (t : gap A B = i+j)
    (v : gap X A = gap X B + (x+y)) (a : x ≤ i) (b : y ≤ j) :
    ∃ C, Mode m X A C ∧ Mode m X C B ∧ gap A C = i ∧ gap C B = j ∧
      gap X A = gap X C + x ∧ gap X C = gap X B + y := by
  have l := gap_add X A
  have r := gap_add X B
  have q := e.new
  obtain ⟨R,u,w⟩ := exists_subset_card_eq (show i ≤ (A.val \ B.val).card by rw [gap_count]; omega)
  obtain ⟨P,p,g,c⟩ := take_in (A := X.val) (S := B.val \ A.val) a (by omega)
    (by rw [gap_count,gap_comm]; omega)
  obtain ⟨C,d,f⟩ := deal (A := A) (u.trans sdiff_subset) (diff_left p) w g
  have o := e.old.mono_right u
  have h := d.tally X
  rw [disjoint_iff_inter_eq_empty.mp o,card_empty,c] at h
  have z := gap_add X C
  have y₁ := d.back u p
  have z₁ := (between_iff ..).mp y₁
  have l₁ := e.low
  have l₂ := e.high
  have l₃ := e.len
  rw [gap_comm B C] at z₁
  refine ⟨C,⟨by omega,l₂,by omega,d.grow o⟩,⟨l₁,by omega,by omega,?_⟩,
    f,by omega,by omega,by omega⟩
  intro n g
  obtain ⟨s,h⟩ := mem_inter.mp g
  refine mem_inter.mpr ⟨s,?_⟩
  rcases mem_union.mp (y₁.2 h) with g|g
  · exact (mem_inter.mp (e.mono (mem_inter.mpr ⟨s,g⟩))).2
  exact g

end FracDenom.Coins
