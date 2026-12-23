/-
After extending the long side, return along its geodesic by
the other anchored distance. The difference of the two moves
is exactly the multiplicity.
-/
import FracDenom.CoinOut

open Finset
namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k m x : ℕ} {X A B D : State Ω k}

theorem Mode.back (e : Mode m X A B) (v : gap X A = gap X B + x)
    (h : 2*x ≤ gap A B) (f : gap X B = gap X D)
    (g : gap A D = gap A B + gap X B) (u : (X.val ∩ (D.val \ A.val)).card = gap A B) :
    ∃ E, Mode m X E D ∧ gap X A = gap X E ∧ gap X A = gap A E ∧
      gap A B = gap E D+x := by
  have l := e.low
  have t := e.len
  have a := gap_add X A
  have d := gap_add X D
  have w : (X.val ∩ (A.val \ D.val)).card + x = gap A B := by
    have y := remove X.val A.val (A.val \ D.val) sdiff_subset
    have z := remove X.val D.val (D.val \ A.val) sdiff_subset
    rw [show A.val \ (A.val \ D.val) = A.val ∩ D.val by ext; simp,← meet] at y
    rw [show D.val \ (D.val \ A.val) = D.val ∩ A.val by ext; simp,
      inter_comm D.val A.val,← meet] at z
    omega
  obtain ⟨R,r,b,i⟩ := take_in (A := X.val) (S := D.val \ A.val)
    (a := x) (b := gap A B-x) (by omega) (by omega)
    (by rw [gap_count,gap_comm D A]; omega)
  obtain ⟨P,p,c,j⟩ := take_in (A := X.val) (S := A.val \ D.val)
    (a := 0) (b := gap A B-x) (by omega) (by omega)
    (by rw [gap_count]; omega)
  obtain ⟨E,y,z⟩ := deal (A := D) (r.trans sdiff_subset) (diff_left p) b c
  have q := (between_iff ..).mp (y.back r p)
  rw [gap_comm D A] at q
  have o := y.tally X
  have s := gap_add X E
  have a₁ := e.high
  have zz := gap_comm E D
  have n : Disjoint X.val P := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp j)
  exact ⟨E,⟨by omega,by omega,by omega,y.shrink n⟩,by omega,by omega,by omega⟩

theorem Mode.shear [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (e : Mode m X A B) (v : gap X A = gap X B + x) (h : 2*x ≤ gap A B) :
    ∃ D E, Mode m X E D ∧ regular.holds true m X B D ∧ regular.holds true m X A E ∧
      Wide.path.holds true m A D B ∧ Wide.path.holds true m A D E ∧
      gap A B = gap E D+x ∧ gap X E = gap X D+x := by
  obtain ⟨D,a,b,g,u⟩ := e.long hn hk v
  obtain ⟨E,r,y,z,o⟩ := e.back v h a g u
  have l := e.high
  exact ⟨D,E,r,⟨a,b,fun _ => by omega⟩,⟨y,z,fun _ => l⟩,
    show gap A D = gap A B + gap D B by rw [gap_comm D B,← b,g],
    show gap A D = gap A E + gap D E by rw [gap_comm D E]; omega,
    o,by omega⟩

end FracDenom.Coins
