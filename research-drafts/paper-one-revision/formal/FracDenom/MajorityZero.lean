/-
The zero sets of the plane counts form a box that the free names must cover.
-/
import FracDenom.MajorityTotals

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

noncomputable def emptyAt (P : I → ℕ) := univ.filter fun i => P i = 0

theorem at_zero : x ∈ emptyAt P ↔ P x = 0 := by simp [emptyAt]

theorem zero_count (P : I → ℕ) :
    Fintype.card I ≤ (emptyAt P).card + mass P := by
  have hp (i) : 1 ≤ (if P i = 0 then 1 else 0) + P i := by split <;> omega
  have hs := sum_le_sum (s := univ) (fun i _ => hp i)
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib,← card_filter,emptyAt,mass]
    using hs

theorem Cover.zero_pos (p : Cover h P Q R M F) : 0 < (emptyAt P).card := by
  obtain ⟨i,hi⟩ := p.zp
  exact card_pos.mpr ⟨i,at_zero.mpr hi⟩

theorem Cover.need (p : Cover h P Q R M F) (hx : x ∈ emptyAt P) (hy : y ∈ emptyAt Q)
    (hz : z ∈ emptyAt R) : h ≤ (hit M F x y z).card := by
  simpa [at_zero.mp hx,at_zero.mp hy,at_zero.mp hz] using p.cell x y z

theorem Cover.gap (p : Cover 1 P Q R M F) :
    M.card + Fintype.card I + 2 ≤
      (emptyAt P).card + (emptyAt Q).card + (emptyAt R).card := by
  have hs := p.total
  rw [mul_one] at hs
  have := zero_count P
  have := zero_count Q
  have := zero_count R
  omega

end FracDenom.Majority
