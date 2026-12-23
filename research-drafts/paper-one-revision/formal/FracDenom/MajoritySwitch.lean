/-
The weight drops by one precisely when the two specified positions are paired.
-/
import FracDenom.MajorityMoving

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}
variable {σ : Equiv.Perm I} {D : Finset Ω} {u v w : I}
variable (p : Fault t m b d e y z)
include p

theorem Fault.change (σ : Equiv.Perm I) :
    weight W σ = b + if σ y = z then 0 else 1 := by
  have he := p.sum
  obtain ⟨x,hx,-⟩ := p.avoid y
  by_cases ht : σ y = z
  · simp only [ht,↓reduceIte,add_zero]
    obtain ⟨v,hv⟩ := p.other y
    apply p.cube.read (x := x) (y := v) (d := d+e+2) (by omega)
    · exact (p.first_row (v := v) (w := σ v) (Or.inl hv)).trans
        (by have := p.q v; have := p.r (σ v); omega)
    exact (column_bound (D := ∅) (x := x) m σ
      (fun _ ha _ _ h hi hj => ((p.center_of_column ha h hi hj).2 ht).elim)).trans
      (by simpa using hx)
  simp only [ht,↓reduceIte]
  apply p.cube.read (x := x) (y := y) (d := d+e+1) (by omega)
  · exact (p.first_row (Or.inr (Ne.symm ht))).trans
      (by have := p.low; have := p.r (σ y); omega)
  exact (p.column σ x).trans (Nat.add_le_add_right hx 1)

end FracDenom.Majority
