/-
A cut and its complement have equal labels.
-/
import FracDenom.WitnessRecover

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


theorem Low.full (p : Low L W m f) : tag W f univ = none := by
  apply p.inactive
  intro i j _
  rw [show mix f univ i j = row f i by ext; simp [mix,row]]
  exact (p.bounded f i).trans_eq p.eq

theorem Low.compl (p : Low L W m f) (S : Finset X) : tag W f Sᶜ = tag W f S := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<3) p.size)
  let r : I := Classical.arbitrary I
  apply recover p.size r
  intro s h
  have e : mix f Sᶜ s r = mix f S r s := by
    funext x
    by_cases hx : x ∈ S <;> simp [mix,hx]
  rw [p.hit _ h,e,← p.hit _ h.symm]
  exact or_comm

end FracDenom.Witness
