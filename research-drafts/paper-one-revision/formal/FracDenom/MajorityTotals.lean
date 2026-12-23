/-
Applications of the incidence bounds to a whole cube and a plane at a zero count.
-/
import FracDenom.MajorityMass

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

theorem Cover.free_bound (p : Cover h P Q R M F) : M.card ≤ Fintype.card I + 1 := by
  have hs := p.size
  have H : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have h₁ := p.box univ univ univ
  have h₂ := box_incidence p.free H H H (by rw [card_univ]; omega)
  simp only [card_univ] at h₁ h₂
  exact number hs p.total h₁ h₂

theorem Cover.plane_bound (p : Cover h P Q R M F) : mass P + 2 < 2 * Fintype.card I := by
  obtain ⟨i,hi⟩ := p.zp
  have hs := p.size
  have H : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have h₁ := p.box {i} univ univ
  have h₂ := box_incidence p.free (singleton_nonempty i) H H (by rw [card_univ,card_singleton]; omega)
  simp only [card_univ,card_singleton,sum_singleton,hi,one_mul] at h₁ h₂
  exact plane hs p.total h₁ h₂ p.free_bound

end FracDenom.Majority
