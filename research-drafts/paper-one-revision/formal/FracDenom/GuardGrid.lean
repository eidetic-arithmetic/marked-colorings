/-
Every legal sample of the positive register factors through two
tags per address. At the first tight fold its output occurs once.
-/
import FracDenom.GuardTail
import FracDenom.RadixBudget

open Finset
namespace FracDenom.Radix.Grid
open Branch

variable {A : Type} {n s : ℕ} {G : Grid A n} {σ : Fin s → Wire A → Bool}

theorem factors (h : G.Program s σ) : Guard.Support σ (2*(n+1)) := by
  classical
  choose f hf using h.1
  let p := fun x => (σ x (.inr false),f x)
  refine ⟨Bool × Place n,inferInstance,p,G.record,by simp [Place],?_⟩
  funext x z
  apply Bool.eq_iff_iff.mpr
  rcases z with ⟨b,_|_,j⟩|(_|_)
  · exact ((hf x b).1 j).trans (((G.filled (p x)) b).1 j).symm
  · exact ((hf x b).2 j).trans (((G.filled (p x)) b).2 j).symm
  · rfl
  · rw [Function.comp_apply]
    change σ x (output A) = true ↔ G.record (p x) (output A) = true
    rw [h.2.1 x,G.display,cell,cell,(hf x).spot,(G.filled _).spot]
    rfl

theorem rare [Fintype A] (G : Grid A n) (hn : 1 ≤ n) :
    ∃ L : Book (Wire A), L.Small 6 ∧ L.cost ≤ cost (Fintype.card A) n ∧
      Guard.Rare L (output A) (scale n) (2*(n+1)) := by
  obtain ⟨L,hl,hc,he⟩ := G.compile
  refine ⟨L,hl,hc,scale_pos n,?_,?_⟩
  · obtain ⟨σ,hσ⟩ := G.witness hn
    refine ⟨σ,(he ..).mpr hσ,?_,factors hσ⟩
    have h₁ : (univ.filter fun x => σ x (output A) = true).card = 1 :=
      Nat.eq_of_mul_eq_mul_left (scale_pos n) ((marked hσ).trans (mul_one _).symm)
    rw [← h₁]
    unfold tally
    congr 2
  · intro s σ h hz
    have hh := marked ((he ..).mp h)
    simpa [hz] using hh.symm

end FracDenom.Radix.Grid
