/-
The identity minimizes every synchronized section through a low frame.
-/
import FracDenom.WitnessFrames

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


theorem third (h : 3 ≤ Fintype.card I) (i j : I) : ∃ r, r ≠ i ∧ r ≠ j := by
  by_contra! he
  have sub : (univ : Finset I) ⊆ {i,j} := by
    intro r _
    by_cases hr : r = i
    · simp [hr]
    simp [he r hr]
  have := (card_le_card sub).trans (card_insert_le i {j})
  simp at this
  omega

theorem Low.shows (p : Low L W m f) (S : Finset X) : Shows W f S (tag W f S) := by
  apply Classical.epsilon_spec
  have hf : turn f S (Equiv.refl I) = f := by
    funext x
    ext u
    simp [turn_apply]
  rcases p.slice f S with ⟨b,hb⟩|⟨b,u,v,hb⟩
  · dsimp only at hb
    have := hb (Equiv.refl I)
    rw [hf] at this
    refine ⟨none,fun i j _ => ?_⟩
    simp [flip,hb,this,Hit]
  dsimp only at hb
  have he := hb (Equiv.refl I)
  rw [hf,Equiv.refl_apply,p.eq] at he
  have hk := p.least (turn f S (Equiv.swap u v))
  rw [hb,Equiv.swap_apply_left,ite_eq_left rfl] at hk
  have huv : u=v := by
    split at he <;> first | assumption | omega
  subst v
  rw [ite_eq_left rfl,add_zero] at he
  refine ⟨some u,fun i j hij => ?_⟩
  unfold flip
  rw [hb,p.eq,he]
  by_cases hi : u=i
  · subst i
    simp [Hit,hij.symm]
  by_cases hj : u=j
  · subst j
    simp [Hit,hij]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj,Hit,hi,hj]

end FracDenom.Witness
