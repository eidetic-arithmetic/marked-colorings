/-
A permutation on three or more rows can avoid two prescribed matches.
-/
import FracDenom.MergerPair

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type}
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I}


variable [Fintype I]

theorem avoid (hc : 3 ≤ Fintype.card I) (i j k r : I) :
    ∃ σ : Equiv.Perm I, σ i ≠ j ∧ σ k ≠ r := by
  obtain ⟨a,hj,hr⟩ := third hc j r
  let τ := Equiv.swap i a
  have ht : τ i = a := Equiv.swap_apply_left _ _
  by_cases e : τ k = r
  · obtain ⟨b,hb,hbr⟩ := third hc a r
    refine ⟨τ.trans (Equiv.swap r b),?_,?_⟩
    · simpa only [Equiv.trans_apply,ht,Equiv.swap_apply_of_ne_of_ne hr hb.symm] using hj
    simpa only [Equiv.trans_apply,e,Equiv.swap_apply_left] using hbr
  exact ⟨τ,ht ▸ hj,e⟩

theorem avoid_inverse (hc : 3 ≤ Fintype.card I) (i j k r : I) :
    ∃ σ : Equiv.Perm I, σ.symm i ≠ j ∧ σ.symm k ≠ r := by
  obtain ⟨σ,e,h⟩ := avoid hc i j k r
  exact ⟨σ.symm,e,h⟩

variable [Fintype X] [Fintype Ω]

theorem Profile.forbid (p : Profile F x M) (hc : 3 ≤ Fintype.card I)
    (hy : y ∈ M.src) (f : Frame X I) :
    ∃ i j, ∀ σ : Equiv.Perm I, σ.symm i ≠ j → one F x (turn f {y} σ) = peak F x := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_cases e : ∃ τ, Loss F x (turn f {y} τ)
  · obtain ⟨τ,hτ⟩ := e
    exact ⟨_,_,fun σ hσ => not_loss.mp (fun a => hσ (p.loss_at hy a hτ))⟩
  exact ⟨Classical.arbitrary I,Classical.arbitrary I,fun σ _ =>
    not_loss.mp fun h => e ⟨σ,h⟩⟩

end FracDenom.Merger
