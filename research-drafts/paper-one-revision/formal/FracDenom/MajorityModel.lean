/-
A two-layer realization with the prescribed pair of distinguished positions.
-/
import FracDenom.MajorityPulse

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U : I → Finset Ω} {W : I → I → I → Finset Ω}
variable {x y z a b i j k : I} {t : ℕ} {σ : Equiv.Perm I}

def Model (t : ℕ) (f g h : Equiv.Perm I → ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (W : I → I → I → Finset Ω),
    Cube t W ∧ ∀ σ, weight W σ = f σ ∧ weight (cycle W) σ = g σ ∧
      weight (cycle (cycle W)) σ = h σ

theorem Model.rot {f g h : Equiv.Perm I → ℕ} (p : Model t f g h) : Model t g h f := by
  obtain ⟨Ω,s,W,k,r⟩ := p
  exact ⟨Ω,s,cycle W,k.rot,fun σ => ⟨(r σ).2.1,(r σ).2.2,(r σ).1⟩⟩

theorem Cube.move (p : Cube t W) {σ τ : Equiv.Perm I} (he : weight W σ ≠ weight W τ) :
    Moving t W := by
  rcases p.weights with g|g|g|g
  · obtain ⟨_,_,_,_,h,_⟩ := g
    exact (he ((h σ).trans (h τ).symm)).elim
  · exact g
  · obtain ⟨_,_,_,_,_,_,_,_,h⟩ := g
    exact (he ((h σ).trans (h τ).symm)).elim
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := g
  exact (he ((h σ).trans (h τ).symm)).elim

theorem other (hc : 3 ≤ Fintype.card I) (a : I) : ∃ b, a ≠ b := by
  by_contra! h
  have hs : (univ : Finset I) ⊆ {a} := fun b _ => mem_singleton.mpr (h b).symm
  have := card_le_card hs
  rw [card_univ,card_singleton] at this
  omega

theorem model_two (hc : 3 ≤ Fintype.card I) (y z : I) :
    Model 2 (fun σ => if σ y = z then 0 else 1) (fun _ => 1) (fun _ => 1) := by
  obtain ⟨b,hb⟩ := other hc z
  have p := seed_cube hc hb y z
  refine ⟨_,_,_,p,?_⟩
  have he : weight (seed y z z b) (Equiv.swap y z) ≠ weight (seed y z z b) (Equiv.swap y b) := by
    rw [seed_weight,seed_weight]
    simp [Ne.symm hb]
  obtain ⟨u,v,w,_,_,h,_,hg,hh⟩ := p.move he
  exact fun σ => ⟨seed_weight ..,(hg σ).trans (show v+1=1 by omega),(hh σ).trans (show w+1=1 by omega)⟩

end FracDenom.Majority
