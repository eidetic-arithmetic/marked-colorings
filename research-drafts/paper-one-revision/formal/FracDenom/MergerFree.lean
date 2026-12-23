/-
Some three independent matchings have total weight exactly the fold.
-/
import FracDenom.MergerExcess

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


open Blocks
variable {B : I → I → I → Finset Ω}

omit [Fintype X] in
theorem shifted (p : Moving t B) :
    ∃ σ τ ρ : Equiv.Perm I,
      weight B σ + weight (cycle B) τ + weight (cycle (cycle B)) ρ = t := by
  obtain ⟨b,d,e,i,j,h,q,r,s⟩ := p
  refine ⟨Equiv.swap i j,Equiv.refl I,Equiv.refl I,?_⟩
  rw [q,r,s,Equiv.swap_apply_left,ite_eq_left rfl]
  omega

omit [Fintype X] in
theorem free (p : Majority.Cube t B) :
    ∃ σ τ ρ : Equiv.Perm I,
      weight B σ + weight (cycle B) τ + weight (cycle (cycle B)) ρ = t := by
  rcases p.weights with a|a|a|a
  · obtain ⟨_,_,_,e,h,g,u⟩ := a
    exact ⟨Equiv.refl I,Equiv.refl I,Equiv.refl I,by rw [h,g,u,e]⟩
  · exact shifted a
  · obtain ⟨σ,τ,ρ,h⟩ := shifted a
    change _ + weight B ρ = t at h
    exact ⟨ρ,σ,τ,by omega⟩
  obtain ⟨σ,τ,ρ,h⟩ := shifted a
  change weight (cycle (cycle B)) σ + weight B τ + weight (cycle B) ρ = t at h
  exact ⟨τ,ρ,σ,by omega⟩

theorem System.save (p : System U t F) (f : Frame X I) (d : Disjoint P Q) :
    ∃ σ τ ρ : Equiv.Perm I, face F (turn f Q σ) P + face F (turn f P τ) Q =
      face F (turn f Q ρ) (P ∪ Q) := by
  obtain ⟨σ,τ,ρ,h⟩ := free (p.cube f P Q)
  refine ⟨σ.symm,τ,ρ,?_⟩
  rw [first F f d,second F f d,Equiv.symm_symm]
  have := p.section_sum f d ρ
  omega

end FracDenom.Merger
