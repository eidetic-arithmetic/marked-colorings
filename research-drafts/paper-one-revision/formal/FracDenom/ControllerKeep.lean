/-
A turn on a group can avoid a specified match without decreasing the weight of a disjoint group.
-/
import FracDenom.MergerBundle

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


open Majority

omit [Fintype X] in
theorem choose_high (p : System U t F) (d : Disjoint P Q) (f : Frame X I) (i j : I) :
    ∃ σ : Equiv.Perm I, σ.symm i ≠ j ∧ face F f P ≤ face F (turn f Q σ) P := by
  have e : face F f P = weight (Merger.cube F f P Q) (Equiv.refl I) := by
    have h := first F f d (Equiv.refl I)
    rw [Merger.identity] at h
    exact h
  have ha (h : ∃ n, ∀ σ, weight (Merger.cube F f P Q) σ = n) :
      ∃ σ : Equiv.Perm I, σ.symm i ≠ j ∧ face F f P ≤ face F (turn f Q σ) P := by
    obtain ⟨σ,hs,_⟩ := avoid_inverse p.size i j i j
    obtain ⟨n,h⟩ := h
    refine ⟨σ,hs,?_⟩
    rw [first F f d,e,h,h]
  rcases (p.cube f P Q).weights with q|q|q|q
  · obtain ⟨a,_,_,_,h,_⟩ := q
    exact ha ⟨a,h⟩
  · obtain ⟨a,_,_,u,v,_,h,_⟩ := q
    obtain ⟨σ,hs,hu⟩ := avoid_inverse p.size i j u v
    refine ⟨σ,hs,?_⟩
    rw [first F f d,e,h,h,ite_eq_right hu]
    split <;> omega
  · obtain ⟨_,_,a,_,_,_,_,_,h⟩ := q
    exact ha ⟨a+1,h⟩
  obtain ⟨_,a,_,_,_,_,_,h,_⟩ := q
  exact ha ⟨a+1,h⟩

end FracDenom.Controller
