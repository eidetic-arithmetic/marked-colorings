/-
Extending a separate fold on the common neighborhood by empty lists.
-/
import FracDenom.NeighborhoodSplit

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}


noncomputable def shared (G : SimpleGraph V) (x y : V) (s : ℕ) (v : V) :=
  if v ∈ meet G x y then s else 0

theorem core_cover (h : HasFold (core G x y) s n) :
    Serves (G ⊔ edge x y) (shared G x y s) n := by
  obtain ⟨Ω,i,rfl,⟨f⟩⟩ := h
  let L (v : V) := if p : v ∈ meet G x y then f.colors ⟨v,p⟩ else ∅
  refine ⟨Ω,i,L,rfl,?_,on_closed ?_ ?_⟩
  · intro v
    by_cases p : v ∈ meet G x y <;> simp only [shared,L,p,↓reduceDIte,↓reduceIte,f.size,card_empty,le_refl]
  · intro i j g
    by_cases a : i ∈ meet G x y
    · by_cases b : j ∈ meet G x y
      · simp only [L,a,b,↓reduceDIte]
        exact f.separate (show (core G x y).Adj ⟨i,a⟩ ⟨j,b⟩ from g)
      simp only [L,b,↓reduceDIte]; simp
    simp only [L,a,↓reduceDIte]; simp
  simp [L,meet]

end FracDenom.Neighborhood
