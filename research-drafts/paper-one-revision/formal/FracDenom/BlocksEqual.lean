/-
Each block belonging to the same factor contributes the same number of names.
-/
import FracDenom.BlocksInterchange

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}
variable {L : Finset (Names U I E) → Finset Ω} {r : Equiv.Perm U}

theorem Law.permute (p : Law t d g e L) (hr : ∀ u, g (r u) = g u) (u : U) :
    p.value u = p.value (r u) := by
  refine (p.fixed hr univ {u}).symm.trans ?_
  apply Square.same _ (p.many.panel {r u})
  intro i j
  apply congrArg L
  calc
    _ = (univ.image r).image (base (selectBlock {r u} i j)) := by
      rw [image_image]
      apply congrArg (fun f => univ.image f)
      funext z
      simp [move,base,selectBlock]
    _ = _ := by rw [image_univ_of_surjective r.surjective]

theorem Law.equal (p : Law t d g e L) {u v : U} (h : g u = g v) :
    p.value u = p.value v := by
  have hr : ∀ x, g (Equiv.swap u v x) = g x := by
    intro x
    by_cases hu : x = u
    · simp [hu,h]
    by_cases hv : x = v
    · simp [hv,h]
    rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  simpa using p.permute hr u

end FracDenom.Blocks
