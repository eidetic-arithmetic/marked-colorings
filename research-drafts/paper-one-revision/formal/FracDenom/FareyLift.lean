/-
The numerical consequence. Impose a new budget just below
the slope of a forbidden coloring and retain that prohibition.
-/
import FracDenom.FareyProject
import FracDenom.FiveWindow

open Finset SimpleGraph
namespace FracDenom.Farey
open Swing Splice Rings

variable {p k n t : ℕ} {f : ℕ → ℕ}

theorem protect (d : Neighbors p k n t) (hf : Price f) (hl : ∀ s, n*s ≤ t*f s)
    (he : n < f t) : ∃ g, Price g ∧ g ≤ f ∧ n < g t ∧ g k ≤ p := by
  have : NeZero n := ⟨(d.small.den.trans d.small.lt).ne'⟩
  obtain ⟨q,_,hq⟩ := Erasure.choose_step hf 0
  let P := Erasure.layer hq (Erasure.none q) hl
  let G := Palettes.graph P
  have hg : ∀ s, foldPrice G s = f s := (Erasure.recognizes hq hl).mp hf
  let H := tensor G (kg p k d.large.den)
  refine ⟨foldPrice H,⟨_,inferInstance,H,fun _ => rfl⟩,fun s =>
    (Splice.fst _ (foldPrice.has G s)).bound.trans_eq (hg s),?_,(cheaper d G).bound⟩
  exact lt_of_not_ge fun hu => he.not_ge ((hg t).symm.trans_le
    ((products d P).mp (foldPrice.le.mp hu)).bound)

def cost (n t s : ℕ) := roundUp n t s + if s = t then 1 else 0

theorem at_fold (h : Ratio n t) : cost n t t = n+1 := by
  have hh : roundUp n t t = n := by simpa using rounded_mul h.den n 1
  simp [cost,hh]

theorem stay (d : Neighbors p k n t) :
    ∃ g, Price g ∧ g ≤ cost n t ∧ g t = n+1 ∧ g k ≤ p := by
  have he := at_fold d.small
  have hu (s : ℕ) : n*s ≤ t*cost n t s :=
    (rounded d.small.den).mp (Nat.le_add_right ..)
  obtain ⟨g,hg,hl,hb,hk⟩ := protect d (show Price (cost n t) from Five.transfer d.small)
    hu (by omega)
  exact ⟨g,hg,hl,((hl t).trans_eq he).antisymm hb,hk⟩

end FracDenom.Farey
