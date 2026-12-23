/-
Forgetting rows of a histogram preserves the grade and commutes
with disjoint union of palettes. Switches can therefore be read
using the support before forgetting their endpoints.
-/
import FracDenom.MixedFinite
import FracDenom.AcrossFinite
import FracDenom.LowMatching

open Finset SimpleGraph
namespace FracDenom.Mixed
open Tables

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {p k s n t : ℕ} {z : Record M}

def projection (ι : I → M) : Record M →+ Record I where
  toFun z := (z.1,fun b => ∑ w ∈ univ.filter (fun w : Word M => w ∘ ι = b), z.2 w)
  map_zero' := Prod.ext rfl (by funext; simp)
  map_add' x y := Prod.ext rfl (by funext; simp [sum_add_distrib])

omit [DecidableEq I] in
theorem project {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ι : I → M) (X : M → Finset Ω) :
    projection ι (t,data X) = (t,data (X ∘ ι)) :=
  Across.project ι (x := Sample.pack t 0 (data X)) (X := X) rfl

theorem valid (ι : I → M) (hz : Valid p k z) : Valid p k (projection ι z) := by
  obtain ⟨Ω,i,j,f,hn,he⟩ := (spectrum_iff _ _ z).mp ((unrestricted z).mpr hz)
  rw [data_of_fold] at he
  have hh : (z.1,data (f.colors ∘ id)) = z := Prod.ext rfl he
  have h := valid_fold ι f hn
  rw [data_of_fold] at h
  rw [← hh,project]
  exact h

omit [DecidableEq M] in
theorem ordinary {Ω : Type} [Fintype Ω] [DecidableEq Ω] (X : M → Finset Ω)
    (x y : M) : (∀ w, data X w ≠ 0 → w x → ¬w y) ↔ Disjoint (X x) (X y) := by
  constructor
  · intro h
    exact disjoint_left.mpr fun o ho he => h _ (Across.present X o) (decide_eq_true ho)
      (decide_eq_true he)
  intro h w hw ha hb
  obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  rw [← (mem_filter.mp ho).2] at ha hb
  exact disjoint_left.mp h (of_decide_eq_true ha) (of_decide_eq_true hb)

end FracDenom.Mixed
