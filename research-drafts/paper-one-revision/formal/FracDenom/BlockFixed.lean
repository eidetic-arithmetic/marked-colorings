/-
When every block has a prescribed total, a solution may be
chosen with at most one column per block plus one per binary
equation. The common denominator satisfies the same bound.
-/
import FracDenom.BlockPoint

open Finset
namespace FracDenom.Blocks
noncomputable section
open Classical LPBasis

variable {C B U : Type} [Fintype C] [Fintype B] [DecidableEq B] [Fintype U]
    {l : C → B} {z : B → ℕ} {x : C → ℝ} {A : U → C → ℤ} {r : U → ℤ}

theorem all (he : ∀ b, ∑ j ∈ univ.filter (fun j => l j = b), x j = z b)
    (hx : Feas A r x) (ha : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∃ y : C → ℝ, (∀ b, ∑ j ∈ univ.filter (fun j => l j = b), y j = z b) ∧
      Feas A r y ∧ (∀ j, x j = 0 → y j = 0) ∧
      (supp y).card ≤ (univ.filter (fun b => z b ≠ 0)).card + Fintype.card U ∧
      ∃ q, 0 < q ∧ q ≤ rayBound (Fintype.card U) ∧ Clears q y := by
  let g (i) : Option B := some (l i)
  let u : Option B → ℕ := fun b => b.elim 0 z
  have hh : Fixed g none u x := by
    rintro (_|b) hb
    · exact (hb rfl).elim
    · simpa [g,u] using he b
  obtain ⟨y,hy,hv,hs,_,hn,hq⟩ := compress hh hx ha
  have hw : used none u = (univ.filter (fun b => z b ≠ 0)).image some := by
    ext b
    cases b <;> simp [used,u]
  rw [hw,card_image_of_injective _ (Option.some_injective B)] at hn
  exact ⟨y,fun b => by simpa [g,u] using hy (some b) (by simp),hv,hs,hn,hq⟩

end
end FracDenom.Blocks
