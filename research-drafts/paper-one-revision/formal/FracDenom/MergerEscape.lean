/-
Moving any one of the marks at a loss restores the maximum.
-/
import FracDenom.MergerUnicity

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


theorem Profile.loss_at (p : Profile F x M) (hy : y ∈ M.src)
    {σ τ : Equiv.Perm I} (a : Loss F x (turn f {y} σ)) (b : Loss F x (turn f {y} τ)) :
    σ.symm (place M f y) = τ.symm (place M f y) := by
  have h := p.unique hy (fun z _ hz => by simp [place_turn,hz]) a b
  simpa [place_turn] using h

theorem Profile.escape (p : Profile F x M) (hy : y ∈ M.src) (a : Loss F x f)
    (e : σ.symm (place M f y) ≠ place M f y) : one F x (turn f {y} σ) = peak F x := by
  apply not_loss.mp
  intro b
  have h := p.unique hy (fun z _ hz => by simp [place_turn,hz]) b a
  exact e (by simpa [place_turn] using h)

theorem Profile.rise (p : Profile F x M) (hc : 3 ≤ Fintype.card I) (hy : y ∈ M.src)
    (a : Loss F x f) : ∃ σ, one F x f < one F x (turn f {y} σ) := by
  obtain ⟨r,hr,_⟩ := third hc (place M f y) (place M f y)
  refine ⟨Equiv.swap (place M f y) r,?_⟩
  rw [p.escape hy a (by simpa using hr)]
  exact a

theorem Profile.depends (p : Profile F x M) (hc : 3 ≤ Fintype.card I) (hy : y ∈ M.src) :
    ∃ f, Varies F x y f := by
  rcases p.cases with ⟨e,_⟩|⟨_,⟨f,a⟩,_⟩
  · simp [e] at hy
  obtain ⟨σ,hs⟩ := p.rise hc hy a
  exact ⟨f,σ,ne_of_gt hs⟩

theorem Profile.inside (p : Profile F x M) (q : System U t F) (hy : y ∈ M.src) :
    y ∈ U ∧ y ≠ x := by
  obtain ⟨f,σ,h⟩ := p.depends q.size hy
  by_contra hn
  apply h
  apply q.const
  intro z hz he
  have e : z ≠ y := by rintro rfl; exact hn ⟨hz,he⟩
  simp [turn,e]

end FracDenom.Merger
