/-
With a distinguished position in the array, the common-row rule is the only possible loss rule.
-/
import FracDenom.ControllerParity

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


structure Changes (F : (X → I) → Finset Ω) (x : X) (M : Marks X I) : Prop where
  moves : ∃ f, Loss F x f
  rule : Merger.Group F x M

theorem Changes.profile (q : Changes F x M) : Profile F x M := .inr ⟨q.moves,.inl q.rule⟩

theorem Changes.size (q : Changes F x M) : 2 ≤ M.src.card :=
  q.profile.two q.moves.choose_spec

theorem Changes.inside (q : Changes F x M) (p : System U t F) :
    M.src ⊆ U.erase x := by
  intro y hy
  obtain ⟨a,b⟩ := q.profile.inside p hy
  exact mem_erase.mpr ⟨b,a⟩

theorem uniform (p : System U t F) (hx : x ∈ U) (h : ¬Fixed F x) :
    ∃ M : Marks X I, Changes F x M := by
  obtain ⟨M,q⟩ := p.profile x
  refine ⟨M,?_⟩
  rcases q.cases with a|⟨n,⟨f,hf⟩,r|r⟩
  · exact (h a.2).elim
  · exact ⟨⟨f,hf⟩,r⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < M.src.card by omega)
  refine ⟨⟨f,hf⟩,fun g => ⟨fun hg => ⟨place M g y,
    fun _ hz => no_spread p hx r hg hz hy⟩,?_⟩⟩
  rintro ⟨j,hj⟩
  apply q.relabel (Equiv.swap (place M f y) j) _ hf
  intro z hz
  rw [hj z hz,no_spread p hx r hf hz hy,Equiv.swap_apply_left]

end FracDenom.Controller
