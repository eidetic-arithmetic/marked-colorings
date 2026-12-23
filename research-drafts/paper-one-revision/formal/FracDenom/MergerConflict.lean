/-
Two simultaneous common-row obstructions, or two four-mark parity rules, force incompatible sections.
-/
import FracDenom.MergerAlign

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}
variable {D : X → Marks X I} {w a b : X}


def Tied (F : (X → I) → Finset Ω) (x : X) (M : Marks X I) (u v : X) :=
  Fixed F x ∨ (u ∈ M.src ∧ v ∈ M.src ∧ Group F x M)

theorem Tied.high (p : Tied F x M u v) (a : u ≠ y) (b : v ≠ y)
    (h : place M f u ≠ place M f v) : High F x y f := by
  intro σ
  rcases p with p|⟨hu,hv,g⟩
  · exact p _
  apply not_loss.mp
  intro h'
  obtain ⟨i,hi⟩ := (g _).mp h'
  have he := (hi _ hu).trans (hi _ hv).symm
  exact h (by simpa [place_turn,a,b] using he)

theorem Trial.conflict (p : Trial U t F) (hx : x ∈ U) (hy : y ∈ U) (d : x ≠ y)
    (h : Available F U x y) (r : Tied F x M u v) (s : Tied F y N u v)
    (a : u ≠ y) (b : v ≠ y) (c : u ≠ x) (e : v ≠ x) (g : u ≠ v) : False := by
  obtain ⟨f,h₁,h₂⟩ := separate_marks p.size M N g
  exact p.needed hx hy d h (r.high a b h₁) (s.high c e h₂)

theorem ModTwo.four (p : ModTwo F x M) (q : Profile F x M)
    (e : M.src = {u,v,w,y}) (a : u ≠ v) (b : u ≠ w)
    (c : u ≠ y) (d : v ≠ w) (g : v ≠ y) (h : w ≠ y)
    (r : place M f u = place M f v) : Varies F x y f := by
  let σ := Equiv.swap (place M f y) (place M f w)
  apply q.reacts p.1.ge (show y ∈ M.src by simp [e]) (σ:=σ)
  apply (p.2 _).mpr
  apply four_even e a b c d g h
  · simpa [place_turn,c,g] using r
  simp [place_turn,h,σ]

end FracDenom.Merger
