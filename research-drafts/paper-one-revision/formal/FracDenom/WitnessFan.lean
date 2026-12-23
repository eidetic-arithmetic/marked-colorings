/-
A distinguished coordinate with any finite collection of remaining positions.
-/
import FracDenom.WitnessAxis
import FracDenom.WitnessOdd

open Finset SimpleGraph
namespace FracDenom.Witness


open Majority Median Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {G : I → I → Finset Ω}
variable {t b r : ℕ}
variable {X : Type} {F : I → (X → I) → Finset Ω}
variable {f : Frame X I} {S : Finset X} {m : ℕ}


structure Fan (t : ℕ) (F : I → (X → I) → Finset Ω) : Prop where
  size : 3 ≤ Fintype.card I
  names : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I
  lists : ∀ i v, (F i v).card = t
  apart : ∀ ⦃i j v w⦄, i ≠ j → (∀ x, v x ≠ w x) → Disjoint (F i v) (F j w)

noncomputable def amount (F : I → (X → I) → Finset Ω) (f : Frame X I) :=
  axis (fun i j => F i (row f j))

noncomputable def score (t : ℕ) (F : I → (X → I) → Finset Ω) (v : X → I) :=
  t - (echoes fun i => F i v).card

noncomputable def sectionCube (F : I → (X → I) → Finset Ω) (f : Frame X I) (S : Finset X) :=
  fun i j k => F i (mix f S k j)

theorem Fan.grid (p : Fan t F) (f : Frame X I) :
    Grid t (fun i j => F i (row f j)) :=
  ⟨fun _ _ => p.lists ..,fun h g => p.apart h (fun x => (f x).injective.ne g)⟩

theorem Fan.cube (p : Fan t F) (f : Frame X I) (S : Finset X) :
    Majority.Cube t (sectionCube F f S) := by
  refine ⟨p.size,p.names,fun _ _ _ => p.lists ..,?_⟩
  intro i j k i' j' k' h g a
  apply p.apart h
  intro x
  unfold mix
  split
  · exact (f x).injective.ne a
  exact (f x).injective.ne g

theorem Fan.section (p : Fan t F) (f : Frame X I) (S : Finset X) :
    Slice (fun σ => amount F (turn f S σ)) := by
  have he : (fun σ => amount F (turn f S σ)) = Majority.weight (sectionCube F f S) := by
    funext σ
    have e (j : I) : row (turn f S σ) j = mix f S (σ j) j := funext (turn_apply f S σ j)
    simp only [amount,axis,e,Majority.weight,sectionCube]
  rw [he]
  rcases (p.cube f S).weights with q|q|q|q
  · obtain ⟨a,_,_,_,h,_⟩ := q
    exact .inl ⟨a,h⟩
  · obtain ⟨a,_,_,i,j,_,h,_⟩ := q
    exact .inr ⟨a,i,j,h⟩
  · obtain ⟨_,_,a,_,_,_,_,_,h⟩ := q
    exact .inl ⟨a+1,h⟩
  obtain ⟨_,a,_,_,_,_,_,h,_⟩ := q
  exact .inl ⟨a+1,h⟩

end FracDenom.Witness
