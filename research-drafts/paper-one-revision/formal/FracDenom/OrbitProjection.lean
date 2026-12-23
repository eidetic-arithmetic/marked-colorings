/-
Every map into a palette of the same family is a projection followed by a bijection of alphabets.
-/
import FracDenom.OrbitOne

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {b : ℕ}
variable {F : Fold (graph p D) Ω (fold p b)}


open Rings (arc)
variable [Fintype I]

theorem coordinate (F : Fold (graph p D) Ω (fold p b)) (hn : Fintype.card Ω = size p b) :
    ∃ k, ∃ e : Ω ≃ Letter p D k, ∀ o y X, o ∈ F.colors (y,X) ↔ marked y X k (e o) := by
  classical
  choose c f hf using fun o => reading (F := F) hn o
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card Ω by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne _))
  have he (o) : ∃ w : Letter p D (c v), ∀ y X, o ∈ F.colors (y,X) ↔ marked y X (c v) w := by
    rw [one_factor hn c f hf v o]
    exact ⟨_,hf o⟩
  choose g hg using he
  exact ⟨c v,Equiv.ofBijective g (rename hn _ g hg),hg⟩

theorem projection (F : Fold (graph p D) Ω (fold p b)) (hn : Fintype.card Ω = size p b) :
    (b = 0 ∧ ∃ e : Ω ≃ Color p, ∀ o y X, o ∈ F.colors (y,X) ↔ e o ∈ arc p.m y) ∨
    ∃ k, D k = b ∧ ∃ e : Ω ≃ Name p (D k), ∀ o y X, o ∈ F.colors (y,X) ↔ e o ∈ (X k).val := by
  obtain ⟨_|k,e,he⟩ := coordinate F hn
  · let g : Ω ≃ Color p := e
    have hc := Fintype.card_congr g
    rw [hn,ZMod.card] at hc
    exact Or.inl ⟨size_inj p (by simpa [size] using hc),g,he⟩
  let g : Ω ≃ Name p (D k) := e
  have hc := Fintype.card_congr g
  rw [hn,ZMod.card] at hc
  exact Or.inr ⟨k,size_inj p hc.symm,g,he⟩

theorem identifies (F : Fold (graph p D) Ω (fold p b)) (hn : Fintype.card Ω = size p b)
    (h : ∀ X, F.colors (-1,X) = F.colors (0,X)) :
    ∃ k, D k = b ∧ ∃ e : Ω ≃ Name p (D k), ∀ o y X, o ∈ F.colors (y,X) ↔ e o ∈ (X k).val := by
  rcases projection F hn with ⟨_,e,he⟩|hv
  · obtain ⟨o,ho⟩ := e.surjective (-1)
    let X := row (initial p D 0) 0
    have hv := (he o (-1) X).mpr (by rw [ho]; exact Rings.self_mem p.right.den _)
    rw [h,he,ho] at hv
    exact (front_full (0:Color p) (by simpa using hv)).elim
  exact hv

end FracDenom.Orbit
