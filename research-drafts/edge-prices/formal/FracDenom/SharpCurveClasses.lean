/-
The ordinary rows and the product entries used by one color.
-/
import FracDenom.SharpCurveGraph

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}

variable {P : Point V W → Prop}


def X (P : Point V W → Prop) (i : V) := P (.left i)
def Y (P : Point V W → Prop) (i : V) := P (.right i)
def Z (P : Point V W → Prop) (v : V × W) := P (.key v)
def either (P : Point V W → Prop) (i : V) := X P i ∨ Y P i

lemma both_free (h : Free (graph G H) P) : Free G (either P) := by
  intro i j u v e
  rcases u with u|u <;> rcases v with v|v <;> exact h u v e

lemma both_fit (h : Free (graph G H) P) : Compatible G (either P) (Z P) := by
  intro i j u v e
  rcases u with u|u <;> exact h u v e

lemma product_free (h : Free (graph G H) P) : Free (product G H) (Z P) :=
  fun _ _ u v e => h u v e

lemma exclude_left (h : Free (graph G H) P) (t : P a ∨ P c) (i : V) : ¬ X P i := by
  intro e
  rcases t with t|t <;> exact h t e trivial

lemma exclude_right (h : Free (graph G H) P) (t : P b ∨ P c) (i : V) : ¬ Y P i := by
  intro e
  rcases t with t|t <;> exact h t e trivial

lemma exclude_keys (h : Free (graph G H) P) (t : P a ∨ P b ∨ P c) (v : V × W) : ¬ Z P v := by
  intro e
  rcases t with t|t|t <;> exact h t e trivial

lemma empty_mass {Q : V → Prop} [Fintype V] (w : V → ℝ) (p : ∀ i, ¬ Q i) :
    mass w Q = 0 := by simp [mass,p]

noncomputable def bit (p : Prop) : ℝ := if p then 1 else 0

theorem marked_side [Fintype V] (h : Free (graph G H) P) (p : Weight G w)
    (t : P a ∨ P b ∨ P c) :
    mass w (X P) + mass w (Y P) + bit (P c) ≤ 1 := by
  have i := both_free h
  by_cases g : P c
  · rw [empty_mass w (exclude_left h (.inr g)),empty_mass w (exclude_right h (.inr g))]
    simp [bit,g]
  simp only [bit,g,↓reduceIte,add_zero]
  rcases t with l|l|l
  · rw [empty_mass w (exclude_left h (.inl l)),zero_add]
    exact bound p fun _ _ u v => i (.inr u) (.inr v)
  · rw [empty_mass w (exclude_right h (.inl l)),add_zero]
    exact bound p fun _ _ u v => i (.inl u) (.inl v)
  exact (g l).elim

end FracDenom.SharpCurve
