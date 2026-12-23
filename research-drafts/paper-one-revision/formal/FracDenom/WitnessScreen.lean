/-
At three rows, avoiding one pile suffices to read a point.
-/
import FracDenom.WitnessLight

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


omit [Fintype X] in
theorem only_three (hc : Fintype.card I = 3) (h : i ≠ j) (a : k ≠ i) (b : k ≠ j)
    (r : I) : r=i ∨ r=j ∨ r=k := by
  by_contra! e
  have := card_le_univ ({r,k,i,j} : Finset I)
  simp [hc,h,a,b,e.1,e.2.1,e.2.2] at this

omit [Fintype I] in
theorem slots (a : x ∈ support A)
    (b : ∀ r : I, r=i ∨ r=j ∨ r=k) : x ∈ pile A f i ∨ x ∈ pile A f j ∨ x ∈ pile A f k := by
  obtain ⟨r,h⟩ := in_pile f a
  rcases b r with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr h)

def Score (m u n e : ℕ) := if n % 2 ≠ e then u=m+1 else u ≤ m

theorem Low.screen (p : Low L W m f) (a : Spread (marks W f) f)
    (h : i ≠ j) (b : k ≠ i) (c : k ≠ j)
    (d : Disjoint (pile (marks W f) f k) (held (marks W f) v)) :
    Score m (L v) (held (marks W f) v).card ((pile (marks W f) f j).card % 2) := by
  apply p.parity a h
  intro x hx
  have he := slots (f:=f) (held_sub _ _ hx) (only_three (p.three a) h b c)
  exact mem_union.mpr (he.imp_right fun u => u.resolve_right (Finset.disjoint_right.mp d hx))

theorem Light.read (p : Light L W m f i j k)
    (d : Disjoint (pile (marks W f) f k) (held (marks W f) v)) :
    Score m (L v) (held (marks W f) v).card ((pile (marks W f) f k).card % 2) := by
  rw [p.even p.spread k j]
  exact p.screen p.spread p.dif p.left p.right d

end FracDenom.Witness
