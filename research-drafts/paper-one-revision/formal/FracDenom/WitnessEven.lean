/-
The three piles of marked letters at a distributed minimum have the same parity.
-/
import FracDenom.WitnessBinary

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


omit [Fintype X] in
theorem Low.avoid (p : Low L W m f) (h : i ≠ j) (e : ∀ x ∈ S, ¬Hit (tag W f {x}) i j) :
    ¬Hit (tag W f S) i j := by
  induction S using Finset.induction_on with
  | empty => simp [Hit,p.empty]
  | @insert x T hx ih =>
    rw [← singleton_union,← p.link (disjoint_singleton_left.mpr hx) h (e x (mem_insert_self ..))]
    exact ih fun y hy => e y (mem_insert_of_mem hy)

omit [Fintype I] in
theorem piles_disjoint (A : X → Option I) (f : Frame X I) (h : i ≠ j) :
    Disjoint (pile A f i) (pile A f j) :=
  Finset.disjoint_left.mpr fun _ hx hy => h (exclusive hx hy)

theorem Low.even (p : Low L W m f) (a : Spread (marks W f) f) (i j : I) :
    (pile (marks W f) f i).card % 2 = (pile (marks W f) f j).card % 2 := by
  by_cases h : i=j
  · rw [h]
  let S := pile (marks W f) f i ∪ pile (marks W f) f j
  have he (x : X) : x ∈ S ↔ Hit (tag W f {x}) i j := by simp [S,Hit]
  have ha := p.avoid (S:=Sᶜ) h fun x hx ht => mem_compl.mp hx ((he x).mpr ht)
  rw [p.compl,p.count a h (fun x hx => (he x).mp hx)] at ha
  unfold S at ha
  rw [card_union_of_disjoint (piles_disjoint _ _ h)] at ha
  omega

theorem Low.pair (p : Low L W m f) (a : Spread (marks W f) f)
    (h : i ≠ j) (hn : x ≠ y) (hx : x ∈ pile (marks W f) f i)
    (hy : y ∈ pile (marks W f) f i ∨ y ∈ pile (marks W f) f j) :
    Low L W m (flip f {x,y} i j) := by
  apply p.fixed h
  have hh : ∀ z ∈ ({x,y} : Finset X), Hit (tag W f {z}) i j := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact .inl (mem_pile.mp hx)
    rw [mem_singleton.mp hz]
    simpa [Hit] using hy
  rw [p.count a h hh]
  simp [hn]

end FracDenom.Witness
