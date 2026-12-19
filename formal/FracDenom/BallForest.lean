/-
A parent for every positive level suffices. No disjointness
assumption on the routes back to their centers is needed.
-/
import FracDenom.BallLevels
import FracDenom.BallLinks

open SimpleGraph
namespace FracDenom.Balls

variable {V I : Type} {G : SimpleGraph V} {a : I → V} {d : V → ℕ}
    {x y : V} {t : ℕ} {S : Set (Sym2 V)}

def Forest (G : SimpleGraph V) (a : I → V) (d : V → ℕ) (t : ℕ) (S : Set (Sym2 V)) :=
  ∀ x, d x ≤ t → ∃ i, Route G S (d x) x (a i)

theorem Levels.parents (h : Levels G a d) : ∃ p : V → V,
    ∀ x, 0 < d x → G.Adj x (p x) ∧ d (p x) < d x := by
  have hh (x) : ∃ y, 0 < d x → G.Adj x y ∧ d y < d x := by
    by_cases hx : 0 < d x
    · obtain ⟨v,hv⟩ := h.down hx
      exact ⟨v,fun _ => hv⟩
    exact ⟨x,fun hz => (hx hz).elim⟩
  choose p hp using hh
  exact ⟨p,hp⟩

def interior (d : V → ℕ) (t : ℕ) := {x | 0 < d x ∧ d x ≤ t}

theorem Levels.forest [Fintype V] (h : Levels G a d) (t : ℕ) :
    ∃ S : Set (Sym2 V), S.ncard ≤ (interior d t).ncard ∧ Forest G a d t S := by
  obtain ⟨p,hp⟩ := h.parents
  let S := (fun x => s(x,p x)) '' interior d t
  refine ⟨S,Set.ncard_image_le (Set.toFinite _),?_⟩
  intro x hx
  suffices hh : ∀ n y, d y = n → n ≤ t → ∃ i, Route G S n y (a i) from hh _ _ rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hn
    by_cases hz : d y = 0
    · obtain ⟨i,rfl⟩ := h.root hz
      rw [← hy,hz]; exact ⟨i,.point ..⟩
    have hpos : 0 < d y := by omega
    obtain ⟨ha,hb⟩ := hp y hpos
    obtain ⟨i,hi⟩ := ih (d (p y)) (by omega) (p y) rfl (by omega)
    exact ⟨i,hi.step ha ⟨y,⟨hpos,by omega⟩,rfl⟩ (by omega)⟩

theorem Forest.link (f : Forest G a d t S) (h : Levels G a d) (e : G.Adj x y)
    (hx : d x < t) (hs : s(x,y) ∉ S) : s(x,y) ∈ links G S t a := by
  have h₁ := h.step e
  obtain ⟨i,hi⟩ := f x hx.le
  obtain ⟨j,hj⟩ := f y (by omega)
  exact ⟨i,j,hs,x,y,d x,d y,rfl,e,by omega,hi,hj⟩

def exterior (d : V → ℕ) (t : ℕ) := {x | t ≤ d x}

def bulk (G : SimpleGraph V) (U : Set V) :=
  (Sym2.map (Subtype.val : U → V)) '' (G.induce U).edgeSet

theorem Forest.cover (f : Forest G a d t S) (h : Levels G a d) :
    G.edgeSet ⊆ S ∪ links G S t a ∪ bulk G (exterior d t) := by
  rintro ⟨x,y⟩ e
  change s(x,y) ∈ S ∪ links G S t a ∪ bulk G (exterior d t)
  change G.Adj x y at e
  by_cases he : s(x,y) ∈ S
  · exact Or.inl (Or.inl he)
  by_cases hx : d x < t
  · exact Or.inl (Or.inr (f.link h e hx he))
  by_cases hy : d y < t
  · rw [Sym2.eq_swap] at he ⊢
    exact Or.inl (Or.inr (f.link h (Adj.symm e) hy he))
  exact Or.inr ⟨s(⟨x,le_of_not_gt hx⟩,⟨y,le_of_not_gt hy⟩),e,rfl⟩

end FracDenom.Balls
