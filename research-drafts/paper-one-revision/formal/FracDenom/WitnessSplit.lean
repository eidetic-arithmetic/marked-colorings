/-
A cut splitting the marked letters in a single-row minimum must raise the weight.
-/
import FracDenom.WitnessTogether

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


theorem Low.split (p : Low L W m f)
    (n : ∀ g, Low L W m g → ¬Spread (marks W g) g)
    (c : support (marks W f) ⊆ pile (marks W f) f i) (h : i ≠ j)
    (hx : x ∈ S) (ax : x ∈ support (marks W f))
    (hy : y ∉ S) (ay : y ∈ support (marks W f)) :
    Hit (tag W f S) i j := by
  by_contra hn
  have q := p.fixed h hn
  apply n _ q
  refine ⟨j,i,h.symm,⟨x,?_⟩,⟨y,?_⟩⟩
  · rw [mem_pile,p.inside q (singleton_subset_iff.mpr hx),mem_pile.mp (c ax)]
    simp
  rw [mem_pile,p.away q (disjoint_singleton_right.mpr hy)]
  exact mem_pile.mp (c ay)

theorem Low.gather (p : Low L W m f)
    (n : ∀ g, Low L W m g → ¬Spread (marks W g) g)
    (c : support (marks W f) ⊆ pile (marks W f) f i) (h : i ≠ j) (v : X → I) :
    if (held (marks W f) v).Nonempty ∧ ¬support (marks W f) ⊆ held (marks W f) v
    then L v = m+1 else L v ≤ m := by
  let A := marks W f
  let S := held A v
  have sub : S ⊆ support A := held_sub _ _
  have e : ∀ x, x ∈ S ↔ if x ∈ S then tag W f {x} = some i else tag W f {x} = some j := by
    intro x
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      exact iff_of_true hx (mem_pile.mp (c (sub hx)))
    rw [ite_eq_right hx]
    refine iff_of_false hx (fun he => ?_)
    have hj := mem_pile.mpr he
    exact h (exclusive (c (held_sub _ _ hj)) hj)
  have he : Hit (tag W f S) i j ↔ S.Nonempty ∧ ¬support A ⊆ S := by
    constructor
    · intro a
      constructor
      · by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn,p.empty] at a
        simp [Hit] at a
      intro hs
      have hd : tag W f Sᶜ = none := p.dormant fun x h' hx => mem_compl.mp h' (hs hx)
      rw [p.compl] at hd
      simp [Hit,hd] at a
    rintro ⟨⟨x,hx⟩,hs⟩
    obtain ⟨y,hy,hny⟩ := not_subset.mp hs
    exact p.split n c h hx (sub hx) hny hy
  have := p.point h S e
  rw [he] at this
  convert this using 1

end FracDenom.Witness
