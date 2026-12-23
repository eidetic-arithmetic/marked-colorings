/-
Two distinct labels force every unused row to be the third label.
-/
import FracDenom.WitnessJoin

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


variable {d : Option I}

theorem Triple.missing (p : Triple a b d) (h : a = some i) (g : b = some j)
    (hn : i ≠ j) (e : r ≠ i) (v : r ≠ j) : d = some r := by
  have h₁ := ((p.2 r j v).1 (by simp [Hit,h,e.symm,hn])).mp (.inr g)
  have h₂ := ((p.2 r i e).2.1 (by simp [Hit,g,v.symm,hn.symm])).mpr (.inr h)
  exact h₁.elim id fun dj => h₂.elim id fun di => (hn (Option.some.inj (di.symm.trans dj))).elim

theorem Triple.three (p : Triple a b d) (h : a = some i) (g : b = some j)
    (hn : i ≠ j) : Fintype.card I = 3 := by
  obtain ⟨r,hr,hs⟩ := third p.1 i j
  have sub : (univ : Finset I) ⊆ {i,j,r} := by
    intro u _
    by_cases hi : u=i
    · simp [hi]
    by_cases hj : u=j
    · simp [hj]
    have hu := Option.some.inj ((p.missing h g hn hi hj).symm.trans (p.missing h g hn hr hs))
    simp [hu]
  have he := (card_le_card sub).trans (card_insert_le i {j,r})
  have := card_insert_le j {r}
  rw [card_univ] at he
  rw [card_singleton] at this
  exact le_antisymm (by omega) p.1

theorem Triple.same (p : Triple a b d) (h : a = some i) (g : b = some i) :
    d = none ∨ d = some i := by
  cases e : d with
  | none => exact .inl rfl
  | some j =>
    by_cases hn : i=j
    · exact .inr (congrArg some hn.symm)
    obtain ⟨r,hr,hs⟩ := third p.1 i j
    exact (hr (Option.some.inj ((p.rotate.missing g e hn hr hs).symm.trans h))).elim

end FracDenom.Witness
