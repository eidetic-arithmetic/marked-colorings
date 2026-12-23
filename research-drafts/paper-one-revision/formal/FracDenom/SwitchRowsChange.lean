/-
Switching the two letters in a set of rows of a split.
-/
import FracDenom.TwoBlockExclusion

open Finset
namespace FracDenom.SwitchRows

open TwoBlock
open scoped Classical
variable {V I : Type} {A B C D : I → V} {S T : Finset I}
variable {i j k l r s u v o : I} {x y z a b d : V} {σ τ : Equiv.Perm I}

noncomputable def changeAt (A C : I → V) (S : Finset I) (i : I) :=
  if i ∈ S then C i else A i

@[simp] theorem change_yes (A C : I → V) (h : i ∈ S) : changeAt A C S i = C i := by
  simp [changeAt,h]

@[simp] theorem change_no (A C : I → V) (h : i ∉ S) : changeAt A C S i = A i := by
  simp [changeAt,h]

theorem changed (g : Split A C) (S : Finset I) : Split (changeAt A C S) (changeAt C A S) := by
  have p {A C : I → V} (g : Split A C) : Function.Injective (changeAt A C S) := by
    intro i j h
    by_cases u : i ∈ S <;> by_cases v : j ∈ S <;> simp only [changeAt,u,v,↓reduceIte] at h
    · exact g.right h
    · exact (g.symm.gap _ _ h).elim
    · exact (g.gap _ _ h).elim
    exact g.left h
  refine ⟨p g,p g.symm,?_,?_⟩
  · intro i j h
    by_cases u : i ∈ S <;> by_cases v : j ∈ S <;> simp only [changeAt,u,v,↓reduceIte] at h
    · exact g.symm.gap i j h
    · exact v (g.right h ▸ u)
    · exact u ((g.left h).symm ▸ v)
    exact g.gap i j h
  intro x
  rcases g.full x with ⟨j,rfl⟩|⟨j,rfl⟩
  · by_cases y : j ∈ S
    · exact .inr ⟨j,change_yes _ _ y⟩
    exact .inl ⟨j,change_no _ _ y⟩
  by_cases y : j ∈ S
  · exact .inl ⟨j,change_yes _ _ y⟩
  exact .inr ⟨j,change_no _ _ y⟩

theorem still (g : Split A C) (S : Finset I) (u : A i = x) :
    Has (changeAt A C S) x ↔ i ∉ S := by
  subst x
  constructor
  · rintro ⟨j,w⟩ v
    by_cases y : j ∈ S
    · rw [change_yes _ _ y] at w
      exact g.symm.gap _ _ w
    rw [change_no _ _ y] at w
    exact y ((g.left w).symm ▸ v)
  exact fun v => ⟨i,change_no _ _ v⟩

theorem gained (g : Split A C) (S : Finset I) (u : C i = x) :
    Has (changeAt A C S) x ↔ i ∈ S := by
  rw [(changed g.symm S).unique,still g.symm S u,not_not]

theorem single (g : Split A C) (y : Has A a) (i : I) :
    Has (changeAt A C {i}) a ↔ A i ≠ a := by
  obtain ⟨k,rfl⟩ := y
  rw [still g _ (show A k = A k from rfl),mem_singleton]
  exact not_congr (eq_comm.trans g.left.eq_iff.symm)

theorem at_fixed (g : Split A C) (t : A r = a) (S : Finset I) :
    changeAt C A S r = a ↔ r ∈ S := by
  subst a
  by_cases w : r ∈ S <;> simp [w,g.symm.gap]

theorem from_fixed (g : Split A C) (t : C r = a) (S : Finset I) :
    changeAt C A S r = a ↔ r ∉ S := by
  subst a
  by_cases w : r ∈ S <;> simp [w,g.gap]

end FracDenom.SwitchRows
