/-
Any homomorphism to a one-incidence palette selects one
factor and relabels it bijectively.
-/
import FracDenom.PentagonAligned

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} {D : I → ℕ} {k l : I} {i j : Site}
variable {R S : Series D} {A : Tuples D → Prop} {x : I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]
variable [Nonempty I] {F : Fold (graph D) Ω (fold b)}

theorem single_reading (hn : Fintype.card Ω = size b) (c : Ω → I)
    (f : ∀ o, Name (D (c o))) (h : ∀ o X, o ∈ F.colors X ↔ f o ∈ (X (c o)).val)
    (t : ∀ k, Name (D k)) :
    ∃ u, ∀ o, f o = t (c o) ↔ o = u := by
  let R : Series D := fun k => panel (Equiv.swap 0 (t k)) 0
  obtain ⟨u,hu⟩ := count F hn (R := R) (fun _ => proper_panel _ _)
  refine ⟨u,fun o => ?_⟩
  rw [← singleton_rule hu,← aligned]
  unfold uses
  simp_rw [h]
  rfl

theorem one_factor (hn : Fintype.card Ω = size b) (c : Ω → I)
    (f : ∀ o, Name (D (c o))) (h : ∀ o X, o ∈ F.colors X ↔ f o ∈ (X (c o)).val)
    (v w : Ω) : c v = c w := by
  classical
  by_contra hv
  let t : ∀ k, Name (D k) :=
    Function.update (Function.update (fun _ => 0) (c w) (f w)) (c v) (f v)
  obtain ⟨u,hu⟩ := single_reading hn c f h t
  have ev : v = u := (hu v).mp (by simp [t])
  have ew : w = u := (hu w).mp (by simp [t,Ne.symm hv])
  exact hv (congrArg c (ev.trans ew.symm))

theorem rename (hn : Fintype.card Ω = size b) (g : Ω → Name (D k))
    (h : ∀ o X, o ∈ F.colors X ↔ g o ∈ (X k).val) : Function.Bijective g := by
  classical
  have key (y : Name (D k)) : ∃ u, ∀ o, g o = y ↔ o = u := by
    simpa using single_reading hn (fun _ => k) g h (Function.update (fun _ => 0) k y)
  constructor
  · intro v w e
    obtain ⟨u,hu⟩ := key (g w)
    exact ((hu _).mp e).trans ((hu _).mp rfl).symm
  intro y
  obtain ⟨u,hu⟩ := key y
  exact ⟨u,(hu _).mpr rfl⟩

theorem projection [Fintype I] (F : Fold (graph D) Ω (fold b)) (hn : Fintype.card Ω = size b) :
    ∃ k, D k = b ∧ ∃ e : Ω ≃ Name (D k), ∀ o X, o ∈ F.colors X ↔ e o ∈ (X k).val := by
  classical
  choose c f hf using fun o => (meeting F hn o).star
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card Ω by rw [hn,size]; omega)
  have he (o) : ∃ x : Name (D (c v)), ∀ X, o ∈ F.colors X ↔ x ∈ (X (c v)).val := by
    rw [one_factor hn c f hf v o]
    exact ⟨_,hf o⟩
  choose g hg using he
  let e := Equiv.ofBijective g (rename hn g hg)
  have hcard := Fintype.card_congr e
  rw [hn,ZMod.card] at hcard
  unfold size at hcard
  exact ⟨c v,by omega,e,hg⟩

end FracDenom.Pentagon
