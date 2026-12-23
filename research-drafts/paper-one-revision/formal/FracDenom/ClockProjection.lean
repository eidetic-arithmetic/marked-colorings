/-
All output letters use the same coordinate and read its alphabet bijectively.
-/
import FracDenom.ClockAligned

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}
variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}
variable {x : Option I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

variable {F : Fold (graph h D) Ω (fold h b)}

theorem single_reading (hp : 3 ≤ h) (hn : Fintype.card Ω = size h b) (c : Ω → I)
    (f : ∀ o, Name h (D (c o))) (v : ∀ o y X, o ∈ F.colors (y,X) ↔ f o ∈ (X (c o)).val)
    (t : ∀ k, Name h (D k)) :
    ∃ u, ∀ o, f o = t (c o) ↔ o = u := by
  let R : Series h D := fun k => panel (Equiv.swap 0 (t k)) 0
  obtain ⟨u,hu⟩ := count hp F hn (smaller_maps hp 0) (R := R) (fun _ => proper_panel hp _ _)
  refine ⟨u,fun o => ?_⟩
  rw [← rare_rule hp hu,← aligned hp]
  unfold uses
  simp_rw [v]
  rfl

theorem one_factor (hp : 3 ≤ h) (hn : Fintype.card Ω = size h b) (c : Ω → I)
    (f : ∀ o, Name h (D (c o))) (v : ∀ o y X, o ∈ F.colors (y,X) ↔ f o ∈ (X (c o)).val)
    (z w : Ω) : c z = c w := by
  classical
  by_contra hv
  let t : ∀ k, Name h (D k) :=
    Function.update (Function.update (fun _ => 0) (c w) (f w)) (c z) (f z)
  obtain ⟨u,hu⟩ := single_reading hp hn c f v t
  have ev : z = u := (hu z).mp (by simp [t])
  have ew : w = u := (hu w).mp (by simp [t,Ne.symm hv])
  exact hv (congrArg c (ev.trans ew.symm))

theorem rename (hp : 3 ≤ h) (hn : Fintype.card Ω = size h b) (g : Ω → Name h (D k))
    (v : ∀ o y X, o ∈ F.colors (y,X) ↔ g o ∈ (X k).val) : Function.Bijective g := by
  classical
  have key (x : Name h (D k)) : ∃ u, ∀ o, g o = x ↔ o = u := by
    simpa using single_reading hp hn (fun _ => k) g v (Function.update (fun _ => 0) k x)
  constructor
  · intro z w e
    obtain ⟨u,hu⟩ := key (g w)
    exact ((hu _).mp e).trans ((hu _).mp rfl).symm
  intro y
  obtain ⟨u,hu⟩ := key y
  exact ⟨u,(hu _).mpr rfl⟩

theorem projection [Fintype I] (hp : 3 ≤ h) (F : Fold (graph h D) Ω (fold h b))
    (hn : Fintype.card Ω = size h b) :
    ∃ k, D k = b ∧ ∃ e : Ω ≃ Name h (D k), ∀ o y X, o ∈ F.colors (y,X) ↔ e o ∈ (X k).val := by
  classical
  choose c f hf using fun o => (meeting hp F hn o).star
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card Ω by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne _))
  have he (o) : ∃ x : Name h (D (c v)), ∀ y X, o ∈ F.colors (y,X) ↔ x ∈ (X (c v)).val := by
    rw [one_factor hp hn c f hf v o]
    exact ⟨_,hf o⟩
  choose g hg using he
  let e := Equiv.ofBijective g (rename hp hn g hg)
  have hcard := Fintype.card_congr e
  rw [hn,ZMod.card] at hcard
  exact ⟨c v,size_inj _ hcard.symm,e,hg⟩

end FracDenom.OddPal
