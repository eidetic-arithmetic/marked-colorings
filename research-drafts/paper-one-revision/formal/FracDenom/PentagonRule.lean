/-
At a prescribed site, a chosen list can have any one of
its letters as the singleton of the entire frame.
-/
import FracDenom.PentagonExclude

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}
variable {U : Site → ListAt a → Prop} {f : Slot a ≃ Name a} {q : Color}

theorem panel_match (σ : Equiv.Perm (Name a)) (z : ℕ) (i : Site) (X : ListAt a)
    (he : ∀ x, σ x ∈ X.val ↔ x ∈ (panel (1 : Equiv.Perm (Name a)) z i).val) :
    panel σ z i = X := by
  apply Subtype.ext
  ext v
  obtain ⟨u,rfl⟩ := σ.surjective v
  rw [he,reads]
  exact (reads 1 _ _ _).symm

theorem singleton_at (a : ℕ) (i : Site) :
    (0 : Name a) ∈ (panel (1 : Equiv.Perm (Name a)) 0 i).val ↔ i = 0 := by
  have hv := reads (a := a) 1 0 i 0
  simpa [stage,tile,sees] using hv

theorem isolate (i : Site) (X : ListAt a) (hx : x ∈ X.val) :
    ∃ B, Proper B ∧ B i = X ∧ ∀ j, x ∈ (B j).val ↔ j = i := by
  obtain ⟨σ,hσ,he⟩ := marked_relabel
    ((panel (1 : Equiv.Perm (Name a)) 0 0).property.trans X.property.symm)
    ((singleton_at _ _).mpr rfl) hx
  refine ⟨fun j => panel σ 0 (j-i),?_,?_,?_⟩
  · intro j
    dsimp only
    rw [add_sub_right_comm]; exact proper_panel _ _ _
  · dsimp only
    rw [sub_self]
    exact panel_match _ _ _ _ he
  intro j
  rw [← hσ,reads,← sub_eq_zero (a := j) (b := i),← singleton_at a (j-i)]
  exact (reads 1 _ _ _).symm

theorem Forced.rule (hh : Forced V e q) (h : Test V) (i : Site) (X : ListAt a) :
    V i X ↔ e (.inl q) ∈ X.val := by
  refine ⟨hh.excludes h i X,fun hx => ?_⟩
  obtain ⟨B,hb,hx,he⟩ := isolate i X hx
  obtain ⟨j,hj⟩ := h.hits hb
  have hi := (he j).mp (hh.excludes h j _ hj)
  rwa [hi,hx] at hj

theorem Test.star (h : Test V) (hw : winding (long V 1 r) (5*size a) ≠ 0) :
    ∃ x, ∀ i X, V i X ↔ x ∈ X.val := by
  obtain ⟨e,q,hh⟩ := h.choose hw
  exact ⟨e (.inl q),hh.rule h⟩

end FracDenom.Pentagon
