/-
One changing coordinate against arbitrary fixed frames. The
trace of a test reads its membership bits exactly.
-/
import FracDenom.PentagonTrace

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}

structure Test (V : Site → ListAt a → Prop) : Prop where
  blocked : ∀ {i X Y}, Disjoint X.val Y.val → V i X → ¬V (i+2) Y
  hits : ∀ ⦃B⦄, Proper B → ∃ i, V i (B i)

noncomputable def follow (V : Site → ListAt a → Prop) (B : Site → ListAt a) :=
  track (fun i => V i (B i))

theorem Test.valid (h : Test V) (hb : Proper B) : Good (fun i => V i (B i)) :=
  ⟨h.hits hb,fun i => h.blocked (hb i)⟩

theorem Test.read (h : Test V) (hb : Proper B) (i : Site) :
    sees (follow V B) i ↔ V i (B i) := (h.valid hb).read i

theorem Test.close (h : Test V) (hb : Proper B) (hc : Proper C)
    {S : Finset Site} (he : ∀ i, i ∉ S → B i = C i) :
    (diff (follow V B) (follow V C)).card ≤ S.card := by
  apply card_le_card
  intro i hi
  by_contra hn
  exact mem_diff.mp hi (by rw [h.read hb,h.read hc,he _ hn])

noncomputable def long (V : Site → ListAt a → Prop) (σ : Equiv.Perm (Name a)) (r : ℕ) :=
  fun z => follow V (panel σ (r+z))

theorem Test.steps (h : Test V) (σ : Equiv.Perm (Name a)) (r : ℕ) :
    Steps (long V σ r) := by
  intro j
  rw [long,long,← add_assoc]
  unfold next
  refine (h.close (proper_panel _ _) (proper_panel _ _) (S := {-(2*((r+j:ℕ):Site))-1})
    (fun i hi => panel_step _ _ (by simpa using hi))).trans ?_
  rw [card_singleton]

theorem closed (V : Site → ListAt a → Prop) (σ : Equiv.Perm (Name a)) (r z : ℕ) :
    long V σ r (z+5*size a) = long V σ r z := by
  rw [long,long,← add_assoc,panel_full]

theorem Test.permute (h : Test V) (ha : 0 < a) (σ τ : Equiv.Perm (Name a)) (r : ℕ) :
    winding (long V σ r) (5*size a) = winding (long V τ r) (5*size a) := by
  refine exchange.all (P := fun σ => winding (long V σ r) (5*size a))
    (exchange.five ?_) σ τ
  intro x ρ
  refine parallel (h.steps ρ r) (h.steps _ r) ?_ ?_ ?_
  · intro j
    exact (h.close (proper_panel _ _) (proper_panel _ _) (fun _ => swap_eq ρ (r+j) x (x+5))).trans
      (close_swap ha x _)
  · simpa only [zero_add] using closed V ρ r 0
  simpa only [zero_add] using closed V (ρ * Equiv.swap x (x+5)) r 0

end FracDenom.Pentagon
