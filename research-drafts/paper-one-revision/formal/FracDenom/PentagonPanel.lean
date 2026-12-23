/-
The rotating lists. Their successive pairs are conjugate to
successive pairs of lists with only three active names.
-/
import FracDenom.PentagonColors

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}

noncomputable def panel (σ : Equiv.Perm (Name a)) (z : ℕ) (i : Site) : ListAt a :=
  patch ((place a z).trans σ) i (pick z i)

theorem proper_panel (σ : Equiv.Perm (Name a)) (z : ℕ) : Proper (panel σ z) :=
  fun i => patch_disjoint _ _ (proper_pick z i)

theorem reads (σ : Equiv.Perm (Name a)) (z : ℕ) (i : Site) (x : Name a) :
    σ x ∈ (panel σ z i).val ↔ sees (stage a z x) i := by
  obtain ⟨u,rfl⟩ := (place a z).surjective x
  rw [align]
  exact moving ((place a z).trans σ) z i u

theorem couple (σ : Equiv.Perm (Name a)) (z : ℕ) :
    panel σ (z+1) = fun i => patch ((place a z).trans σ) i (pick (z+1) i) := by
  funext i
  apply Subtype.ext
  ext x
  obtain ⟨u,rfl⟩ := ((place a z).trans σ).surjective x
  rw [moving,Equiv.trans_apply,reads,align_next]

theorem panel_eq (σ : Equiv.Perm (Name a)) {r s : ℕ} {i j : Site}
    (h : ∀ x : Name a, sees (stage a r x) i ↔ sees (stage a s x) j) :
    panel σ r i = panel σ s j := by
  apply Subtype.ext
  ext x
  obtain ⟨u,rfl⟩ := σ.surjective x
  rw [reads,reads,h]

theorem panel_step (σ : Equiv.Perm (Name a)) (z : ℕ) {i : Site}
    (h : i ≠ -(2*(z:Site))-1) : panel σ z i = panel σ (z+1) i :=
  panel_eq σ (fun x => changes a z x h)

theorem panel_shift (σ : Equiv.Perm (Name a)) (z : ℕ) (i : Site) :
    panel σ (z+size a) i = panel σ z (i+1) :=
  panel_eq σ (fun x => by rw [stage_shift,turn_sees])

theorem panel_full (σ : Equiv.Perm (Name a)) (z : ℕ) :
    panel σ (z+5*size a) = panel σ z :=
  funext fun _ => panel_eq σ (fun x => by rw [stage_full])

end FracDenom.Pentagon
