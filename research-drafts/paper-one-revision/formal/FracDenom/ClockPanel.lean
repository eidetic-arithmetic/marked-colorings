/-
The rotating panels. Each pair of successive panels is obtained from a single short step by a single naming of the slots.
-/
import FracDenom.ClockPatch

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}

noncomputable def panel (σ : Equiv.Perm (Name h a)) (z : ℕ) (i : Site h) : ListAt h a :=
  patch ((place h a z).trans σ) i (windowAt (pivot h z i))

theorem proper_panel (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) : Proper (panel σ z) :=
  fun i => patch_disjoint (by omega) _ _ ((adjacent (by omega : 0 < h-1)).mpr (pivot_maps hp z i))

theorem reads (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) (i : Site h) (x : Name h a) :
    σ x ∈ (panel σ z i).val ↔ i ∈ stage z x := by
  obtain ⟨v,rfl⟩ := (place h a z).surjective x
  rw [align]
  exact moving hp ((place h a z).trans σ) z i v

theorem couple (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) :
    panel σ (z+1) = fun i => patch ((place h a z).trans σ) i (windowAt (pivot h (z+1) i)) := by
  funext i
  apply Subtype.ext
  ext x
  obtain ⟨v,rfl⟩ := ((place h a z).trans σ).surjective x
  rw [moving hp,Equiv.trans_apply,reads hp,align_next hp]

theorem panel_eq (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) {r s : ℕ} {i j : Site h}
    (v : ∀ x : Name h a, i ∈ stage r x ↔ j ∈ stage s x) :
    panel σ r i = panel σ s j := by
  apply Subtype.ext
  ext x
  obtain ⟨u,rfl⟩ := σ.surjective x
  rw [reads hp,reads hp,v]

theorem panel_step (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) {i : Site h}
    (v : i ≠ point (z:Site h) 0-1) : panel σ z i = panel σ (z+1) i :=
  panel_eq hp σ (fun x => changes hp z x _ v)

theorem panel_shift (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) (i : Site h) :
    panel σ (z+size h a) i = panel σ z (i+1) :=
  panel_eq hp σ (fun x => stage_shift (by omega) _ x _)

theorem panel_full (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) :
    panel σ (z+period h*size h a) = panel σ z :=
  funext fun _ => panel_eq hp σ (fun x => by rw [stage_full])

theorem swap_eq (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) (x y : Name h a)
    (hv : i ∈ stage z x ↔ i ∈ stage z y) :
    panel σ z i = panel (σ * Equiv.swap x y) z i := by
  apply Subtype.ext
  ext v
  obtain ⟨u,rfl⟩ := (σ * Equiv.swap x y).surjective v
  rw [reads hp (σ * Equiv.swap x y),Equiv.Perm.mul_apply,reads hp,Equiv.swap_apply_def]
  split_ifs with e f
  · rw [e,hv]
  · rw [f,hv]
  rfl

end FracDenom.OddPal
