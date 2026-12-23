/-
The rotating panels. Each pair of successive panels is obtained from a single short step by a single naming of the slots.
-/
import FracDenom.OrbitPatch

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}

noncomputable def panel (σ : Equiv.Perm (Name p a)) (z : ℕ) (i : Site p) : ListAt p a :=
  patch ((place p a z).trans σ) i (windowAt (pivot p z i))

theorem proper_panel (_hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) : Proper (panel σ z) :=
  fun _ _ h => patch_disjoint _ h (Rings.disjoint_of_adj (pivot_maps _ _ h))

theorem reads (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) (i : Site p) (x : Name p a) :
    σ x ∈ (panel σ z i).val ↔ i ∈ stage z x := by
  obtain ⟨v,rfl⟩ := (place p a z).surjective x
  rw [align]
  exact moving hp ((place p a z).trans σ) z i v

theorem couple (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) :
    panel σ (z+1) = fun i => patch ((place p a z).trans σ) i (windowAt (pivot p (z+1) i)) := by
  funext i
  apply Subtype.ext
  ext x
  obtain ⟨v,rfl⟩ := ((place p a z).trans σ).surjective x
  rw [moving hp,Equiv.trans_apply,reads hp,align_next hp]

theorem panel_eq (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) {r s : ℕ} {i j : Site p}
    (v : ∀ x : Name p a, i ∈ stage r x ↔ j ∈ stage s x) :
    panel σ r i = panel σ s j := by
  apply Subtype.ext
  ext x
  obtain ⟨u,rfl⟩ := σ.surjective x
  rw [reads hp,reads hp,v]

theorem panel_step (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) {i : Site p}
    (v : i ≠ point (z:Site p) 0-1) : panel σ z i = panel σ (z+1) i :=
  panel_eq hp σ (fun x => changes hp z x _ v)

theorem panel_shift (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) (i : Site p) :
    panel σ (z+size p a) i = panel σ z (i+1) :=
  panel_eq hp σ (fun x => stage_shift (by omega) _ x _)

theorem panel_full (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) :
    panel σ (z+p.q*size p a) = panel σ z :=
  funext fun _ => panel_eq hp σ (fun x => by rw [stage_full])

theorem swap_eq (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) (x y : Name p a)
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

end FracDenom.Orbit
