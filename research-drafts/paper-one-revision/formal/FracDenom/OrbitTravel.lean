/-
Moving the panels and swapping names at a suitable time prescribes an arbitrary list at zero.
-/
import FracDenom.OrbitSwapTime

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}
variable {U : Site p → ListAt p a → Prop} {f : Slot p a ≃ Name p a} {q : Color p}
open Pentagon (exchange)
variable {t w : Slot p a}

variable {P : (Site p → ListAt p a) → Prop}

structure Stable (P : (Site p → ListAt p a) → Prop) : Prop where
  wide : 2 ≤ p.h
  same : ∀ ⦃B C⦄, Proper B → Proper C →
    (∀ i, ∃ j, Local i j ∧ B j = C j) → (P B ↔ P C)

theorem Stable.time (v : Stable P) (σ : Equiv.Perm (Name p a)) (r : ℕ) :
    P (panel σ 0) = P (panel σ r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply ih.trans
    exact propext (v.same (proper_panel v.wide _ _) (proper_panel v.wide _ _)
      (fun i => by
        obtain ⟨j,hj,hl,_⟩ := stay_near p.left.den (point ((r:ℕ):Site p) 0-1) i
        exact ⟨j,hj,panel_step v.wide _ _ hl⟩))

theorem Stable.order (v : Stable P) (σ : Equiv.Perm (Name p a)) :
    P (panel 1 0) = P (panel σ 0) := by
  refine Pentagon.exchange.all (P := fun τ => P (panel τ 0))
    (generate (le_trans (by decide) v.wide) ?_) 1 σ
  intro x τ
  obtain ⟨z,hz⟩ := tame_time x
  dsimp only
  rw [v.time τ z,v.time (τ * Equiv.swap x (x+(p.q:Name p a))) z]
  exact propext (v.same (proper_panel v.wide _ _) (proper_panel v.wide _ _)
    (fun i => by
      obtain ⟨j,hj,he⟩ := hz i
      exact ⟨j,hj,swap_eq v.wide _ _ _ _ he⟩))

theorem panel_match (hp : 2 ≤ p.h) (σ : Equiv.Perm (Name p a)) (z : ℕ) (i : Site p)
    (L : ListAt p a) (he : ∀ x, σ x ∈ L.val ↔ x ∈ (panel (1 : Equiv.Perm (Name p a)) z i).val) :
    panel σ z i = L := by
  apply Subtype.ext
  ext v
  obtain ⟨u,rfl⟩ := σ.surjective v
  rw [he,reads hp]
  exact (reads hp 1 _ _ _).symm

theorem Stable.prescribe (v : Stable P) (hr : P (panel 1 r)) (L : ListAt p a) :
    ∃ B, Proper B ∧ B 0 = L ∧ P B := by
  have hp := (v.time 1 r).mpr hr
  obtain ⟨σ,hσ⟩ := Pentagon.relabel
    ((panel (1 : Equiv.Perm (Name p a)) 0 0).property.trans L.property.symm)
  exact ⟨_,proper_panel v.wide σ 0,panel_match v.wide _ _ _ L hσ,(v.order σ).mp hp⟩

end FracDenom.Orbit
