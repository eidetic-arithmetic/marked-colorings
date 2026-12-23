/-
A test against fixed frames in the other coordinates. Winding is invariant under all relabelings at positive background size.
-/
import FracDenom.OrbitSwaps

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}

noncomputable def track (F : Site p → Prop) : Finset (Site p) :=
  open Classical in univ.filter F

theorem mem_track {F : Site p → Prop} : i ∈ track F ↔ F i := by
  classical
  simp [track]

noncomputable def follow (V : Site p → ListAt p a → Prop) (B : Site p → ListAt p a) :=
  track fun i => V i (B i)

structure Test (V : Site p → ListAt p a → Prop) : Prop where
  wide : 2 ≤ p.h
  blocked : ∀ {i j X Y}, Neighbors i j → Disjoint X.val Y.val → V i X → ¬V j Y
  large : ∀ ⦃B⦄, Proper B → p.h ≤ (follow V B).card+1

theorem mem_follow : i ∈ follow V B ↔ V i (B i) := mem_track

theorem Test.rich (v : Test V) (hb : Proper B) : Rich (follow V B) := by
  refine ⟨?_,v.large hb⟩
  intro i j he hi hj
  exact v.blocked he (hb he) (mem_follow.mp hi) (mem_follow.mp hj)

noncomputable def long (V : Site p → ListAt p a → Prop) (σ : Equiv.Perm (Name p a))
    (r z : ℕ) := follow V (panel σ (r+z))

theorem Test.steps (v : Test V) (σ : Equiv.Perm (Name p a)) (r : ℕ) :
    Motion (long V σ r) := by
  refine ⟨fun j => v.rich (proper_panel v.wide _ _),?_⟩
  intro j
  refine ⟨point ((r+j:ℕ):Site p) 0-1,?_⟩
  intro i hi
  rw [long,long,mem_follow,mem_follow,← add_assoc,panel_step v.wide _ _ hi]

theorem long_closed (hp : 2 ≤ p.h) (V : Site p → ListAt p a → Prop)
    (σ : Equiv.Perm (Name p a)) (r z : ℕ) :
    long V σ r (z+p.q*size p a) = long V σ r z := by
  rw [long,long,← add_assoc,panel_full hp]

theorem Test.permute (v : Test V) (ha : 0 < a) (σ τ : Equiv.Perm (Name p a)) (r : ℕ) :
    wind (read ∘ long V σ r) (p.q*size p a) =
      wind (read ∘ long V τ r) (p.q*size p a) := by
  refine Pentagon.exchange.all (P := fun σ => wind (read ∘ long V σ r) (p.q*size p a))
    (generate (le_trans (by decide) v.wide) ?_) σ τ
  intro x ρ
  refine (v.steps ρ r).parallel (v.steps _ r) ?_ ?_ ?_
  · intro j
    obtain ⟨k,hv⟩ := tame v.wide ha x (r+j)
    refine ⟨k,?_⟩
    intro i hi hi'
    rw [long,long,mem_follow,mem_follow,swap_eq v.wide ρ _ _ _ (hv i hi hi')]
  · simpa only [zero_add] using long_closed v.wide V ρ r 0
  simpa only [zero_add] using long_closed v.wide V (ρ * Equiv.swap x (x+(p.q:Name p a))) r 0

end FracDenom.Orbit
