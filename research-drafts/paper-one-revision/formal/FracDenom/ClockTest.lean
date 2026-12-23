/-
A test against fixed frames in the other coordinates. Winding is invariant under all relabelings at positive background size.
-/
import FracDenom.ClockSwaps

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}

noncomputable def track (F : Site h → Prop) : Finset (Site h) :=
  open Classical in univ.filter F

theorem mem_track {F : Site h → Prop} : i ∈ track F ↔ F i := by
  classical
  simp [track]

noncomputable def follow (V : Site h → ListAt h a → Prop) (B : Site h → ListAt h a) :=
  track fun i => V i (B i)

structure Test (V : Site h → ListAt h a → Prop) : Prop where
  wide : 3 ≤ h
  blocked : ∀ {i X Y}, Disjoint X.val Y.val → V i X → ¬V (i+h) Y
  large : ∀ ⦃B⦄, Proper B → h ≤ (follow V B).card+1

theorem mem_follow : i ∈ follow V B ↔ V i (B i) := mem_track

theorem Test.rich (v : Test V) (hb : Proper B) : Rich (follow V B) := by
  refine ⟨?_,v.large hb⟩
  intro i hi hj
  exact v.blocked (hb i) (mem_follow.mp hi) (mem_follow.mp hj)

noncomputable def long (V : Site h → ListAt h a → Prop) (σ : Equiv.Perm (Name h a))
    (r z : ℕ) := follow V (panel σ (r+z))

theorem Test.steps (v : Test V) (σ : Equiv.Perm (Name h a)) (r : ℕ) :
    Motion (long V σ r) := by
  refine ⟨v.wide,fun j => v.rich (proper_panel v.wide _ _),?_⟩
  intro j
  refine ⟨point ((r+j:ℕ):Site h) 0-1,?_⟩
  intro i hi
  rw [long,long,mem_follow,mem_follow,← add_assoc,panel_step v.wide _ _ hi]

theorem closed (hp : 3 ≤ h) (V : Site h → ListAt h a → Prop)
    (σ : Equiv.Perm (Name h a)) (r z : ℕ) :
    long V σ r (z+period h*size h a) = long V σ r z := by
  rw [long,long,← add_assoc,panel_full hp]

theorem Test.permute (v : Test V) (ha : 0 < a) (σ τ : Equiv.Perm (Name h a)) (r : ℕ) :
    wind (read ∘ long V σ r) (period h*size h a) =
      wind (read ∘ long V τ r) (period h*size h a) := by
  refine Pentagon.exchange.all (P := fun σ => wind (read ∘ long V σ r) (period h*size h a))
    (generate (le_trans (by decide) v.wide) ?_) σ τ
  intro x ρ
  refine (v.steps ρ r).parallel (v.steps _ r) ?_ ?_ ?_
  · intro j
    obtain ⟨S,hs,hv⟩ := (tame v.wide ha x (r+j)).close
    refine ⟨S,hs,?_⟩
    intro i hi
    rw [long,long,mem_follow,mem_follow,swap_eq v.wide ρ _ _ _ (hv i hi)]
  · simpa only [zero_add] using closed v.wide V ρ r 0
  simpa only [zero_add] using closed v.wide V (ρ * Equiv.swap x (x+(period h:Name h a))) r 0

end FracDenom.OddPal
