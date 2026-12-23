/-
Swaps between consecutive background bins preserve the choice and generate all rearrangements of the bins.
-/
import FracDenom.OrbitSpread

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

abbrev Back (p : Band) (a : ℕ) := Site p × Fin a

def arrange (e : Slot p a ≃ Name p a) (σ : Equiv.Perm (Back p a)) :=
  (Equiv.sumCongr (Equiv.refl _) σ).trans e

theorem arrange_active (e : Slot p a ≃ Name p a) (σ : Equiv.Perm (Back p a)) (y : Color p) :
    arrange e σ (.inl y) = e (.inl y) := rfl

theorem arrange_bin (e : Slot p a ≃ Name p a) (σ : Equiv.Perm (Back p a))
    (i : Site p) (X : Active p) (x : Back p a) :
    e (.inr (σ x)) ∈ (patch (arrange e σ) i X).val ↔ i ∈ arc p.h x.1 :=
  bin (arrange e σ) i X x

theorem swap_bins (e : Slot p a ≃ Name p a) (σ : Equiv.Perm (Back p a))
    (x y : Back p a) (i : Site p) (X : Active p) (hi : i ∈ arc p.h x.1 ↔ i ∈ arc p.h y.1) :
    patch (arrange e σ) i X = patch (arrange e (σ * Equiv.swap x y)) i X := by
  apply Subtype.ext
  ext v
  obtain ⟨u|w,rfl⟩ := (arrange e (σ * Equiv.swap x y)).surjective v
  · rw [active,arrange_active,← arrange_active e σ,active]
  rw [bin]
  change e (.inr (σ (Equiv.swap x y w))) ∈ _ ↔ _
  rw [arrange_bin,Equiv.swap_apply_def]
  split_ifs with b c
  · rw [b,hi]
  · rw [c,hi]
  rfl

theorem Chosen.rearrange (hc : Chosen V e q) (v : Test V) (σ : Equiv.Perm (Back p a)) :
    Chosen V (arrange e σ) q := by
  let P : Equiv.Perm (Back p a) → Prop := fun τ => Chosen V (arrange e τ) q
  have swap (x y : Back p a) (he : y.1 = x.1 ∨ y.1 = x.1+1) : exchange P x y := by
    have hs : Close (arc p.h x.1) (arc p.h y.1) := by
      rcases he with hh|hh
      · rw [hh]; exact ⟨0,fun _ _ _ => Iff.rfl⟩
      rw [hh]
      exact next_start (le_trans (by decide) v.wide) x.1 1
    obtain ⟨k,hk⟩ := hs
    apply OddPal.step_exchange
    intro τ ht
    apply Chosen.spread ht v
    intro i
    obtain ⟨j,hj,hl,hr⟩ := stay_near (le_trans (by decide) v.wide) k i
    exact ⟨j,hj,fun X => by rw [swap_bins _ _ _ _ _ _ (hk _ hl hr)]⟩
  have all (x y : Back p a) : exchange P x y := by
    have reach (n : ℕ) : exchange P x (x.1+n,x.2) := by
      induction n with
      | zero => simp [Pentagon.exchange.refl]
      | succ n ih =>
        exact ih.trans (swap _ _ (Or.inr (by simp [add_assoc])))
    exact (reach (y.1-x.1).val).trans (swap _ _ (Or.inl (by simp)))
  have ht : arrange e 1 = e := by ext (b|b) <;> rfl
  apply (Pentagon.exchange.all all 1 σ).mp
  unfold P
  rwa [ht]

end FracDenom.Orbit
