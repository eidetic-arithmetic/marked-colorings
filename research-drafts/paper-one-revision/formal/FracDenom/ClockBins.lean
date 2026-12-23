/-
Swaps between consecutive background bins preserve the choice and generate all rearrangements of the bins.
-/
import FracDenom.ClockSpread

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}

abbrev Back (h a : ℕ) := Site h × Fin a

def arrange (e : Slot h a ≃ Name h a) (σ : Equiv.Perm (Back h a)) :=
  (Equiv.sumCongr (Equiv.refl _) σ).trans e

theorem arrange_active (e : Slot h a ≃ Name h a) (σ : Equiv.Perm (Back h a)) (y : Color h) :
    arrange e σ (.inl y) = e (.inl y) := rfl

theorem arrange_bin (e : Slot h a ≃ Name h a) (σ : Equiv.Perm (Back h a))
    (i : Site h) (X : Active h) (x : Back h a) :
    e (.inr (σ x)) ∈ (patch (arrange e σ) i X).val ↔ i ∈ arc h x.1 :=
  bin (arrange e σ) i X x

theorem swap_bins (e : Slot h a ≃ Name h a) (σ : Equiv.Perm (Back h a))
    (x y : Back h a) (i : Site h) (X : Active h) (hi : i ∈ arc h x.1 ↔ i ∈ arc h y.1) :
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

theorem Chosen.rearrange (hc : Chosen V e q) (v : Test V) (σ : Equiv.Perm (Back h a)) :
    Chosen V (arrange e σ) q := by
  let P : Equiv.Perm (Back h a) → Prop := fun τ => Chosen V (arrange e τ) q
  have swap (x y : Back h a) (he : y.1 = x.1 ∨ y.1 = x.1+1) : exchange P x y := by
    have hs : Tame (arc h x.1) (arc h y.1) := by
      rcases he with hh|hh
      · rw [hh]; exact ⟨0,fun _ _ _ => Iff.rfl⟩
      rw [hh]
      exact next_start (le_trans (by decide) v.wide) x.1 1
    obtain ⟨k,hk⟩ := hs
    apply step_exchange
    intro τ ht
    apply Chosen.spread ht v
    intro i
    obtain ⟨j,hj,hl,hr⟩ := stay_near (le_trans (by decide) v.wide) k i
    exact ⟨j,hj,fun X => by rw [swap_bins _ _ _ _ _ _ (hk _ hl hr)]⟩
  have all (x y : Back h a) : exchange P x y := by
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

end FracDenom.OddPal
