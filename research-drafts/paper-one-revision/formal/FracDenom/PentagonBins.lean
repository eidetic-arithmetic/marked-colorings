/-
A transposition between consecutive bins leaves the choice
unchanged. Such transpositions generate all rearrangements.
-/
import FracDenom.PentagonSpread

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}
variable {U : Site → ListAt a → Prop} {f : Slot a ≃ Name a} {q : Color}

abbrev Back (a : ℕ) := Site × Fin a
def arrange (e : Slot a ≃ Name a) (σ : Equiv.Perm (Back a)) :=
  (Equiv.sumCongr (Equiv.refl Color) σ).trans e

theorem arrange_active (e : Slot a ≃ Name a) (σ : Equiv.Perm (Back a)) (c : Color) :
    arrange e σ (.inl c) = e (.inl c) := rfl

theorem arrange_bin (e : Slot a ≃ Name a) (σ : Equiv.Perm (Back a))
    (i : Site) (c : Color) (x : Back a) :
    e (.inr (σ x)) ∈ (patch (arrange e σ) i c).val ↔ sees (x.1,true) i :=
  bin (arrange e σ) i c x

theorem swap_bins (e : Slot a ≃ Name a) (σ : Equiv.Perm (Back a))
    (x y : Back a) (i : Site) (c : Color) (hi : sees (x.1,true) i ↔ sees (y.1,true) i) :
    patch (arrange e σ) i c = patch (arrange e (σ * Equiv.swap x y)) i c := by
  apply Subtype.ext
  ext v
  obtain ⟨u|w,rfl⟩ := (arrange e (σ * Equiv.swap x y)).surjective v
  · rw [active,arrange_active,← arrange_active e σ,active]
  rw [bin]
  change e (.inr (σ (Equiv.swap x y w))) ∈ _ ↔ _
  rw [arrange_bin,Equiv.swap_apply_def]
  split_ifs with h k
  · rw [h,hi]
  · rw [k,hi]
  rfl

theorem Forced.rearrange (hh : Forced V e q) (h : Test V) (σ : Equiv.Perm (Back a)) :
    Forced V (arrange e σ) q := by
  let P : Equiv.Perm (Back a) → Prop := fun τ => Forced V (arrange e τ) q
  have hs : ∀ (x y i : Site), y = x ∨ y = x+1 →
      ∃ j, (j = i ∨ j = i+2 ∨ i = j+2) ∧ (sees (x,true) j ↔ sees (y,true) j) :=
    by decide +kernel
  have swap (x y : Back a) (he : y.1 = x.1 ∨ y.1 = x.1+1) : exchange P x y := by
    intro τ
    apply propext
    have forward (τ : Equiv.Perm (Back a)) : P τ → P (τ * Equiv.swap x y) := by
      intro hk
      apply Forced.spread hk h
      intro i
      obtain ⟨j,hj,hv⟩ := hs _ _ i he
      exact ⟨j,hj,fun c => by rw [swap_bins _ _ _ _ _ _ hv]⟩
    refine ⟨forward _,fun hk => ?_⟩
    simpa [mul_assoc] using forward _ hk
  have all (x y : Back a) : exchange P x y := by
    have reach (n : ℕ) : exchange P x (x.1+n,x.2) := by
      induction n with
      | zero => simp [exchange.refl]
      | succ n ih =>
        exact ih.trans (swap _ _ (Or.inr (by simp [add_assoc])))
    exact (reach (y.1-x.1).val).trans (swap _ _ (Or.inl (by simp)))
  have ht : arrange e 1 = e := by ext (b|b) <;> rfl
  apply (exchange.all all 1 σ).mp
  unfold P
  rwa [ht]

end FracDenom.Pentagon
