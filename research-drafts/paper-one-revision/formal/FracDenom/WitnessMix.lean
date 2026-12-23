/-
A transposition changes two rows. If the weight rises, both reach the new maximum.
-/
import FracDenom.WitnessLabels

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


theorem Low.flipped (p : Low L W m f) (S : Finset X) (h : i ≠ j) :
    W (flip f S i j) = m + if Hit (tag W f S) i j then 1 else 0 :=
  (p.shows S i j h).trans (by rw [p.eq])

theorem Low.fixed (p : Low L W m f) (h : i ≠ j) (e : ¬ Hit (tag W f S) i j) :
    Low L W m (flip f S i j) :=
  ⟨p.toRule,by rw [p.flipped S h,ite_eq_right e,add_zero]⟩

theorem Low.cross (p : Low L W m f) (S : Finset X) (h : i ≠ j) :
    if Hit (tag W f S) i j then L (mix f S i j) = m+1 else L (mix f S i j) ≤ m := by
  rw [← flip_row]
  have hw := p.flipped S h
  split at hw
  next e =>
    rw [ite_eq_left e]
    obtain ⟨r,hr,he⟩ := p.twice (flip f S i j) i
    by_cases hj : r=j
    · subst r
      exact he.trans hw
    rw [flip_fix f S (Ne.symm hr) hj,hw] at he
    have := p.bounded f r
    rw [p.eq] at this
    omega
  next e =>
    rw [ite_eq_right e]
    exact (p.bounded _ _).trans_eq hw

theorem Low.hit (p : Low L W m f) (S : Finset X) (h : i ≠ j) :
    Hit (tag W f S) i j ↔ m < L (mix f S i j) := by
  have := p.cross S h
  split at this
  next e => exact ⟨fun _ => by omega,fun _ => e⟩
  next e => exact ⟨fun h => (e h).elim,fun h => by omega⟩

end FracDenom.Witness
