/-
A fixed integer rate with all multiples of the prescribed first tight fold and no other tight folds.
-/
import FracDenom.IntegerLineMinimum

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}
open Swing Interpolation
variable {q h d L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ} {T : AddSubmonoid ℕ}

open Atoms

noncomputable def fixed (c d : ℕ) := base c (multiples d)

structure Window (c d L : ℕ) : Prop where
  high : 3 ≤ c
  later : L < d
  room : c = 3 → 1 < d → L+1 < d

theorem Window.independent (w : Window c d L) :
    Universal (fixed c d) (Icc 1 L) :=
  (periodic (Nat.zero_le L |>.trans_lt w.later) w.high w.later).mpr w.room

theorem Window.matching {I J : Type} [Fintype I] [Fintype J] (w : Window c d L)
    (R : Policy (fixed c d) I J) :
    Realizes (fixed c d) (Icc 1 L) R ↔ Coherent (Icc 1 L) R :=
  w.independent _ _ R

theorem Window.values {I : Type} [Fintype V] [DecidableEq V] {a : I → V}
    {R : Record (fixed c d) I} (w : Window c d L)
    (h : Report G a (fixed c d) (Icc 1 L) R) :
    fracChromaticNumber G = c ∧ (∀ s, TightFold G s ↔ d ∣ s) ∧
      ∀ s, c*s ≤ foldPrice G s ∧ foldPrice G s ≤ c*s+2 := by
  have hl := w.later
  obtain ⟨hu,hw,hb⟩ := Atoms.value (multiples_first (by omega : 0 < d)) w.high h
  refine ⟨hu,fun s => ?_,hb⟩
  rw [hw]
  refine ⟨fun hh => hh.1,fun hh => ⟨hh,?_⟩⟩
  obtain ⟨X⟩ := palette_nonempty (show s ≤ fixed c d s from
    (by have := Atoms.room w.high (multiples d) s; unfold fixed; omega))
  refine ⟨fun _ => X,fun e => ?_⟩
  obtain ⟨hx,he⟩ := mem_Icc.mp e
  have := Nat.le_of_dvd hx hh
  omega

theorem three (L : ℕ) : Window 3 (L+2) L :=
  ⟨by decide,by omega,fun _ _ => by omega⟩

theorem four (L : ℕ) : Window 4 (L+1) L :=
  ⟨by decide,by omega,fun he => by omega⟩

end FracDenom.IntegerLine
