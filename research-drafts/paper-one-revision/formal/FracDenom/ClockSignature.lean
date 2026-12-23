/-
At fixed fractional price the positions of excess one form a decreasing family of subsets of the band.
-/
import FracDenom.ClockCeiling

open Finset SimpleGraph
namespace FracDenom.OddPal
open Swing Interpolation Rings

variable {h a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
variable {k : ℕ} {V J : Type} [Fintype V] {G : SimpleGraph V} {e : J → V × V}
    {U : Finset J → Set ℕ}
open Diagram

def Selected (h p k : ℕ) (U : Finset J → Set ℕ) :=
  Antitone U ∧ ∀ A, U A ⊆ ↑(band h p k)

variable [DecidableEq V]

def Displays (G : SimpleGraph V) (e : J → V × V) (h p k : ℕ) (U : Finset J → Set ℕ) :=
  ∀ A, fracChromaticNumber (Diagram.select G e A) = (p:ℝ)/k ∧
    ∀ s, h*foldPrice (Diagram.select G e A) s = period h*s+1 ↔ s ∈ U A

theorem exact_of_one (hp : 3 ≤ h) (d : Ratio p k) (hv : period h*k < h*p)
    (hg : fracChromaticNumber G = (p:ℝ)/k) (he : h*foldPrice G s = period h*s+1) :
    foldPrice G s = roundUp p k s ∧ s ∈ band h p k := by
  have hu := Pentagon.price_bound d hg s
  have hs : 0 < s := by obtain ⟨b,rfl,_⟩ := one hp he; exact fold_pos hp b
  have hl := above d hv hs
  have hh := Nat.mul_le_mul_left h hu
  have hw : foldPrice G s = roundUp p k s :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) (by omega)
  exact ⟨hw,(on_band hp d hv s).mp (by omega)⟩

theorem Displays.necessary (hp : 3 ≤ h) (d : Ratio p k) (hv : period h*k < h*p)
    (w : Displays G e h p k U) : Selected h p k U := by
  constructor
  · intro A B hab s hs
    have ht := (w B).2 s |>.mpr hs
    have hu := (exact_of_one hp d hv (w B).1 ht).1
    have he := Pentagon.monotone_price (select_mono G e hab) s
    have hl := Pentagon.price_bound d (w A).1 s
    have hh : foldPrice (Diagram.select G e A) s = foldPrice (Diagram.select G e B) s := by omega
    exact ((w A).2 s).mp (by rwa [hh])
  intro A s hs
  exact (exact_of_one hp d hv (w A).1 (((w A).2 s).mpr hs)).2

theorem display (hp : 3 ≤ h) (d : Ratio p k) (hv : period h*k < h*p)
    (hu : Selected h p k U) {a : Empty → V}
    (w : ∀ A, Report (Diagram.select G e A) a (roundUp p k) (band h p k)
      (accepts _ (fun s A => s ∉ U A) A)) : Displays G e h p k U := by
  classical
  intro A
  have hg := CeilingTests.fraction d (w A)
  refine ⟨hg,fun s => ?_⟩
  by_cases hs : s ∈ U A
  · have hb : s ∈ band h p k := hu.2 A hs
    rw [CeilingTests.price d (w A),bit_of]
    have hu : ¬(s ∈ band h p k ∧ ∀ X, ¬accepts (roundUp p k) (fun s A => s ∉ U A) A s X) :=
      fun ht => ht.2 Empty.elim (not_not.mpr hs)
    rw [ite_eq_right hu,add_zero]
    exact iff_of_true ((on_band hp d hv s).mpr hb) hs
  exact iff_of_false (fun he => by
    obtain ⟨he,hb⟩ := exact_of_one hp d hv hg he
    rw [CeilingTests.price d (w A),bit_of,ite_eq_left ⟨hb,fun _ hn => hn hs⟩] at he
    omega) hs

end FracDenom.OddPal
