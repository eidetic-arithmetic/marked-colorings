/-
At a common fractional price the folds of excess one select
an antitone family of subsets of an explicit finite set.
-/
import FracDenom.PentagonBand

open Finset SimpleGraph
namespace FracDenom.Pentagon
open Swing Interpolation Rings

variable {a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
variable {k : ℕ} {V J : Type} [Fintype V] {G : SimpleGraph V} {e : J → V × V}
    {U : Finset J → Set ℕ}
open Diagram

def Selected (p k : ℕ) (U : Finset J → Set ℕ) :=
  Antitone U ∧ ∀ A, U A ⊆ ↑(band p k)

variable [DecidableEq V]

def Displays (G : SimpleGraph V) (e : J → V × V) (p k : ℕ) (U : Finset J → Set ℕ) :=
  ∀ A, fracChromaticNumber (Diagram.select G e A) = (p:ℝ)/k ∧
    ∀ s, 2*foldPrice (Diagram.select G e A) s = 5*s+1 ↔ s ∈ U A

theorem exact_of_one (d : Ratio p k) (h : 5*k < 2*p)
    (hg : fracChromaticNumber G = (p:ℝ)/k) (he : 2*foldPrice G s = 5*s+1) :
    foldPrice G s = roundUp p k s ∧ s ∈ band p k := by
  have hu := price_bound d hg s
  have hl := above d h (show 0 < s by omega)
  exact ⟨by omega,(on_band d h s).mp (by omega)⟩

omit [DecidableEq V] in
theorem monotone_price {H : SimpleGraph V} (h : G ≤ H) (s : ℕ) :
    foldPrice G s ≤ foldPrice H s := by
  obtain ⟨Ω,i,he,⟨v⟩⟩ := foldPrice.has H s
  exact (show HasFold G s (foldPrice H s) from
    ⟨Ω,i,he,⟨v.pull id (fun _ _ he => h he)⟩⟩).bound

theorem Displays.necessary (d : Ratio p k) (h : 5*k < 2*p) (w : Displays G e p k U) :
    Selected p k U := by
  constructor
  · intro A B hab s hs
    have hv := (w B).2 s |>.mpr hs
    have hu := (exact_of_one d h (w B).1 hv).1
    have he := monotone_price (select_mono G e hab) s
    have hl := price_bound d (w A).1 s
    exact ((w A).2 s).mp (by omega)
  intro A s hs
  exact (exact_of_one d h (w A).1 (((w A).2 s).mpr hs)).2

theorem display (d : Ratio p k) (h : 5*k < 2*p) (hu : Selected p k U) {a : Empty → V}
    (w : ∀ A, Report (Diagram.select G e A) a (roundUp p k) (band p k)
      (accepts _ (fun s A => s ∉ U A) A)) : Displays G e p k U := by
  classical
  intro A
  have hg := CeilingTests.fraction d (w A)
  refine ⟨hg,fun s => ?_⟩
  by_cases hs : s ∈ U A
  · have hb : s ∈ band p k := hu.2 A hs
    rw [CeilingTests.price d (w A),bit_of]
    have hu : ¬(s ∈ band p k ∧ ∀ X, ¬accepts (roundUp p k) (fun s A => s ∉ U A) A s X) :=
      fun ht => ht.2 Empty.elim (not_not.mpr hs)
    rw [ite_eq_right hu,add_zero]
    exact iff_of_true ((on_band d h s).mpr hb) hs
  exact iff_of_false (fun he => by
    obtain ⟨he,hb⟩ := exact_of_one d h hg he
    rw [CeilingTests.price d (w A),bit_of,ite_eq_left ⟨hb,fun _ hn => hn hs⟩] at he
    omega) hs

end FracDenom.Pentagon
