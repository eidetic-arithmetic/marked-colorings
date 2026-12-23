/-
Fill zero or one full selected block. Use the next l positions
for D and the final l for E. The observed bit can occupy any prefix.
-/
import FracDenom.SoloRead
import FracDenom.GuardFree

open Finset
namespace FracDenom.Solo
open Branch
open Guard (active extra spare target aux)

variable {X : Type} {s t l z q : ℕ} {b : X} {L : Book X} {c : Bool}

def label (z : ℕ) (c : Bool) (i : Fin s) (w : Bool) : Bool :=
  if w then decide (i.val < z) else !c

def write (τ : Fin t → X → Bool) (l z : ℕ) (c : Bool) (i : Fin (t+(l+l))) : Word X :=
  Guard.set (label z c i) (Fin.addCases τ (fun _ _ => false) i)
    (decide (i.val < t)) false (decide (i.val < t+l))

theorem read_back (τ : Fin t → X → Bool) (l z : ℕ) (c : Bool) (p : Test X) :
    tally τ p = tally (write τ l z c) (fun a => active a ∧ p (a ∘ Guard.control)) := by
  classical
  rw [tally_sum,tally_sum,Fin.sum_univ_add]
  simp [write,active,aux,Guard.set,Function.comp_def,Guard.control]

theorem amounts (τ : Fin t → X → Bool) (l z : ℕ) (c : Bool) :
    tally (write τ l z c) active = t ∧ tally (write τ l z c) D = l ∧
    tally (write τ l z c) E = l := by
  let σ := write τ l z c
  have hh : tally σ active = t :=
    (Guard.count_initial t fun i => by simp [σ,write,active,Guard.set,aux]).trans (min_eq_right (by omega))
  have hl : tally σ spare = t+l :=
    (Guard.count_initial (t+l) fun i => by simp [σ,write,spare,Guard.set,aux]).trans (min_eq_right (by omega))
  have hd : tally σ active + tally σ D = tally σ spare := by
    classical
    rw [tally_sum,tally_sum,tally_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : active (σ i)
    · have he : spare (σ i) := by
        simp only [σ,write,active,Guard.set,aux,spare] at *
        simp at h ⊢
        omega
      simp [D,h,he]
    · simp [D,h]
  have := parts σ
  have := tally_not σ active
  change tally σ active = t ∧ tally σ D = l ∧ tally σ E = l
  omega

end FracDenom.Solo
