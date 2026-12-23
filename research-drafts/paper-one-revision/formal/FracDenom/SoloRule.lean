/-
Select a sublist with a rare event. The remaining positions are
in two equal parts. Two independent switches can pay for one
occurrence of the rare event at the first odd fold.
-/
import FracDenom.BranchSums
import FracDenom.GuardRead

open Finset
namespace FracDenom.Solo
open Branch Guard

variable {X : Type} {s q : ℕ}

abbrev Word (X : Type) := Guard.Word Bool X
abbrev Alphabet (X : Type) := Guard.Wire Bool X

def D (a : Word X) := ¬ active a ∧ spare a
def E (a : Word X) := ¬ active a ∧ ¬ spare a
def tick (b : X) (a : Word X) := active a ∧ a (control b) = true
def visible (i : Bool) (a : Word X) := a (target i) = true

def RuleAt (L : Book X) (b : X) : Rule (Alphabet X) := fun s σ =>
  (∀ i, guard Bool (L.row i) s σ) ∧
    tally σ D ≤ tally σ E + tally σ extra ∧ tally σ E ≤ tally σ D + tally σ extra ∧
    tally σ (tick b) ≤ tally σ D + tally σ (visible true) + tally σ (visible false)

structure Timer (L : Book X) (b : X) (q : ℕ) : Prop where
  odd : q % 2 = 1
  sample : ∃ σ : Fin q → X → Bool, L.Good σ ∧ tally σ (fun a => a b = true) = 1
  exact : ∀ s, ∀ σ : Fin s → X → Bool, L.Good σ → q*tally σ (fun a => a b = true) = s

theorem compile {L : Book X} (h : L.Small 6) (b : X) :
    Compiles 8 (4*L.cost+123) (RuleAt L b) := by
  have ht := assemble (fun i => guard Bool (L.row i)) (fun i => 4*(3*(L.row i).n+1))
    fun i => guard_ok Bool _ (h i)
  rw [← Finset.mul_sum] at ht
  have ha : Local 1 (active : Test (Alphabet X)) := variable_bit _ _
  have hv : Local 2 (extra : Test (Alphabet X)) := (variable_bit _ _).small (by decide)
  have hz : Local 1 (spare : Test (Alphabet X)) := variable_bit _ _
  have hd : Local 2 (D : Test (Alphabet X)) := ha.not.and hz
  have he : Local 2 (E : Test (Alphabet X)) := ha.not.and hz.not
  have hh : Local 2 (tick b) := ha.and (variable_bit _ _)
  have hi (i) : Local 2 (visible i : Test (Alphabet X)) := (variable_bit _ _).small (by decide)
  have h₁ := hd.le_pair he hv
  have h₂ := he.le_pair hd hv
  have h₃ := hh.le_triple hd (hi true) (hi false)
  have hu := (h₁.both (h₂.both h₃)).weaken (show 2 ≤ 8 by decide)
    (show sumCost 2 3+(sumCost 2 3+sumCost 2 4) ≤ 123 by decide)
  exact ht.both hu

theorem parts (σ : Fin s → Word X) :
    tally σ D + tally σ E = tally σ (fun a => ¬ active a) := by
  classical
  rw [tally_sum,tally_sum,tally_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    by_cases ha : active (σ i) <;> by_cases hz : spare (σ i) <;> simp [ha,hz,D,E]

end FracDenom.Solo
