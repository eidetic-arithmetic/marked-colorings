/-
Explicit record counts at the three denominators outside the general bound.
-/
import FracDenom.StepCountScan

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def smallTest (d M : ℕ) := ∀ a : Fin d, Nat.Coprime a.val d → (scan d a.val (d-1)).2 ≤ M

instance (d M : ℕ) : Decidable (smallTest d M) := by unfold smallTest; infer_instance

theorem six : smallTest 6 1 := by decide +kernel
theorem thirty : smallTest 30 4 := by decide +kernel
theorem ninety : smallTest 90 13 := by decide +kernel

theorem exceptions (v : Slope d a) (w : Loose d a E) (hc : d = 6 ∨ d = 30 ∨ d = 90) :
    E.card ≤ maximum d := by
  apply (by_scan w).trans
  rcases hc with rfl|rfl|rfl
  · exact six ⟨a,v.lt⟩ v.red
  · exact thirty ⟨a,v.lt⟩ v.red
  exact ninety ⟨a,v.lt⟩ v.red

end FracDenom.StepCount
