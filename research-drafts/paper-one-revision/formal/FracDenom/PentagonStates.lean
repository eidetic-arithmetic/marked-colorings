/-
Trace an independent set on the five-cycle, whose edges
have difference two. The ten nonempty traces form a cycle.
-/
import FracDenom.ProductPath

open Finset SimpleGraph
namespace FracDenom.Pentagon

abbrev Site := ZMod 5
abbrev State := Site × Bool

def sees (a : State) (i : Site) : Prop :=
  i = a.1 ∨ a.2 = true ∧ i = a.1+1

instance (a : State) (i : Site) : Decidable (sees a i) := by unfold sees; infer_instance

def code (a : State) : ℤ := 2*(a.1.val:ℤ) + if a.2 then 1 else 0
def delta (a b : State) : ℤ := (code b - code a + 4)%10 - 4
def diff (a b : State) : Finset Site := univ.filter fun i => ¬(sees a i ↔ sees b i)

variable {a b c d : State} {i : Site}

theorem mem_diff : i ∈ diff a b ↔ ¬(sees a i ↔ sees b i) := by simp [diff]

set_option maxHeartbeats 800000 in
theorem trace_bounds : ∀ a b : State,
    ((diff a b).card ≤ 1 → -1 ≤ delta a b ∧ delta a b ≤ 1) ∧
    ((diff a b).card ≤ 2 → -4 ≤ delta a b ∧ delta a b ≤ 4 ∧
      (delta a b = -4 ∨ delta a b = 4 → a.2 = false ∧ b.2 = false)) ∧
    ((diff a b).card ≤ 1 → a.2 = false → b.2 = false → delta a b = 0) := by
  decide +kernel

end FracDenom.Pentagon
