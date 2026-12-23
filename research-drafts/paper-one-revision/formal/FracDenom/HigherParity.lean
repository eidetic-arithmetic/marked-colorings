/-
Correcting the odd-fold example leaves a pure failure of attainment.
-/
import FracDenom.HigherLeast

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

def alternate (c s : ℕ) := if s=0 then 0 else if 2 ∣ s then 1 else c-1

theorem odd_repair (hc : 3 ≤ c) : repair (fees c (oddFee c)) = fees c (alternate c) := by
  funext i
  rcases i with _|i
  · simp [repair,fees,oddFee,alternate]
  rw [repair]
  simp only [fees,oddFee,alternate,mul_add,mul_one]
  split_ifs <;> first | contradiction | omega

theorem odd_band (hc : 3 ≤ c) : Band c (fun s => c*s) (fees c (oddFee c)) :=
  ⟨Price.linear c,fun _ => le_rfl,fun _ => Nat.le_add_right ..,
    fun i _ => Nat.add_le_add_left ((sharp hc).2.1 i) _⟩

theorem odd_miss (hc : 3 ≤ c) : ¬Levels.Touch c (fees c (alternate c)) := by
  rintro ⟨i,l,k⟩
  simp only [fees,alternate] at k
  split_ifs at k <;> omega

theorem odd_prefix (hc : 3 ≤ c) :
    Prefix (fees c (alternate c)) ∧ ¬Price (fees c (alternate c)) := by
  have a := odd_band hc
  have g := a.corrected hc
  rw [← odd_repair hc]
  have n : ¬Levels.Touch c (repair (fees c (oddFee c))) := by
    rw [odd_repair hc]; exact odd_miss hc
  exact ⟨(g.prefix_iff hc).mpr ⟨repair_series (fee_series.mpr (sharp hc).1),
      a.repaired_rise hc⟩,fun w => n (g.necessary w ⟨1,by decide,rfl⟩)⟩

end FracDenom.Higher
