/-
At every length through Q a single occurrence of the spare bit
suffices for every target word. Round the control sample once,
with the same error allowance in every predicate.
-/
import FracDenom.GuardRead

open Finset
namespace FracDenom.Guard
open Branch

variable {W X : Type} {s Q M : ℕ} {K : Book W} {L : Book X} {b : X}

theorem count_initial {σ : Fin s → W → Bool} {p : Test W} (u : ℕ)
    (h : ∀ i, p (σ i) ↔ i.val < u) : tally σ p = min s u := by
  classical
  exact (congrArg card (filter_congr fun i _ => h i)).trans (prefix_count s u)

theorem Rare.free (r : Rare L b Q M) (τ : Fin s → W → Bool) (hs : 0 < s) (hu : s ≤ Q) :
    ∃ σ, System K L b M s σ ∧ tally σ spare = 1 ∧ main σ = τ := by
  obtain ⟨v,hv,he,hM⟩ := r.witness
  obtain ⟨u,h₁,h₂⟩ := hM.bounded r.positive hu
  let σ := fun i => set (τ i) (u i) true (decide (i.val < M+1)) (decide (i.val < 1))
  have hx : tally σ extra = min s (M+1) :=
    count_initial _ fun i => by simp [extra,σ,set,aux]
  have hy : tally σ spare = 1 :=
    (count_initial 1 fun i => by simp [spare,σ,set,aux]).trans (min_eq_right hs)
  have ha : tally σ active = s := every fun i => rfl
  refine ⟨σ,⟨?_,?_,?_,?_⟩,hy,rfl⟩
  · unfold pay
    rw [hx,hy,mul_one]
    exact min_le_right ..
  · unfold stop
    have hh : tally σ (fun a => active a ∧ a (control b) = false) =
        tally u (fun a => ¬ a b = true) :=
      same_tally fun i => by simp [active,σ,set,aux,control]
    rw [hh,hx]
    have := h₂ _ he
    have := tally_not u (fun a => a b = true)
    omega
  · intro i; unfold unlock; rw [ha]; exact Nat.le_add_right ..
  · intro i
    unfold guard
    apply le_trans _ (Nat.le_add_left ..)
    rw [hx]
    have ht (t : Term X) : tally σ (hit (select t)) = tally u (hit t) := by
      rw [select_hit]
      exact same_tally fun j => ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
    simp_rw [ht]
    apply Nat.le_of_mul_le_mul_left _ r.positive
    rw [mul_comm Q s,Finset.mul_sum]
    have hi := Nat.mul_le_mul_left s (hv i)
    rw [Finset.mul_sum] at hi
    exact hi.trans (sum_le_sum fun j _ => h₁ _)

end FracDenom.Guard
