/-
Assemble arbitrary target and control systems with three extra bits.
-/
import FracDenom.GuardRows

open Finset
namespace FracDenom.Guard
open Branch

variable {I W X : Type} {d s M : ℕ}

theorem assemble [Fintype I] (Q : I → Rule W) (t : I → ℕ)
    (h : ∀ i, Compiles d (t i) (Q i)) :
    Compiles d (∑ i, t i) (fun s σ => ∀ i, Q i s σ) := by
  classical
  choose K hk hc he using h
  let P : Book W := ⟨Σ i, (K i).I,inferInstance,inferInstance,fun x => (K x.1).row x.2⟩
  refine ⟨P,fun x => hk x.1 x.2,?_,fun s σ => ?_⟩
  · simp only [P,Book.cost,Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hc i
  · exact ⟨fun H i => (he i _ _).mp fun j => H ⟨i,j⟩,
      fun H x => (he x.1 _ _).mpr (H x.1) x.2⟩

def System (K : Book W) (L : Book X) (b : X) (M : ℕ) : Rule (Wire W X) := fun s σ =>
  pay W X M s σ ∧ stop W b s σ ∧
    (∀ i, unlock X (K.row i) s σ) ∧ ∀ j, guard W (L.row j) s σ

def work (M t u : ℕ) := (3*(M+2)+1)+(10+(4*t+4*u))

theorem build {K : Book W} {L : Book X} (hk : K.Small d) (hl : L.Small d) (b : X) (M : ℕ) :
    Compiles (d+2) (work M K.cost L.cost) (System K L b M) := by
  have h₁ := assemble (fun i => unlock X (K.row i)) (fun i => 4*(3*(K.row i).n+1))
    fun i => unlock_ok X _ (hk i)
  have h₂ := assemble (fun i => guard W (L.row i)) (fun i => 4*(3*(L.row i).n+1))
    fun i => guard_ok W _ (hl i)
  rw [← Finset.mul_sum] at h₁ h₂
  exact (pay_ok W X d M).both ((stop_ok W b d).both (h₁.both h₂))

structure Rare (L : Book X) (b : X) (Q M : ℕ) : Prop where
  positive : 0 < Q
  witness : ∃ σ : Fin Q → X → Bool, L.Good σ ∧ tally σ (fun a => a b = true) = 1 ∧
    Support σ M
  necessary : ∀ s, ∀ σ : Fin s → X → Bool, L.Good σ → (∀ i, σ i b = false) → s = 0

variable (L : Book X) (b : X) (M : ℕ)

theorem steady {K : Book W} {τ : Fin s → W → Bool} (h : K.Good τ) :
    ∃ σ, System K L b M s σ ∧ Silent {aux 2} σ ∧ main σ = τ := by
  let σ := fun i => set (W := W) (X := X) (τ i) (fun _ => false) false false false
  have hv : tally σ extra = 0 := none (by simp [σ,extra,set,aux])
  have hw : tally σ (fun a => ¬active a) = s := every (by simp [σ,active,set,aux])
  refine ⟨σ,⟨?_,?_,?_,?_⟩,?_,rfl⟩
  · unfold pay; rw [hv]; exact Nat.zero_le _
  · unfold stop; rw [hw]; exact Nat.le_add_right ..
  · exact fun i => (h i).trans (Nat.le_add_left ..)
  · intro i; unfold guard; rw [hw]; exact Nat.le_add_right ..
  · simp [Silent,σ,set,aux]

end FracDenom.Guard
