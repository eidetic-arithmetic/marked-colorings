/-
Round a finite sample down and fill the leftover positions.
Every Boolean observation loses at most the size of the support.
-/
import FracDenom.BranchCompare
import FracDenom.TrialHistogram

open Finset
namespace FracDenom.Guard
open Branch

variable {W D : Type} {s Q M : ℕ}

def Support (σ : Fin Q → W → Bool) (M : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (f : Fin Q → D) (φ : D → W → Bool),
    Fintype.card D ≤ M ∧ σ = φ ∘ f

theorem hist_tally [Fintype D] [DecidableEq D] (f : Fin Q → D) (φ : D → W → Bool) (P : Test W)
    [DecidablePred (fun d => P (φ d))] :
    tally (φ ∘ f) P = ∑ d ∈ univ.filter (fun d => P (φ d)), hist f univ d := by
  rw [hist_filter]
  unfold tally
  apply congrArg card
  ext x; simp

theorem Support.round {σ : Fin Q → W → Bool} (h : Support σ M) (hq : 0 < Q) (s : ℕ) :
    ∃ τ : Fin s → W → Bool, ∀ P : Test W, s*tally σ P ≤ Q*(tally τ P + M) := by
  classical
  obtain ⟨D,i,f,φ,hm,rfl⟩ := h
  let n (a : D) := (s*hist f univ a)/Q
  have hs : ∑ a, n a ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [Finset.mul_sum]
    refine (sum_le_sum (s := univ) fun a _ =>
      Nat.mul_div_le (s*hist f univ a) Q).trans ?_
    rw [← Finset.mul_sum,hist_total,card_univ,Fintype.card_fin,mul_comm]
  obtain ⟨g,hg⟩ := exists_partial_histogram s n hs
  let a₀ := f ⟨0,hq⟩
  let u (x) := (g x).getD a₀
  have hu (a) : s*hist f univ a ≤ Q*(hist u univ a + 1) := by
    have hh : n a ≤ hist u univ a := by
      rw [← hg]
      refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩
      simp [u,(mem_filter.mp hx).2]
    exact (Nat.lt_mul_div_succ _ hq).le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hh))
  refine ⟨φ ∘ u,fun P => ?_⟩
  rw [hist_tally,hist_tally,Finset.mul_sum]
  refine (sum_le_sum fun a _ => hu a).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ((card_le_univ _).trans hm) _)

theorem Support.bounded {σ : Fin Q → W → Bool} (h : Support σ M) (hq : 0 < Q)
    (hs : s ≤ Q) :
    ∃ τ : Fin s → W → Bool, (∀ P : Test W, s*tally σ P ≤ Q*(tally τ P + min s (M+1))) ∧
      ∀ P : Test W, tally σ P = 1 → tally τ P ≤ min s (M+1) := by
  classical
  obtain ⟨τ,hτ⟩ := h.round hq s
  refine ⟨τ,fun p => ?_,fun p hp => ?_⟩
  · by_cases h : s ≤ M+1
    · have ht : tally σ p ≤ Q := by simpa [tally] using card_le_univ (univ.filter (fun i => p (σ i)))
      rw [min_eq_left h,mul_comm s]
      exact Nat.mul_le_mul ht (Nat.le_add_left ..)
    · rw [min_eq_right (le_of_not_ge h)]
      exact (hτ p).trans (by gcongr; omega)
  · have h₁ := hτ (fun x => ¬p x)
    have h₂ := congrArg (s * ·) (tally_not σ p)
    have h₃ := congrArg (Q * ·) (tally_not τ p)
    rw [hp,mul_add,mul_one,mul_comm s Q] at h₂
    rw [mul_add] at h₃ h₁
    apply le_min (by have := tally_not τ p; omega)
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_add,mul_one]
    omega

end FracDenom.Guard
