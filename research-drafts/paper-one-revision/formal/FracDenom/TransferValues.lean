/-
At each matching setting an empty table costs exactly one. The eventual comparison price and attained fractional rate are unchanged.
-/
import FracDenom.TransferTrade

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}
open Rings Mixed
variable {P d q r k c : ℕ}

variable {V I J : Type} [Fintype V] {G : SimpleGraph V} {x : I → V} {R : Record u I}

theorem amount (b : Base u P d) (h₁ : Report G x u E R) (s : ℕ) :
    foldPrice G s = u s + Interpolation.bit (s ∈ E ∧ ∀ X, ¬R s X) := by
  classical
  have hw : Low.Answer G x u (fun t X => t ∈ E → R t X) :=
    ⟨⟨h₁.budget,h₁.extra⟩,h₁.floor⟩
  refine Mixed.price (g := fun t => u t + Interpolation.bit (t ∈ E ∧ ∀ X, ¬R t X))
    hw b.scale s (Nat.le_add_right ..) ?_ ?_
  · rw [bit_of]; split <;> omega
  rw [bit_of]
  by_cases e : s ∈ E
  · simp [e]
  obtain ⟨X⟩ := palette_nonempty (show s ≤ u s by have := b.scale.room s; omega)
  exact iff_of_true ⟨fun _ => X,fun he => (e he).elim⟩ (by simp [e])

theorem last (b : Base u P d) (h₁ : Report G x u E R) : FiniteChange u (foldPrice G) := by
  classical
  refine ⟨E.sup id + 1,fun s hs => ?_⟩
  have he : s ∉ E := fun e => (show E.sup id < s from hs).not_ge (le_sup (f := id) e)
  rw [amount b h₁,bit_of,ite_eq_right (fun hh => he hh.1),add_zero]

theorem fraction [DecidableEq V] (b : Base u P d) (h₁ : Report G x u E R) :
    fracChromaticNumber G = (P:ℝ)/d := by
  have m := keeps_base b (u := foldPrice G) ⟨_,inferInstance,_,fun _ => rfl⟩
    (fun _ => h₁.floor (foldPrice.has G _)) (last b h₁)
  have hd := m.den
  apply le_antisymm
  · obtain ⟨s,hs,he⟩ := m.touch
    refine ((foldPrice.has G s).ratio hs).trans_eq ?_
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact_mod_cast he.symm
  obtain ⟨j,hj,⟨n,hn,he⟩,-⟩ := small_tight_fold G
  have hi : (P:ℝ)*j ≤ (d:ℝ)*n := by exact_mod_cast (m.floor j).trans (Nat.mul_le_mul_left _ hn.bound)
  rw [he,← mul_assoc] at hi
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact le_of_mul_le_mul_right hi (by positivity)

theorem Model.matching [Fintype I] [Fintype J] (m : Model f c L u) (A : Policy u I J) :
    Realizes u (Icc 1 L) A ↔ Coherent (Icc 1 L) A :=
  m.independent _ _ A

theorem Model.values [DecidableEq V] (m : Model f c L u) (b : Base u P d)
    (h₁ : Report G x u (Icc 1 L) R) :
    fracChromaticNumber G = (P:ℝ)/d ∧ FiniteChange f (foldPrice G) ∧
      ∀ s, 0 < s → s ≤ L → foldPrice G s = c*s+1 + Interpolation.bit (∀ X, ¬R s X) := by
  refine ⟨fraction b h₁,?_,fun s hs he => ?_⟩
  · obtain ⟨A,ha⟩ := last b h₁
    obtain ⟨B,hb⟩ := m.range.last
    exact ⟨A+B,fun s h => (ha _ (by omega)).trans (hb _ (by omega))⟩
  rw [amount b h₁,and_iff_right (mem_Icc.mpr ⟨hs,he⟩)]
  exact congrArg (·+_) (m.initial (hs.trans_le he) hs he)

end FracDenom.Transfer
