/-
The positive register gives an odd sample size, of logarithm
at least r log r. Only a linear number of vertices are needed.
-/
import FracDenom.SoloPrice
import FracDenom.RadixBudget

open Finset SimpleGraph
namespace FracDenom.Solo
open Branch Radix

variable {A : Type} {h n g m u : ℕ}

theorem odd_scale (he : 2^h * 2^h = n+1) (hn : 1 ≤ n) :
    1 < scale n ∧ scale n % 2 = 1 := by
  have hp : 0 < h := Nat.pos_of_ne_zero fun e => by subst h; simp at he; omega
  have hd : 2 ∣ n+1 := he ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hp.ne') _
  have hc : 2 ∣ ∑ i : Fin n, powers n i.succ := by
    exact dvd_sum fun i _ => hd.trans (dvd_pow_self _ (by simp))
  have hb := hd.trans (dvd_pow_self (n+1) (by omega : n+1 ≠ 0))
  refine ⟨lt_of_lt_of_le (one_lt_pow₀ (by omega) (by omega)) (at_least n),?_⟩
  rw [scale,Fin.sum_univ_succ,show powers n 0 = 1 by simp [powers]]
  omega

theorem timer [Fintype A] (G : Grid A n) (hn : 1 ≤ n) (ho : scale n % 2 = 1) :
    ∃ L : Book (Radix.Wire A), L.Small 6 ∧ L.cost ≤ cost (Fintype.card A) n ∧
      Timer L (output A) (scale n) := by
  obtain ⟨L,hl,hc,he⟩ := G.compile
  have ht (s) (σ : Fin s → Radix.Wire A → Bool) (hs : L.Good σ) :
      scale n*tally σ (fun a => a (output A) = true) = s := by
    have hh := Grid.marked ((he ..).mp hs)
    refine Eq.trans ?_ hh
    unfold tally
    congr 3
  obtain ⟨σ,hσ⟩ := G.witness hn
  have hh := (he ..).mpr hσ
  exact ⟨L,hl,hc,ho,⟨σ,hh,Nat.eq_of_mul_eq_mul_left (scale_pos n)
    ((ht _ _ hh).trans (mul_one _).symm)⟩,ht⟩

theorem fee (he : m*m = n+1) (hg : (cap 8+1)^g ≤ m) (hu : u ≤ cost m n) :
    Branch.price 8 g (2*(2+(4*m+2+3))+3) (4*u+123) ≤ 15000000*(n+1) := by
  have hp : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at he
  have hm : m ≤ m*m := Nat.le_mul_of_pos_left m hp
  have ha : (2*(2+(4*m+2+3))+3)*(cap 8+1)^g ≤ 25*(n+1) := by
    apply le_trans (Nat.mul_le_mul_left _ hg)
    nlinarith only [he,hm]
  have hc := cost_le he
  unfold Branch.price
  omega

end FracDenom.Solo
