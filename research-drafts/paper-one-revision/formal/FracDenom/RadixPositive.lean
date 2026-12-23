/-
Put the largest power in the all-positive column. Every transformed
entry is then positive and the two sets of counts fill one sample.
-/
import FracDenom.RadixGrid

open Finset
namespace FracDenom.Radix

variable {A : Type} {n r : ℕ}

def powers (n : ℕ) (i : Place n) := (n+1)^i.val

def scale (n : ℕ) := (∑ i, powers n i)+(n+1)^(n+1)

theorem at_least (n : ℕ) : (n+1)^(n+1) ≤ scale n := Nat.le_add_left ..

theorem scale_pos (n : ℕ) : 0 < scale n := lt_of_lt_of_le (by positivity) (at_least n)

theorem earlier (hr : 2 ≤ r) (n : ℕ) :
    (∑ i : Fin n, r^i.val) < r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    exact (Nat.add_lt_add_right ih _).trans_le
      (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hr)

namespace Grid

variable (G : Grid A n) {x y : Place n → ℕ}

structure Solves (x y : Place n → ℕ) : Prop where
  first : ∀ i, G.transform (fun j => ↑(x j)) i = y i
  next : ∀ i : Fin n, G.transform (fun j => ↑(y j)) i.castSucc = x i.succ

variable {G}

theorem Solves.step (h : G.Solves x y) (i : Fin n) : x i.succ = (n+1)*x i.castSucc := by
  have he := G.twice (fun j => ↑(x j)) i.castSucc
  rw [show G.transform (fun j => ↑(x j)) = (fun j => ↑(y j)) from funext h.first,h.next] at he
  exact_mod_cast he

theorem Solves.power (h : G.Solves x y) (i : Place n) : x i = powers n i * x 0 := by
  induction i using Fin.induction with
  | zero => simp [powers]
  | succ i ih =>
    rw [h.step,ih]
    simp only [powers,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring

theorem Solves.total (h : G.Solves x y) : (∑ i, x i)+(∑ i, y i) = scale n*x 0 := by
  have he := G.twice (fun j => ↑(x j)) (Fin.last n)
  rw [show G.transform (fun j => ↑(x j)) = (fun j => ↑(y j)) from funext h.first,G.last] at he
  have hy : ∑ i, y i = (n+1)*x (Fin.last n) := by exact_mod_cast he
  rw [hy,h.power (Fin.last n),scale,add_mul (∑ i, powers n i),Finset.sum_mul]
  congr 1
  · exact sum_congr rfl fun i _ => h.power i
  · rw [powers,Fin.val_last,pow_succ]; ring

variable (G)

theorem positive (hn : 1 ≤ n) (i : Place n) :
    0 < G.transform (fun j => ↑(powers n j)) i := by
  have hl : -(∑ j : Fin n, (↑(powers n j.castSucc):ℤ)) ≤
      ∑ j : Fin n, G.entry i j.castSucc * (powers n j.castSucc:ℤ) := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rcases G.signs i j.castSucc with he|he <;> rw [he] <;> simp
  have he : ∑ j : Fin n, (↑(powers n j.castSucc):ℤ) < (powers n (Fin.last n):ℤ) := by
    simp only [powers,Fin.val_castSucc,Fin.val_last]
    exact_mod_cast earlier (r := n+1) (by omega) n
  rw [transform,Fin.sum_univ_castSucc,
    show G.entry i (Fin.last n) = 1 from G.last_col i,one_mul]
  omega

def dual (i : Place n) := (G.transform (fun j => ↑(powers n j)) i).toNat

theorem solves (hn : 1 ≤ n) : G.Solves (powers n) G.dual := by
  have he (i) : G.transform (fun j => ↑(powers n j)) i = ↑(G.dual i) :=
    (Int.toNat_of_nonneg (G.positive hn i).le).symm
  refine ⟨he,fun i => ?_⟩
  rw [← show G.transform (fun j => ↑(powers n j)) = (fun j => ↑(G.dual j)) from funext he,
    twice,powers,powers,Fin.val_castSucc,Fin.val_succ,pow_succ,Nat.cast_mul,mul_comm]

end Grid
end FracDenom.Radix
