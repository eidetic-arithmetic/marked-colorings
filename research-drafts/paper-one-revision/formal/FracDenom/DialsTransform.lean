/-
The two transforms and a digit table give all the leading
prefixes. The unused Walsh row reads the next-to-last one.
-/
import FracDenom.DialsScale

open Finset
namespace FracDenom.Dials
open Radix

variable {A : Type} {n t c s : ℕ} {G : Grid A n}
    {x y z : Place n → ℕ}

structure Front (G : Grid A n) (c t : ℕ) (x y z : Place n → ℕ) : Prop where
  zero : x 0 = 0
  empty : z 0 = 0
  add : ∀ i : Fin n, z i.succ = z i.castSucc + t
  first : ∀ i, G.transform (fun j => ↑(x j)) i = y i
  next : ∀ i : Fin n, G.transform (fun j => ↑(y j)) i.castSucc + z (index n c i.val) = x i.succ

namespace Front

variable (h : Front G c t x y z)
include h

theorem digit (i : Place n) : z i = line n t i := by
  induction i using Fin.induction with
  | zero => simpa [line] using h.empty
  | succ i ih => rw [h.add,ih,line,line,Fin.val_succ,Fin.val_castSucc,Nat.succ_mul]

theorem twice (i : Place n) : G.transform (fun j => ↑(y j)) i = (↑(n+1:ℕ):ℤ)*x i := by
  rw [← show G.transform (fun j => ↑(x j)) = (fun j => ↑(y j)) from funext h.first,G.twice]

theorem read (hc : c < (n+1)^(n+2)) (i : Place n) : x i = left n c t i := by
  induction i using Fin.induction with
  | zero => rw [h.zero,start hc]
  | succ i ih =>
    have hm := h.next i
    rw [h.twice,h.digit,ih] at hm
    simp only [left,Fin.val_succ,Fin.val_castSucc] at hm ⊢
    rw [step c t (by omega : i.val < n+2)]
    exact_mod_cast hm.symm

theorem total : ∑ i, y i = (n+1)*x (Fin.last n) := by
  have he := h.twice (Fin.last n)
  rw [G.last] at he
  exact_mod_cast he

theorem product (hc : c < (n+1)^(n+2)) :
    (n+1)*((∑ i, y i)+z (index n c n)) + z (index n c (n+1)) = c*t := by
  rw [h.total,h.read hc,h.digit,h.digit,left,Fin.val_last,
    ← step c t (by omega : n < n+2),← step c t (by omega : n+1 < n+2),last]

theorem room (hn : 3 ≤ n) (hc : c < (n+1)^(n+2)) (hs : c*t ≤ s) (ht : (n+1)^2*t ≤ s) :
    (∑ i, x i) + (∑ i, y i) + (∑ i, z i) + t ≤ s := by
  have hh := first_room hn hs
  have hd := digit_room (by omega) ht
  have hl : x (Fin.last n) ≤ ∑ i, x i := single_le_sum (f := x) (fun j _ => Nat.zero_le _) (mem_univ _)
  have he : ∑ i, y i ≤ (n+1)*(∑ i, x i) := h.total.trans_le (Nat.mul_le_mul_left _ hl)
  have hm : 2*((∑ i, x i) + (∑ i, y i)) ≤ s := by
    refine (Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)).trans ?_
    rw [add_comm (∑ i, x i),← Nat.succ_mul,← mul_assoc]
    simp_rw [h.read hc]
    exact hh
  simp_rw [h.digit]
  omega

end Front

variable (G)

def right (c t : ℕ) (i : Place n) := (G.transform (fun j => ↑(left n c t j)) i).toNat

theorem positive (hn : 1 ≤ n) (c t) (i : Place n) :
    0 ≤ G.transform (fun j => ↑(left n c t j)) i := by
  have hl : -(∑ j : Fin n, (↑(left n c t j.castSucc):ℤ)) ≤
      ∑ j : Fin n, G.entry i j.castSucc * (left n c t j.castSucc:ℤ) := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rcases G.signs i j.castSucc with he|he <;> rw [he] <;> simp
  have he : ∑ j : Fin n, (↑(left n c t j.castSucc):ℤ) ≤ (left n c t (Fin.last n):ℤ) := by
    exact_mod_cast Dials.earlier hn c t
  rw [Grid.transform,Fin.sum_univ_castSucc,
    show G.entry i (Fin.last n) = 1 from G.last_col i,one_mul]
  omega

theorem works (hn : 1 ≤ n) (hc : c < (n+1)^(n+2)) (t) :
    Front G c t (left n c t) (right G c t) (line n t) := by
  have he (i) : G.transform (fun j => ↑(left n c t j)) i = ↑(right G c t i) :=
    (Int.toNat_of_nonneg (positive G hn c t i)).symm
  refine ⟨start hc _,by simp [line],fun i => ?_,he,fun i => ?_⟩
  · rw [line,line,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]
  · rw [← show G.transform (fun j => ↑(left n c t j)) = (fun j => ↑(right G c t j)) from funext he,
      Grid.twice,left,left,Fin.val_castSucc,Fin.val_succ,step c t (by omega : i.val < n+2)]
    push_cast
    rfl

end FracDenom.Dials
