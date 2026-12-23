/-
An integer sign matrix on pairs of half-addresses. The final row
and column are positive. The two-step transform multiplies by the
number of addresses.
-/
import FracDenom.Walsh

open Finset
namespace FracDenom.Radix

variable {A : Type} {n : ℕ}

abbrev Place (n : ℕ) := Fin (n+1)

def pair (w : A → A → ℤ) (i j : A × A) := w i.1 j.1 * w i.2 j.2

structure Grid (A : Type) (n : ℕ) where
  order : Place n ≃ A × A
  w : A → A → ℤ
  sign : ∀ i j, w i j = 1 ∨ w i j = -1
  last_row : ∀ i, pair w (order (Fin.last n)) (order i) = 1
  last_col : ∀ i, pair w (order i) (order (Fin.last n)) = 1
  square : ∀ i j, ∑ k, pair w (order i) (order k) * pair w (order k) (order j) =
    if i = j then (↑(n+1:ℕ):ℤ) else 0

namespace Grid

variable (G : Grid A n)

def entry (i j : Place n) := pair G.w (G.order i) (G.order j)

theorem signs (i j : Place n) : G.entry i j = 1 ∨ G.entry i j = -1 := by
  unfold entry pair
  rcases G.sign (G.order i).1 (G.order j).1 with h|h <;>
    rcases G.sign (G.order i).2 (G.order j).2 with k|k <;> simp [h,k]

include G in
theorem area [Fintype A] : Fintype.card A * Fintype.card A = n+1 := by
  simpa only [Place,Fintype.card_prod,Fintype.card_fin] using
    (Fintype.card_congr G.order).symm

def transform (x : Place n → ℤ) (i : Place n) := ∑ j, G.entry i j * x j

theorem last (x : Place n → ℤ) : G.transform x (Fin.last n) = ∑ i, x i := by
  simp [transform,entry,G.last_row]

theorem twice (x : Place n → ℤ) (i : Place n) :
    G.transform (G.transform x) i = ↑(n+1:ℕ)*x i := by
  unfold transform
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,entry,G.square]
  simp

end Grid

open Walsh

variable {h : ℕ}

theorem tensor (a b : Addr h × Addr h) :
    ∑ c, pair W a c * pair W c b = if a = b then ((2^h:ℤ)*2^h) else 0 := by
  have e (x y : Addr h) : pair W a (x,y) * pair W (x,y) b =
      (W a.1 x * W x b.1) * (W a.2 y * W y b.2) := by simp only [pair]; ring
  rw [Fintype.sum_prod_type]
  simp_rw [e,← Finset.mul_sum,← Finset.sum_mul,W_mul_W]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

theorem half_card (h : ℕ) : Fintype.card (Addr h) = 2^h := by
  simp [Addr,ZMod.card]

theorem exists_grid (he : 2^h * 2^h = n+1) : Nonempty (Grid (Addr h) n) := by
  classical
  let l : Place n ≃ Addr h × Addr h := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_prod,half_card,he])
  let e := l.trans (Equiv.swap (l (Fin.last n)) 0)
  have e0 : e (Fin.last n) = 0 := by simp [e]
  refine ⟨⟨e,W,?_,?_,?_,?_⟩⟩
  · intro i j
    unfold W
    exact neg_one_pow_eq_or ..
  · intro i
    simp [e0,pair,W]
  · intro i
    simp [e0,pair,W]
  · intro i j
    rw [Equiv.sum_comp e (fun c => pair W (e i) c * pair W c (e j)),tensor]
    have hc : (2^h:ℤ)*2^h = ↑(n+1:ℕ) := by exact_mod_cast he
    simp [hc]

end FracDenom.Radix
