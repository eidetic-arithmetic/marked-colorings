/-
Inside and outside a single list. The sum of the two
intersection errors is controlled by the unused distance.
-/
import FracDenom.SpokeGraph

open Finset SimpleGraph
namespace FracDenom.Spokes
open Excess

variable {Ω V : Type} [DecidableEq Ω] {k d m b : ℕ}
    {G : SimpleGraph V} {i j : V}
    {A : State Ω k} {B : V → State Ω k}

def lost (A : State Ω k) (B : V → State Ω k) (i : V) := A.val \ (B i).val
def gain (A : State Ω k) (B : V → State Ω k) (i : V) := (B i).val \ A.val

theorem same (A : State Ω k) (B : V → State Ω k) (i : V) :
    (lost A B i).card = (gain A B i).card := by
  have hx := card_sdiff_add_card_inter A.val (B i).val
  have hy := card_sdiff_add_card_inter (B i).val A.val
  rw [A.property] at hx
  rw [(B i).property,inter_comm] at hy
  unfold lost gain;omega

theorem outside (A : State Ω k) (B : V → State Ω k) (i j : V) :
    ((B i).val ∩ (B j).val).card + (lost A B i ∪ lost A B j).card =
      k + (gain A B i ∩ gain A B j).card := by
  have h : (lost A B i ∪ lost A B j) ⊆ A.val := by
    intro x hx; simp [lost] at hx;tauto
  have ha := card_sdiff_add_card_eq_card h
  rw [A.property] at ha
  have hh : (B i).val ∩ (B j).val =
      (A.val \ (lost A B i ∪ lost A B j)) ∪ (gain A B i ∩ gain A B j) := by
    ext; simp [lost,gain];tauto
  rw [hh,card_union_of_disjoint];swap
  · apply Finset.disjoint_left.mpr; intro x hx hy; simp [gain] at hy;exact hy.1.2 (mem_sdiff.mp hx).1
  omega

theorem edge_count (A : State Ω k) (B : V → State Ω k) (i j : V) :
    k+(lost A B i ∩ lost A B j).card + (gain A B i ∩ gain A B j).card =
      ((B i).val ∩ (B j).val).card + (lost A B i).card + (lost A B j).card := by
  have := outside A B i j
  have := card_union_add_card_inter (lost A B i) (lost A B j)
  omega

variable (h : Fits G m b d A B)
include h

theorem Fits.size (i : V) : (lost A B i).card ≤ m*d := (same A B i).trans_le (h.near i)

theorem Fits.control (e : G.Adj i j) :
    k + (lost A B i ∩ lost A B j).card + (gain A B i ∩ gain A B j).card ≤
      b*d + (lost A B i).card + (lost A B j).card := by
  rw [edge_count]
  exact Nat.add_le_add_right (Nat.add_le_add_right (h.overlap e) _) _

theorem Fits.bound (e : G.Adj i j) : k ≤ (2*m+b)*d := by
  have := h.control e
  have := h.size i
  have := h.size j
  rw [add_mul,mul_assoc]
  omega

theorem Fits.rigid (e : G.Adj i j) (hk : k = (2*m+b)*d) :
    (lost A B i).card = m*d ∧ (gain A B i).card = m*d ∧
    Disjoint (lost A B i) (lost A B j) ∧ Disjoint (gain A B i) (gain A B j) := by
  have := h.control e
  have := h.size i
  have := h.size j
  rw [add_mul,mul_assoc] at hk
  rw [← same,disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty,
    ← card_eq_zero,← card_eq_zero];omega

end FracDenom.Spokes
