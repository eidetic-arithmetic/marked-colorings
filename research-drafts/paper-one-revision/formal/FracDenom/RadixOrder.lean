/-
Explicit order and degree at the least fold 1+r+...+r^r. The bound
is linear in r whenever the girth charge fits in a half-address space.
-/
import FracDenom.BranchTail
import FracDenom.RadixList

open Finset SimpleGraph
namespace FracDenom.Radix
open Branch

variable {A : Type} {n m N g : ℕ}

theorem wire_size [Fintype A] : Fintype.card (Wire A) = 4 * Fintype.card A + 2 := by
  simp only [Wire,Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

theorem cost_le (h : m*m = n+1) : cost m n ≤ 4000*(n+1) := by
  have he : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have hm : m ≤ m*m := Nat.le_mul_of_pos_left m he
  unfold cost Grid.halfCost oneCost
  rw [show budget 6 = 385 by decide]
  nlinarith only [hm,h,Nat.zero_le n]

theorem size_le (h : m*m = n+1) (hg : (cap 6+1)^g ≤ m) :
    price 6 g (2*(4*m+2)+3) (cost m n) ≤ 3000000*(n+1) := by
  have he : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have hm : m ≤ m*m := Nat.le_mul_of_pos_left m he
  have ha : (2*(4*m+2)+3)*(cap 6+1)^g ≤ 15*(n+1) := by
    apply le_trans (Nat.mul_le_mul_left _ hg)
    nlinarith only [h,hm]
  unfold price
  have hc := cost_le h
  omega

theorem degree_eq : cap 6+2 = 90899 := by decide

theorem exact_order [Fintype A] (G : Grid A n) (hn : 1 ≤ n)
    (hg : (cap 6+1)^g ≤ Fintype.card A) (hN : 3000000*(n+1) ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ Fixed H x y 1 (scale n) 90899 g := by
  obtain ⟨U,i,j,P,hu,hp⟩ := G.compile.precise g
  rw [wire_size] at hu
  have he := hu.trans ((size_le G.area hg).trans hN)
  have h : Fixed (P.graph ∅) (P.left (output A)) (P.right (output A)) 1 (scale n) (cap 6) g :=
    hp.force (output A) (G.witness hn) (fun s σ h => by rw [one_mul]; exact Grid.marked h)
  let t := N-Fintype.card U
  refine ⟨Long U t,inferInstance,inferInstance,_,_,_,?_,degree_eq ▸ h.more t⟩
  rw [add_order,Nat.add_sub_of_le he]

end FracDenom.Radix
