/-
Two copies of the symbols pay only one erasure for each
incident collision. Use opposite orders in the two copies.
-/
import FracDenom.SpokeCopies

open Finset SimpleGraph
namespace FracDenom.Spokes
open Excess
open Girth (nbr mem_nbr card_nbr)
noncomputable section

variable {Ω V : Type} [DecidableEq Ω] [Fintype V] {G : SimpleGraph V}
    {X : V → Finset Ω} {i j : V} {n : ℕ}

def first (x y : V) : Bool := decide (Fintype.equivFin V x < Fintype.equivFin V y)

theorem opposite (h : i ≠ j) (c : Bool) : c = first i j ∨ c = first j i := by
  have hh := (Fintype.equivFin V).injective.ne h
  unfold first
  cases c <;> simp <;> omega

def erase (G : SimpleGraph V) (X : V → Finset Ω) (i : V) :=
  (nbr G i).biUnion fun j => (X i ∩ X j).image fun z => (z,first i j)

def keep (G : SimpleGraph V) (X : V → Finset Ω) (i : V) :=
  X i ×ˢ (univ : Finset Bool) \ erase G X i

theorem paid (e : G.Adj i j) {c : Bool} {x : Ω} (h : (x,c) ∈ keep G X i) (hx : x ∈ X j) :
    c ≠ first i j := by
  intro he
  apply (mem_sdiff.mp h).2
  exact mem_biUnion.mpr ⟨j,mem_nbr.mpr e,
    mem_image.mpr ⟨x,mem_inter.mpr ⟨(mem_product.mp (mem_sdiff.mp h).1).1,hx⟩,
      Prod.ext rfl he.symm⟩⟩

theorem clean (e : G.Adj i j) : Disjoint (keep G X i) (keep G X j) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,c⟩ hi hj
  exact (opposite e.ne c).elim (paid e hi (mem_product.mp (mem_sdiff.mp hj).1).1)
    (paid e.symm hj (mem_product.mp (mem_sdiff.mp hi).1).1)

theorem waste (h : ∀ j, G.Adj i j → (X i ∩ X j).card ≤ n) :
    (erase G X i).card ≤ (nbr G i).card*n := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ nbr G i, n := sum_le_sum fun j hj =>
      card_image_le.trans (h j (mem_nbr.mp hj))
    _ = _ := by simp

variable {k b d m Δ e : ℕ} {A : State Ω k} {B : V → State Ω k}

theorem preserve (hd : DegLE G Δ) (hΔ : 2 ≤ Δ) (h : Fits G m b d A B)
    (he : k+e = (2*m+b)*d) (hj : G.Adj i j) :
    2*(m*d)-Δ*e ≤ (keep G (lost A B) i).card := by
  let u := m*d-(lost A B i).card
  have hu : (lost A B i).card + u = m*d := Nat.add_sub_of_le (h.size _)
  rw [add_mul,mul_assoc] at he
  have hs {j} (h' : G.Adj i j) :
      (lost A B i ∩ lost A B j).card + u ≤ e := by
    have := h.control h'
    have := h.size j
    omega
  have hle : u ≤ e := (Nat.le_add_left ..).trans (hs hj)
  have hw : (erase G (lost A B) i).card ≤ Δ*(e-u) :=
    (waste (n := e-u) (X := lost A B) (G := G) (i := i)
      (fun _ e' => Nat.le_sub_of_add_le (hs e'))).trans
        (Nat.mul_le_mul_right _ ((card_nbr _ _).trans_le (hd i)))
  have heq : Δ*e = Δ*(e-u)+Δ*u := by rw [← mul_add,Nat.sub_add_cancel hle]
  have h₁ := Nat.mul_le_mul_right u hΔ
  unfold keep
  apply le_trans _ (le_card_sdiff ..)
  rw [card_product,card_univ,Fintype.card_bool]
  omega

theorem recover (hd : DegLE G Δ) (hΔ : 2 ≤ Δ) (h : Fits G m b d A B)
    (he : k+e = (2*m+b)*d) :
    HasFold G (2*(m*d)-Δ*e) (2*k) := by
  have hs : (A.val ×ˢ (univ : Finset Bool)).card = 2*k := by simp [A.property,mul_comm]
  rw [← hs]
  refine subpalette G _ (keep G (lost A B)) ?_ ?_
    (fun _ _ hj => preserve hd hΔ h he hj) (fun _ _ hj => clean hj)
  · rw [hs]
    have := Nat.mul_le_mul_right e hΔ
    rw [add_mul,mul_assoc] at he
    omega
  intro i x hx
  have := mem_product.mp (mem_sdiff.mp hx).1
  exact mem_product.mpr ⟨(mem_sdiff.mp this.1).1,this.2⟩

end
end FracDenom.Spokes
