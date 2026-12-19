/-
Rows are the rungs. Row zero and row 6D supply the four corners.
The column is distance along the rung from its left endpoint.
-/
import FracDenom.ThetaGraph

open SimpleGraph Finset
namespace FracDenom.Ladder
open Theta (Port Slots Assigned)

def span (D i : ℕ) := if i%2 = 0 then 2*D else 4*D+1
def order (D : ℕ) := (9*D+1)*(2*D+1)

variable {D i j r c : ℕ}

theorem short (D i : ℕ) : span D (2*i) = 2*D := by simp [span]
theorem long (D i : ℕ) : span D (2*i+1) = 4*D+1 := by simp [span]
theorem minimum (D i : ℕ) : 2*D ≤ span D i := by unfold span; split <;> omega
theorem last (D : ℕ) : span D (6*D) = 2*D := by rw [show 6*D = 2*(3*D) by omega,short]

@[ext]
structure Pin (D : ℕ) where
  row : ℕ
  col : ℕ
  hr : row ≤ 6*D
  hc : col ≤ span D row
deriving DecidableEq

def pos (D i j : ℕ) : Pin D :=
  ⟨min i (6*D),min j (span D (min i (6*D))),min_le_right ..,min_le_right ..⟩

instance (D : ℕ) : Inhabited (Pin D) := ⟨pos D 0 0⟩

def coords (D : ℕ) : Pin D ≃ Σ i : Fin (6*D+1), Fin (span D i.val+1) where
  toFun x := ⟨⟨x.row,Nat.lt_succ_of_le x.hr⟩,⟨x.col,Nat.lt_succ_of_le x.hc⟩⟩
  invFun y := ⟨y.1.val,y.2.val,Nat.le_of_lt_succ y.1.isLt,Nat.le_of_lt_succ y.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (D : ℕ) : Fintype (Pin D) := Fintype.ofEquiv _ (coords D).symm

theorem summation (D m : ℕ) :
    ∑ i ∈ range (2*m+1), (span D i+1) = (3*m+1)*(2*D+1) := by
  induction m with
  | zero => simp [span]
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      long,show 2*m+1+1 = 2*(m+1) by omega,short]
    ring

theorem card (D : ℕ) : Fintype.card (Pin D) = order D := by
  rw [Fintype.card_congr (coords D),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => span D i+1)]
  rw [show 6*D = 2*(3*D) by omega,summation]
  unfold order
  ring

theorem row_pos (h : i ≤ 6*D) (j : ℕ) : (pos D i j).row = i := min_eq_left h
theorem col_pos (h : i ≤ 6*D) (k : j ≤ span D i) : (pos D i j).col = j := by
  simp [pos,min_eq_left h,min_eq_left k]
theorem position (x : Pin D) : pos D x.row x.col = x :=
  Pin.ext (row_pos x.hr _) (col_pos x.hr x.hc)

def left (D i : ℕ) := pos D i 0
def right (D i : ℕ) := pos D i (span D i)

theorem left_row (hi : i ≤ 6*D) : (left D i).row = i := row_pos hi _
theorem left_col (D i : ℕ) : (left D i).col = 0 := by simp [left,pos]
theorem right_row (hi : i ≤ 6*D) : (right D i).row = i := row_pos hi _
theorem right_col (hi : i ≤ 6*D) : (right D i).col = span D i := col_pos hi le_rfl

def corner (D : ℕ) : Port → Pin D := ![left D 0,right D 0,right D (6*D),left D (6*D)]

def Consec (i j : ℕ) := i+1 = j ∨ j+1 = i

def SameSide (x y : Pin D) :=
  (x.col = 0 ∧ y.col = 0) ∨ (x.col = span D x.row ∧ y.col = span D y.row)

def block (D : ℕ) : SimpleGraph (Pin D) where
  Adj x y := (x.row = y.row ∧ Consec x.col y.col) ∨ (Consec x.row y.row ∧ SameSide x y)
  symm := ⟨by
    rintro x y (⟨h,e⟩|⟨h,e|e⟩)
    · exact .inl ⟨h.symm,Or.symm e⟩
    · exact .inr ⟨Or.symm h,.inl e.symm⟩
    · exact .inr ⟨Or.symm h,.inr e.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨_,e⟩|⟨e,_⟩) <;> unfold Consec at e <;> omega⟩

theorem rung (hi : i ≤ 6*D) (hj : j < span D i) :
    (block D).Adj (pos D i j) (pos D i (j+1)) := by
  left
  rw [row_pos hi,row_pos hi,col_pos hi hj.le,col_pos hi hj]
  exact ⟨rfl,Or.inl rfl⟩

theorem rail₀ (hi : i < 6*D) : (block D).Adj (left D i) (left D (i+1)) := by
  right
  rw [left_row hi.le,left_row hi]
  exact ⟨Or.inl rfl,Or.inl ⟨left_col ..,left_col ..⟩⟩

theorem rail₁ (hi : i < 6*D) : (block D).Adj (right D i) (right D (i+1)) := by
  right
  unfold SameSide
  rw [right_row hi.le,right_row hi]
  exact ⟨Or.inl rfl,Or.inr ⟨right_col hi.le,right_col hi⟩⟩

end FracDenom.Ladder
