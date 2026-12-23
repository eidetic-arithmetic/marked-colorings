/-
The last pair has a joined vertex. One extra edge constrains
the final overlap. This closes the chain in either setting.
-/
import FracDenom.HalfChain

open Finset
namespace FracDenom.Halves
open Excess

variable {Ω : Type} [DecidableEq Ω] {k d a e t : ℕ} {w : Bool}

def solution (Ω : Type) [DecidableEq Ω] (k d t : ℕ) (w : Bool) :=
  ∃ A B Z : State Ω k, chain d t A B ∧ strong d A Z ∧ (w = true → apart Z B)

theorem required (hk : k = 3*a+e) (hd : d = 2*a+e) (h : solution Ω k d t true) :
    a+5*e ≤ 2^t*(6*e) := by
  obtain ⟨A,B,Z,hc,hz,hb⟩ := h
  have ht := room A Z (X := B.val) ((sym _ _ (hb rfl)))
  change meet A B + meet A Z ≤ k at ht
  unfold strong at hz
  have h₁ := propagate hk hd A B hc
  have h₂ := Nat.mul_le_mul_left (2^t) (show meet A B+5*e ≤ 6*e+a by omega)
  rw [Nat.mul_add _ (6*e)] at h₂
  omega

theorem loose {A B : State Ω k} (h : apart A B) (hd : k ≤ d) :
    chain d t A A := by
  induction t with
  | zero => rw [chain]; unfold strong; omega
  | succ t ih =>
    rw [chain]
    refine ⟨A,A,ih,B,B,?_,?_,?_,?_,h,h,h,?_,?_,?_⟩ <;>
      simp only [near,strong] <;> omega

variable [Fintype Ω]

theorem possible (hn : Fintype.card Ω = 2*k+d) (hk : k = 3*a+e) (hd : d = 2*a+e)
    (hw : w = true → a+5*e ≤ 2^t*(6*e)) : solution Ω k d t w := by
  cases w with
  | false =>
    obtain ⟨A,B,h⟩ := can_meet (show 2*k ≤ Fintype.card Ω by omega) (show a+a ≤ k by omega)
    refine ⟨A,B,B,grow hn hk hd A B h le_rfl
      (Nat.le_mul_of_pos_left _ (by positivity)),?_,by simp⟩
    unfold strong; omega
  | true =>
    have hx : a+5*e ≤ 2^t*(min a e + 5*e) := by
      rcases le_total a e with h|h
      · rw [min_eq_left h]; exact Nat.le_mul_of_pos_left _ (by positivity)
      rw [min_eq_right h,show e+5*e = 6*e by omega]
      exact hw rfl
    obtain ⟨A,B,h⟩ := can_meet (show 2*k ≤ Fintype.card Ω by omega) (show a+min a e ≤ k by omega)
    have hr := card_sdiff_add_card_inter A.val B.val
    rw [A.property] at hr
    change (A.val \ B.val).card + meet A B = k at hr
    obtain ⟨Z,hZ,hz⟩ := on_exterior A (U := B.val) (by rw [B.property]; omega)
      (show 2*a ≤ (A.val \ B.val).card by omega)
    exact ⟨A,B,Z,grow hn hk hd A B h (min_le_left ..) hx,by unfold strong; omega,
      fun _ => hZ.symm⟩

theorem generous (hn : Fintype.card Ω = 2*k+d) (hd : k ≤ d) :
    solution Ω k d t w := by
  obtain ⟨A,_,_⟩ := can_meet (show 2*k ≤ Fintype.card Ω by omega) (Nat.zero_le k)
  obtain ⟨Z,hz⟩ := total hn A
  exact ⟨A,A,Z,loose hz hd,by unfold strong; omega,fun _ => sym _ _ hz⟩

end FracDenom.Halves
