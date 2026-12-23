/-
The integral dilation test and exact projection to one more overlap.
-/
import FracDenom.TwoSigned

open Finset SimpleGraph
namespace FracDenom.Two

variable {V Ω U : Type} [Fintype Ω] [DecidableEq Ω] [Fintype U] [DecidableEq U]
    {n q : ℕ} {a : V → ℕ} {T T' : Tests V} {L : Lengths V} {G : SimpleGraph V}
    {i j : V} {b : Bool} {w : ℕ}

theorem Route.scale (p : Route n a T i j b w)
    (hh : ∀ ⦃i j b w⦄, T i j b w → T' i j b (q*w)) :
    Route (q*n) (fun i => q*a i) T' i j b (q*w) := by
  induction p with
  | stay => rw [Nat.mul_zero]; exact .stay _
  | small => rw [Nat.mul_add]; exact .small _ _
  | large => rw [Nat.mul_sub,Nat.mul_add,mul_left_comm q 2]; exact .large _ _
  | gap => rw [Nat.mul_sub,Nat.mul_add]; exact .gap _ _
  | test h => exact .test (hh h)
  | flip _ h => exact h.flip
  | join _ _ h k => rw [Nat.mul_add]; exact h.join k

theorem Consistent.descend (hq : 0 < q) (hc : Consistent (q*n) (fun i => q*a i) T')
    (hh : ∀ ⦃i j b w⦄, T i j b w → T' i j b (q*w)) :
    Consistent n a T := by
  intro i w p
  exact Nat.le_of_mul_le_mul_left (hc (p.scale hh)) hq

theorem saturation (hn : Fintype.card Ω = n) (hq : 0 < q) (hm : Fintype.card U = q*n)
    (hr : ∀ i, a i ≤ n) (hp : Parity n a T)
    (hG : TreewidthLE G 2) (ht : Supported T G)
    (hh : ∀ ⦃i j b w⦄, T i j b w → T' i j b (q*w))
    {X : V → Finset U} (hX : Solves (q*n) (fun i => q*a i) T' X) :
    ∃ Y : V → Finset Ω, Solves n a T Y :=
  (feasible hn hr hp hG ht).mpr (Consistent.descend hq (hX.consistent hm) hh)

omit [Fintype Ω] in
theorem zero {A B : Finset Ω} (h : dist A B = 0) : A = B := by
  obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp h
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₁))
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₂))

theorem Feasible.pair {a b d : ℕ} (f : Feasible n a b d) (hn : Fintype.card Ω = n) :
    ∃ A B : Finset Ω, A.card = a ∧ B.card = b ∧ dist A B = d := by
  have le := f.le
  have hl := f.space
  have hr := f.left
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show a ≤ (univ : Finset Ω).card by
    rw [card_univ,hn]; omega)
  obtain ⟨B,hb,hd,_⟩ := regions A A ha ha rfl hn f f
    (by simp) (by simp) (by simp) (by rw [self]; omega)
  exact ⟨A,B,ha,hb,hd⟩

theorem project (hn : Fintype.card Ω = n) (hr : ∀ i, a i ≤ n) (hp : Parity n a T)
    (hG : TreewidthLE (G ⊔ edge i j) 2) (ht : Supported T G) (z : ℕ) :
    (∃ Y : V → Finset Ω, Solves n a T Y ∧ (Y i ∩ Y j).card = z) ↔
      Consistent n a T ∧ a i+a j ≤ shortest n a T i j false + 2*z ∧
        n+2*z ≤ a i+a j + shortest n a T i j true := by
  classical
  constructor
  · rintro ⟨Y,hy,he⟩
    have ha := distance (Y i) (Y j)
    rw [he,hy.size,hy.size] at ha
    obtain ⟨h₁,h₂⟩ := (hy.on hn {i,j}).compare i (by simp) j (by simp)
    exact ⟨hy.consistent hn,by omega⟩
  · rintro ⟨hc,h₁,h₂⟩
    have h := closed hr hp hc
    have hb := h.bound i j
    have hv := hb.low.le
    have he := h.gap i j
    have hf := h.gap j i
    rw [h.swap j i] at hf
    let d := a i+a j-2*z
    have hd : d+2*z = a i+a j := by unfold d; omega
    have fd := hb.inside (x := d) (by omega) (by omega) (by omega)
    obtain ⟨A,B,hA,hB,hD⟩ := fd.pair hn
    have hh : Allows n (shortest n a T) i j (dist A B) := ⟨by omega,by omega⟩
    have eq : i = j → A = B := by
      rintro rfl
      have ht := (Route.stay (n := n) (T := T) (a := a) i).bound
      exact zero (by omega)
    obtain ⟨Y,hy,hi,hj⟩ := h.prescribe hn hG ht
      (fun _ _ _ _ t => (Route.test t).bound) hA hB hh eq
    have hz := distance A B
    exact ⟨Y,hy,by rw [hi,hj]; omega⟩

end FracDenom.Two
