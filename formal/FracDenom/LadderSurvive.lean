/-
At least one rail is intact after a vertex deletion. Each other
row can reach it freely. Either surviving segment of the affected
row reaches an intact row by its own rail.
-/
import FracDenom.LadderDegree
import FracDenom.ThetaSurvive

open SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned Port NoBridge Survives Ends)

variable {D i j k : ℕ} {V : Type} {G : SimpleGraph V} {t : Slots V}

theorem intact (hd : 0 < D) (z : Pin D) :
    ∃ f : ℕ → Pin D, (∀ i ≤ 6*D, f i ≠ z ∧ (f i).row = i) ∧
      ∀ i < 6*D, (block D).Adj (f i) (f (i+1)) := by
  by_cases h : z.col = 0
  · refine ⟨right D,fun i hi => ⟨fun e => ?_,right_row hi⟩,fun _ => rail₁⟩
    have hc := congrArg Pin.col e
    rw [right_col hi,h] at hc
    have := minimum D i
    omega
  · exact ⟨left D,fun i hi => ⟨fun e => h ((congrArg Pin.col e).symm.trans (left_col D i)),
      left_row hi⟩,fun _ => rail₀⟩

theorem interval_iff (Q : ℕ → Prop) (hjk : j ≤ k)
    (hs : ∀ l, j ≤ l → l < k → (Q l ↔ Q (l+1))) : Q j ↔ Q k := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (ih fun l a b => hs l a (by omega)).trans (hs k hk (by omega))

variable {z : Pin D} {P : Pin D → Prop}
    (he : ∀ x y, x ≠ z → y ≠ z → (block D).Adj x y → (P x ↔ P y))

include he in
theorem row_iff (hi : i ≤ 6*D) (hj : j ≤ k) (hk : k ≤ span D i)
    (h : i ≠ z.row ∨ k < z.col ∨ z.col < j) : P (pos D i j) ↔ P (pos D i k) := by
  have hn (l) (a : j ≤ l) (b : l ≤ k) : pos D i l ≠ z := by
    intro e
    have hr := congrArg Pin.row e
    have hc := congrArg Pin.col e
    rw [row_pos hi] at hr
    rw [col_pos hi (b.trans hk)] at hc
    omega
  exact interval_iff (fun l => P (pos D i l)) hj (fun l a b =>
    he _ _ (hn _ a b.le) (hn _ (by omega) b) (rung hi (by omega)))

include he in
theorem meet {x y : Pin D} (hx : x.row ≠ z.row) (hy : y.row = x.row) : P x ↔ P y := by
  have ha (u : Pin D) (h : u.row = x.row) : P (left D x.row) ↔ P u := by
    have h' := row_iff he u.hr (Nat.zero_le _) u.hc (Or.inl (by rw [h]; exact hx))
    rw [position] at h'
    exact (show left D u.row = left D x.row by rw [h]) ▸ h'
  exact (ha x rfl).symm.trans (ha y hy)

include he in
theorem leave (hd : 0 < D) (x : Pin D) (hx : x ≠ z) (hr : x.row = z.row) :
    ∃ y : Pin D, y.row ≠ z.row ∧ (P x ↔ P y) := by
  obtain ⟨i,hi,hc⟩ : ∃ i ≤ 6*D, Consec x.row i := by
    by_cases h : x.row = 0
    · exact ⟨1,by omega,.inl (by omega)⟩
    exact ⟨x.row-1,by have := x.hr; omega,.inr (by omega)⟩
  have hn : i ≠ z.row := by unfold Consec at hc; omega
  have go (f : ℕ → Pin D) (hf : ∀ j, j < 6*D → (block D).Adj (f j) (f (j+1)))
      (h : f x.row ≠ z) (h' : (f i).row = i) : P (f x.row) ↔ P (f i) := by
    apply he _ _ h (fun e => hn (h'.symm.trans (congrArg Pin.row e)))
    rcases hc with hc|hc
    · rw [← hc]
      exact hf _ (by omega)
    · rw [← hc]
      exact (hf _ (by have := x.hr; omega)).symm
  have hk : x.col ≠ z.col := fun h => hx (Pin.ext hr h)
  rcases lt_or_gt_of_ne hk with h|h
  · have h' := row_iff he x.hr (Nat.zero_le _) x.hc (.inr (.inl h))
    rw [position] at h'
    have hl : left D x.row ≠ z := by
      intro e
      have ha := (congrArg Pin.col e).symm.trans (left_col ..)
      omega
    exact ⟨left D i,fun e => hn ((left_row hi).symm.trans e),
      h'.symm.trans (go _ (fun _ => rail₀) hl (left_row hi))⟩
  have h' := row_iff he x.hr x.hc le_rfl (.inr (.inr h))
  rw [position] at h'
  have hl : right D x.row ≠ z := by
    intro e
    have ha := (congrArg Pin.col e).symm.trans (right_col x.hr)
    have := x.hc
    omega
  exact ⟨right D i,fun e => hn ((right_row hi).symm.trans e),
    h'.trans (go _ (fun _ => rail₁) hl (right_row hi))⟩

theorem block_survives (hd : 0 < D) : Survives (block D) := by
  intro z P he
  obtain ⟨f,hf,ha⟩ := intact hd z
  have clear (x : Pin D) (hx : x.row ≠ z.row) : P x ↔ P (f 0) := by
    have h := meet he (y := f x.row) hx (hf _ x.hr).2
    refine h.trans (interval_iff (fun i => P (f i)) (Nat.zero_le x.row) ?_).symm
    intro i _ hi
    have h₁ : i < 6*D := hi.trans_le x.hr
    exact he _ _ (hf _ h₁.le).1 (hf _ h₁).1 (ha i h₁)
  have all (x : Pin D) (hx : x ≠ z) : P x ↔ P (f 0) := by
    by_cases hr : x.row = z.row
    · obtain ⟨y,hy,h⟩ := leave he hd x hx hr
      exact h.trans (clear y hy)
    · exact clear x hr
  exact fun x y hx hy => (all x hx).trans (all y hy).symm

end FracDenom.Ladder
