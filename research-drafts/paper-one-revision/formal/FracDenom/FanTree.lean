/-
The subtraction tree. A pair reaching the diagonal is
charged at its current scale. Large weights end a branch.
-/
import FracDenom.FanBranch

open Finset
namespace FracDenom.Fan

variable {T : Finset Pair} {N d : ℕ} {p : Pair}

theorem Within.diagonal (h : Within T N p) (a : 0 < p.1) (d : ℕ) :
    Test (amount (span (diag T))) (1+unit d * #(diag T)+402*fee N d (total p)) := by
  have k (u) (e : u ∈ diag T) : 0 < u.1 ∧ u.1 = u.2 ∧ u.1 ≤ N/total p := by
    obtain ⟨t,b⟩ := mem_filter.mp e
    obtain ⟨i,_,g⟩ := h u t
    refine ⟨i,b,?_⟩
    rw [Nat.le_div_iff_mul_le (by unfold total; omega : 0 < total p),mul_comm,
      total,add_mul]
    rwa [← b] at g
  have u : (diag T).image Prod.fst ⊆ Icc 1 (N/total p) := by
    intro i e
    obtain ⟨v,t,rfl⟩ := mem_image.mp e
    exact mem_Icc.mpr ⟨(k v t).1,(k v t).2.2⟩
  have i : Set.InjOn Prod.fst (diag T : Set Pair) := by
    intro v b w c e
    exact Prod.ext e ((k v b).2.1.symm.trans (e.trans (k w c).2.1))
  have c := card_le_card u
  rw [card_image_of_injOn i,Nat.card_Icc,Nat.add_sub_cancel] at c
  exact cheap c (fun v e => ⟨(k v e).2.2, (k v e).2.1 ▸ (k v e).2.2⟩) d

theorem Within.stop (h : Within T N p) (a : 0 < p.1) (b : 0 < p.2)
    (e : p ∉ active N d) : Test (amount (span T)) (1+unit d * #T) := by
  apply group
  intro u t
  obtain ⟨i,j,g⟩ := h _ t
  have f : p.1+p.2 ≤ N :=
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ i) (Nat.le_mul_of_pos_right _ j)).trans g
  have k : N/2^d < p.1 ∧ N/2^d < p.2 := by rw [active_iff] at e; omega
  have small {s x : ℕ} (q : 0 < s) (v : N/2^d < s) (z : s*x ≤ N) : x ≤ 2^d := by
    by_contra! w
    exact v.not_ge ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      ((Nat.mul_le_mul_left _ w.le).trans z))
  rw [pow_succ']
  have := small a k.1 (x := u.1) (by omega)
  have := small b k.2 (x := u.2) (by omega)
  omega

theorem build_tree (N d : ℕ) (T : Finset Pair) (p : Pair) (a : 0 < p.1) (b : 0 < p.2)
    (h : Within T N p) : Test (amount (span T)) (1+unit d * #T+score N d p) := by
  by_cases e : p ∈ active N d
  · have x := build_tree N d (L T) (west p) (show 0 < p.1+p.2 by omega) b h.west
    have y := build_tree N d (R T) (east p) a (show 0 < p.1+p.2 by omega) h.east
    have j := ((h.diagonal a d).join x.left).join y.right
    rw [split_span T,score_eq e]
    have u := Nat.mul_le_mul_left (unit d) (branch_size T)
    rw [mul_add,mul_add] at u
    exact j.grow (by omega)
  rw [score_zero e,add_zero]
  exact h.stop a b e
termination_by N+1-total p
decreasing_by
  all_goals
    obtain ⟨_,_,c,_⟩ := active_iff.mp e
    simp only [total,west,east]
    omega

end FracDenom.Fan
