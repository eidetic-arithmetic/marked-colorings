/-
Every edge has all but at most one layer supplied by stars and repeated names.
-/
import FracDenom.EdgeGridCross

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

omit [Fintype V] [Fintype I] in
theorem all_max {f : Ω → ℕ} {n : ℕ} (a : ∀ o ∈ M, f o ≤ n)
    (b : M.card*n ≤ ∑ o ∈ M, f o) : ∀ o ∈ M, f o = n := by
  apply (sum_eq_sum_iff_of_le a).mp
  exact le_antisymm (sum_le_sum a) (by simpa only [sum_const,smul_eq_mul])

theorem Cover.other_row (p : Cover h P R M T) (r : I) : ∃ s, s ≠ r ∧ R s ≤ 1 := by
  by_contra! z
  have g := sum_le_sum (s:=univ.erase r) fun s hs => show 2 ≤ R s from z s (mem_erase.mp hs).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ r),card_univ] at g
  have j := g.trans (sum_le_sum_of_subset (erase_subset r univ))
  have := p.row_bound
  have := p.size
  omega

theorem Cover.rate_pos (p : Cover h P R M T) : 3 ≤ rate V := by
  rw [p.rate_eq]
  have := p.size
  omega

theorem Cover.floor (p : Cover h P R M T) (k : e.card = 2) :
    h ≤ load P M T e+1 := by
  by_contra! l
  obtain ⟨r,z⟩ := p.zr
  obtain ⟨s,n,g⟩ := p.other_row r
  have j := p.weighted_cross k z (w:=1) (by omega)
  have d := p.size
  rw [mul_one,add_comm,← mul_add_one,Nat.sub_add_cancel (show 1 ≤ Fintype.card I by omega),
    mul_comm] at j
  have q := all_max (f:=fun o => gain (T o) e r)
    (fun o ho => (p.free o ho).gain_le p.alphabet k r)
    ((Nat.mul_le_mul_right _ p.free_bound).trans j)
  have hs : hits M T s e = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro o ho
    obtain ⟨u,v⟩ := mem_filter.mp ho
    have := q o u
    rw [(p.free o u).no_gain v n.symm] at this
    have := p.rate_pos
    omega
  have := p.cell s e k
  rw [hs,card_empty] at this
  unfold load at l
  omega

theorem Cover.tight_count (p : Cover h P R M T) (k : e.card = 2) (z : R r = 0)
    (g : load P M T e+1 ≤ h) : rate V ≤ ∑ o ∈ M, gain (T o) e r := by
  simpa using p.weighted_cross k z (w:=0) (by omega)

end FracDenom.EdgeGrid
