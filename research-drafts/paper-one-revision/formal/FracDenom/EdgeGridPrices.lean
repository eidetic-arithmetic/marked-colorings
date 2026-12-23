/-
Budgets from the full array, one row, and one letter star.
-/
import FracDenom.EdgeGridBudgets

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem Cover.free_bound (p : Cover h P R M T) : M.card ≤ Fintype.card I := by
  have g := p.grid univ univ
  have k := sum_le_sum (s:=M) fun o ho => (p.free o ho).full p.double p.size
  rw [sum_const,smul_eq_mul] at k
  rw [card_univ,card_univ,p.all_pairs,p.double] at g
  have u : (∑ o ∈ M, rows (box (T o) univ) univ) = ∑ o ∈ M, rows (T o) univ :=
    sum_congr rfl fun o ho => by rw [(p.free o ho).whole]
  rw [u] at g
  exact free_budget p.size p.total (g.trans (Nat.add_le_add_left k _))

theorem Cover.row_bound (p : Cover h P R M T) : ∑ r, R r ≤ 2*Fintype.card I-3 := by
  obtain ⟨r,q⟩ := p.zr
  have g := p.subrow r univ
  rw [q,mul_zero,add_zero,p.all_pairs,card_univ,p.double] at g
  have b : 2 ≤ (univ : Finset V).card := by rw [card_univ]; have := p.alphabet; omega
  have k := sum_le_sum (s:=M) fun o ho => (p.free o ho).row_bound b r
  rw [sum_const,smul_eq_mul,card_univ,p.double,← mul_assoc] at k
  exact row_budget p.size p.total p.free_bound (g.trans (Nat.add_le_add_left k _))

omit [Fintype I] in
theorem star_sum (q : P b = 0) :
    (∑ e ∈ star univ b, ∑ v ∈ e, P v) = ∑ v, P v := by
  rw [star_image (mem_univ b),sum_image (fun _ _ _ _ => same_end.mp)]
  conv => rhs; rw [← add_sum_erase _ _ (mem_univ b),q,zero_add]
  apply sum_congr rfl
  intro x hx
  rw [sum_pair (mem_erase.mp hx).1.symm,q,zero_add]

theorem Cover.through (p : Cover h P R M T) (q : P b = 0) (r : I) :
    (2*Fintype.card I-1)*h ≤ (∑ v, P v) + (2*Fintype.card I-1)*R r +
      ∑ o ∈ M, (atPoint (T o) b r).card := by
  have g := p.slice (A:=star univ b) r (filter_subset ..)
  rw [star_sum q,star_card (mem_univ _),card_univ,p.double] at g
  have e : (∑ o ∈ M, (T o r ∩ star univ b).card) =
      ∑ o ∈ M, (atPoint (T o) b r).card :=
    sum_congr rfl fun o ho => by rw [(p.free o ho).at_eq]
  rwa [e] at g

theorem Cover.star_bound (p : Cover h P R M T) :
    Fintype.card I*h+2 ≤ Fintype.card I + (∑ r, R r) + 3*M.card := by
  obtain ⟨b,q⟩ := p.zp
  have g := sum_le_sum (s:=univ) fun r _ => p.through q r
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_univ,← mul_sum,sum_comm (s:=univ) (t:=M)] at g
  have k := sum_le_sum (s:=M) fun o ho => (p.free o ho).total_degree b
  rw [sum_const,smul_eq_mul,p.double,show 2*Fintype.card I-1+2*(Fintype.card I-1) =
    4*Fintype.card I-3 by have := p.size; omega] at k
  exact star_budget p.size p.total (g.trans (Nat.add_le_add_left k _))

end FracDenom.EdgeGrid
