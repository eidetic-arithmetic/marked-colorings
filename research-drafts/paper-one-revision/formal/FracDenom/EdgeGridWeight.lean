/-
Counting a whole column with weight equal to the residual degree.
-/
import FracDenom.EdgeGridGain

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

noncomputable def stock (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (e : Finset V) :=
  M.filter (fun o => Fixed (T o) e)

noncomputable def load (P : V → ℕ) (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (e : Finset V) :=
  (∑ b ∈ e, P b) + (stock M T e).card

theorem Free.weight {U : I → Finset (Finset V)} (p : Free U) (e : Finset V) (r : I) :
    rate V * (occ U e).card + (away U e r).card ≤ rate V +
      (if Fixed U e then (Fintype.card I-1)*rate V else 0) + gain U e r := by
  by_cases h : Fixed U e
  · obtain ⟨s,n,k⟩ := h.other r
    have l : (occ U e).card ≤ Fintype.card I := card_le_univ _
    have q : 1 ≤ Fintype.card I := by unfold Fixed at h; omega
    have a := Nat.mul_le_mul_left (rate V) l
    have b : rate V + (Fintype.card I-1)*rate V = rate V * Fintype.card I := by
      rw [add_comm,← add_one_mul,Nat.sub_add_cancel q,mul_comm]
    simp only [p.none k n.symm,card_empty,add_zero,h,↓reduceIte,b]
    omega
  simp only [h,↓reduceIte,add_zero,gain]
  unfold Fixed at h
  have l := Nat.mul_le_mul_left (rate V) (show (occ U e).card ≤ 1 by omega)
  rw [mul_one] at l
  by_cases z : e ∈ U r
  · simp only [z,↓reduceIte,Nat.sub_zero]
    omega
  simp only [z,↓reduceIte]
  by_cases y : (occ U e).Nonempty
  · obtain ⟨s,hs⟩ := y
    have j := (mem_filter.mp hs).2
    have n : r ≠ s := by rintro rfl; contradiction
    rw [p.none j n,card_empty]
    omega
  rw [not_nonempty_iff_eq_empty.mp y,card_empty,mul_zero]
  omega

omit [Fintype V] in
theorem hits_column (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (e : Finset V) :
    ∑ r, (hits M T r e).card = ∑ o ∈ M, (occ (T o) e).card := by
  simp only [hits,occ,card_filter]
  rw [sum_comm]

theorem Cover.column (p : Cover h P R M T) (k : e.card = 2) :
    Fintype.card I*h ≤ Fintype.card I*(∑ b ∈ e, P b) + (∑ r, R r) +
      ∑ o ∈ M, (occ (T o) e).card := by
  have g := sum_le_sum (s:=univ) fun r _ => p.cell r e k
  rwa [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_univ,hits_column] at g

theorem Cover.weight (p : Cover h P R M T) (e : Finset V) (r : I) :
    rate V*(∑ o ∈ M, (occ (T o) e).card) + (∑ o ∈ M, (away (T o) e r).card) ≤
      M.card*rate V + (stock M T e).card*((Fintype.card I-1)*rate V) +
        ∑ o ∈ M, gain (T o) e r := by
  have g := sum_le_sum (s:=M) fun o ho => (p.free o ho).weight e r
  rwa [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at g

end FracDenom.EdgeGrid
