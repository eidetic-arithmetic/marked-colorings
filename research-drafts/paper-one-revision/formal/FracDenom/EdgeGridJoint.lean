/-
The joint inequality for the zero letters and the zero rows in two layers.
-/
import FracDenom.EdgeGridCrew

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

omit [Fintype V] in
theorem Free.combined {U : I → Finset (Finset V)} (p : Free U) (Z : Finset V) (Y : Finset I) :
    (∑ r ∈ Y, (active U Z r).card) + (fixedPairs U Z).card ≤ 3 := by
  by_cases h : ∃ r ∈ Y, (active U Z r).Nonempty
  · obtain ⟨r,hr,w⟩ := h
    rw [sum_eq_single_of_mem r hr]
    · exact p.three Z r
    intro s _ n
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun u =>
      n (p.active_unique u w))
  push Not at h
  rw [sum_eq_zero (fun r hr => card_eq_zero.mpr (h r hr)),
    zero_add]
  exact p.fixedPairs_le Z

theorem Cover.activities (p : Cover 2 P R M T) :
    (zeros R).card * (zeros P).card ≤ ∑ o ∈ M, ∑ r ∈ zeros R, (active (T o) (zeros P) r).card := by
  have g (r) (hr : r ∈ zeros R) : (zeros P).card ≤ ∑ o ∈ M, (active (T o) (zeros P) r).card :=
    ((card_le_card (p.every hr)).trans (card_biUnion_le ..)).trans
      (sum_le_sum_of_subset (filter_subset ..))
  have h := sum_le_sum g
  rw [sum_const,smul_eq_mul,sum_comm] at h
  exact h

theorem Cover.fixed_count (p : Cover 2 P R M T) :
    (pairs (zeros P)).card ≤ ∑ o ∈ M, (fixedPairs (T o) (zeros P)).card := by
  have hs : pairs (zeros P) ⊆ M.biUnion (fun o => fixedPairs (T o) (zeros P)) := by
    intro e he
    have := p.zero_pair he
    obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (stock M T e).card by omega)
    obtain ⟨w,k⟩ := mem_filter.mp ho
    exact mem_biUnion.mpr ⟨o,w,mem_filter.mpr ⟨he,k⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le ..)

theorem Cover.joint (p : Cover 2 P R M T) :
    (zeros R).card*(zeros P).card + (pairs (zeros P)).card ≤ M.card*3 := by
  have g := sum_le_sum (s:=M) fun o ho => (p.free o ho).combined (zeros P) (zeros R)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at g
  exact (Nat.add_le_add p.activities p.fixed_count).trans g

theorem two_numbers {z w m n : ℕ} (hz : 2 ≤ z) (hw : 0 < w) (hn : 2*n = z*(z-1))
    (a : m+2 ≤ w+z) (b : w ≤ m) (c : 3 ≤ z → w*2 ≤ m) (d : w*z+n ≤ m*3) :
    (z = 2 ∧ m = w) ∨ (z = 3 ∧ w = 1 ∧ m = 2) := by
  by_cases y : z = 2
  · exact .inl ⟨y,by omega⟩
  have h : 3 ≤ z := by omega
  have t : 2*n+z = z*z := by
    rw [hn,← mul_add_one,Nat.sub_add_cancel (show 1 ≤ z by omega)]
  have v : z = 3 := by
    by_contra! r
    have k : 4 ≤ z := by omega
    have u := Nat.mul_le_mul (show 1 ≤ w by omega) (show 1 ≤ z-3 by omega)
    have i : w*(z-3)+w*3 = w*z := by rw [← mul_add,Nat.sub_add_cancel h]
    nlinarith [Nat.mul_le_mul k (show 1 ≤ z-3 by omega)]
  subst z
  have := c h
  omega

theorem Cover.two_sizes (p : Cover 2 P R M T) :
    ((zeros P).card = 2 ∧ M.card = (zeros R).card) ∨
    ((zeros P).card = 3 ∧ (zeros R).card = 1 ∧ M.card = 2) :=
  two_numbers p.lower.2.1 p.y_pos (pairs_card _) p.cost_two.2 p.lower.1 p.lower.2.2 p.joint

theorem Cover.binary (p : Cover 2 P R M T) : (∀ b, P b ≤ 1) ∧ (∀ r, R r ≤ 1) := by
  have h := zeros_le P
  rw [p.double] at h
  have g := zeros_le R
  have := p.total
  have := p.two_sizes
  refine ⟨zeros_eq ?_,zeros_eq ?_⟩
  · rw [p.double]
    omega
  omega

end FracDenom.EdgeGrid
