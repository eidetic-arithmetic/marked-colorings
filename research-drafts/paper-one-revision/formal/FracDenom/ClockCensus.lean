/-
Every frame on a palette at one excess incidence has one short letter and all others full.
-/
import FracDenom.ClockTransport

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}
variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}
variable {x : Option I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

theorem excess (hp : 0 < h) (a : ℕ) : h*size h a = period h*fold h a + 1 := by
  rw [width,period,fold]
  have ht : h-1+1=h := by omega
  linear_combination -ht

theorem size_inj (h : ℕ) : Function.Injective (size h) := by
  intro a b e
  exact Nat.eq_of_mul_eq_mul_left (show 0 < period h by unfold period; omega)
    (Nat.add_left_cancel e)

def uses (H : Site h → Finset Ω) (o : Ω) := (univ.filter (fun i => o ∈ H i)).card

theorem census (hp : 3 ≤ h) (H : Site h → Finset Ω) (he : ∀ i, (H i).card = fold h b)
    (hd : ∀ i, Disjoint (H i) (H (i+h))) (hn : Fintype.card Ω = size h b) :
    ∃ u : Ω, ∀ o, uses H o = if o = u then h-1 else h := by
  have hu (o) : uses H o ≤ h := by
    refine Clear.bound ?_ (by omega)
    intro i hi hm
    exact Finset.disjoint_left.mp (hd i) (mem_filter.mp hi).2 (mem_filter.mp hm).2
  have hm : ∑ o, uses H o = period h*fold h b := by
    simp only [uses,card_filter]
    rw [sum_comm]
    simp_rw [← card_filter,filter_mem_eq_inter,univ_inter,he]
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  have hs : ∑ o : Ω, (h - uses H o) = 1 := by
    rw [sum_tsub_distrib univ (fun o _ => hu o),sum_const,card_univ,hn,smul_eq_mul,hm,
      mul_comm (size h b),excess (by omega)]; omega
  have hl : ∃ o, 0 < h - uses H o := by
    by_contra! hv
    have he : ∑ o : Ω, (h - uses H o) = 0 :=
      sum_eq_zero (fun o _ => Nat.eq_zero_of_le_zero (hv o))
    omega
  obtain ⟨u,hv⟩ := hl
  have hh := single_le_sum (f := fun o => h - uses H o)
    (fun _ _ => Nat.zero_le _) (mem_univ u)
  refine ⟨u,fun o => ?_⟩
  split_ifs with e
  · subst o; omega
  have ht := sum_le_sum_of_subset (f := fun o => h - uses H o)
    (subset_univ ({o,u} : Finset Ω))
  rw [sum_pair e] at ht
  have := hu o
  omega

omit [Fintype Ω] in
theorem rare_rule {H : Site h → Finset Ω} {u : Ω} (hp : 3 ≤ h)
    (hv : ∀ o, uses H o = if o = u then h-1 else h) (o : Ω) :
    uses H o = h-1 ↔ o = u := by
  rw [hv]
  split <;> simp_all
  omega

end FracDenom.OddPal
