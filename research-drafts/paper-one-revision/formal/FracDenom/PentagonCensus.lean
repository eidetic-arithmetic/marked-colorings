/-
Every alphabet at the one-incidence bound has one singleton
and all other letters occur twice on every frame.
-/
import FracDenom.PentagonTransport

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} {D : I → ℕ} {k l : I} {i j : Site}
variable {R S : Series D} {A : Tuples D → Prop} {x : I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

def uses (H : Site → Finset Ω) (o : Ω) := (univ.filter (fun i => o ∈ H i)).card

theorem census (H : Site → Finset Ω) (he : ∀ i, (H i).card = fold b)
    (hd : ∀ i, Disjoint (H i) (H (i+2))) (hn : Fintype.card Ω = size b) :
    ∃ u : Ω, ∀ o, uses H o = if o = u then 1 else 2 := by
  have hu (o) : uses H o ≤ 2 := by
    have hh : ∀ S : Finset Site, (∀ i ∈ S, i+2 ∉ S) → S.card ≤ 2 := by decide +kernel
    refine hh _ ?_
    intro i hi hm
    exact Finset.disjoint_left.mp (hd i) (mem_filter.mp hi).2 (mem_filter.mp hm).2
  have hm : ∑ o, uses H o = 5*fold b := by
    simp only [uses,card_filter]
    rw [sum_comm]
    simp_rw [← card_filter,filter_mem_eq_inter,univ_inter,he]
    rw [sum_const,card_univ,show Fintype.card Site = 5 by decide,smul_eq_mul]
  have hs : ∑ o : Ω, (2 - uses H o) = 1 := by
    rw [sum_tsub_distrib univ (fun o _ => hu o),sum_const,card_univ,hn,smul_eq_mul,hm]
    unfold size fold; omega
  have hl : ∃ o, 0 < 2 - uses H o := by
    by_contra! hv
    have he : ∑ o : Ω, (2 - uses H o) = 0 :=
      sum_eq_zero (fun o _ => Nat.eq_zero_of_le_zero (hv o))
    omega
  obtain ⟨u,h⟩ := hl
  have hh := single_le_sum (f := fun o => 2 - uses H o)
    (fun _ _ => Nat.zero_le _) (mem_univ u)
  refine ⟨u,fun o => ?_⟩
  split_ifs with e
  · subst o; omega
  have he := sum_le_sum_of_subset (f := fun o => 2 - uses H o)
    (subset_univ ({o,u} : Finset Ω))
  rw [sum_pair e] at he
  have := hu o
  omega

omit [Fintype Ω] in
theorem singleton_rule {H : Site → Finset Ω} {u : Ω}
    (h : ∀ o, uses H o = if o = u then 1 else 2) (o : Ω) :
    uses H o = 1 ↔ o = u := by simp [h]

end FracDenom.Pentagon
