/-
Every frame on a palette at one excess incidence has one short letter and all others full.
-/
import FracDenom.OrbitListen

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

theorem size_inj (p : Band) : Function.Injective (size p) := by
  intro a b e
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p.q)
    (Nat.add_left_cancel e)

def uses (H : Site p → Finset Ω) (o : Ω) := (univ.filter (fun i => o ∈ H i)).card

theorem census (hp : 2 ≤ p.h) (H : Site p → Finset Ω) (he : ∀ i, (H i).card = fold p b)
    (hd : ∀ ⦃i j⦄, Neighbors i j → Disjoint (H i) (H j)) (hn : Fintype.card Ω = size p b) :
    ∃ u : Ω, ∀ o, uses H o = if o = u then p.h-1 else p.h := by
  have hu (o) : uses H o ≤ p.h := by
    refine Clear.bound ?_ (by omega)
    intro i j hv hi hm
    exact Finset.disjoint_left.mp (hd hv) (mem_filter.mp hi).2 (mem_filter.mp hm).2
  have hm : ∑ o, uses H o = p.q*fold p b := by
    simp only [uses,card_filter]
    rw [sum_comm]
    simp_rw [← card_filter,filter_mem_eq_inter,univ_inter,he]
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  have hs : ∑ o : Ω, (p.h - uses H o) = 1 := by
    rw [sum_tsub_distrib univ (fun o _ => hu o),sum_const,card_univ,hn,smul_eq_mul,hm,
      mul_comm (size p b),excess p]; omega
  have hl : ∃ o, 0 < p.h - uses H o := by
    by_contra! hv
    have he : ∑ o : Ω, (p.h - uses H o) = 0 :=
      sum_eq_zero (fun o _ => Nat.eq_zero_of_le_zero (hv o))
    omega
  obtain ⟨u,hv⟩ := hl
  have hh := single_le_sum (f := fun o => p.h - uses H o)
    (fun _ _ => Nat.zero_le _) (mem_univ u)
  refine ⟨u,fun o => ?_⟩
  split_ifs with e
  · subst o; omega
  have ht := sum_le_sum_of_subset (f := fun o => p.h - uses H o)
    (subset_univ ({o,u} : Finset Ω))
  rw [sum_pair e] at ht
  have := hu o
  omega

omit [Fintype Ω] in
theorem rare_rule {H : Site p → Finset Ω} {u : Ω} (hp : 2 ≤ p.h)
    (hv : ∀ o, uses H o = if o = u then p.h-1 else p.h) (o : Ω) :
    uses H o = p.h-1 ↔ o = u := by
  rw [hv]
  split <;> simp_all
  omega

end FracDenom.Orbit
