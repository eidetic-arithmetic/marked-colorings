/-
At two residual layers every pair of zero values needs its own free name.
-/
import FracDenom.MajorityLayers

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

theorem Cover.stock_pos (p : Cover 2 P Q R M F) (hx : x ∈ emptyAt P) (hy : y ∈ emptyAt Q) :
    1 ≤ (stock M F x y).card := by
  have := p.pair x y
  rwa [at_zero.mp hx,at_zero.mp hy,add_zero,zero_add] at this

theorem Cover.zero_pair (p : Cover 2 P Q R M F) :
    (emptyAt P).card * (emptyAt Q).card ≤ M.card := by
  refine le_trans ?_ (stock_bound p.free (emptyAt P) (emptyAt Q))
  simpa only [sum_const,smul_eq_mul,mul_one] using
    sum_le_sum (s := emptyAt P) (fun i hi =>
      sum_le_sum (s := emptyAt Q) (fun j hj => p.stock_pos hi hj))

theorem Cover.zeros (p : Cover 2 P Q R M F) :
    M.card + 2 ≤ (emptyAt P).card + (emptyAt Q).card + (emptyAt R).card := by
  have := zero_count P
  have := zero_count Q
  have := zero_count R
  have := p.total
  omega

theorem Cover.zeros_eq (p : Cover 2 P Q R M F)
    (he : M.card + 2 = (emptyAt P).card + (emptyAt Q).card + (emptyAt R).card) :
    Fintype.card I = (emptyAt P).card + mass P := by
  have := zero_count P
  have := zero_count Q
  have := zero_count R
  have := p.total
  omega

theorem at_most_one (he : Fintype.card I = (emptyAt P).card + mass P) (x : I) :
    P x ≤ 1 := by
  let g (i) := (if P i = 0 then 1 else 0) + P i
  have h (i) : 1 ≤ g i := by unfold g; split <;> omega
  have hs : ∑ i, g i = ∑ _i : I, (1 : ℕ) := by
    simp only [g,sum_add_distrib,← card_filter,sum_const,card_univ,smul_eq_mul,mul_one]
    exact he.symm
  by_contra! hx
  have hk : ∑ _i : I, (1 : ℕ) < ∑ i, g i :=
    sum_lt_sum (fun i _ => h i) ⟨x,mem_univ _,by unfold g; omega⟩
  exact hk.ne hs.symm

end FracDenom.Majority
