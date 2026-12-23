/-
Charge a constant and the extra diagonal digits at each
active weight pair. Summing the recurrence cancels every
child at most once. The root has no incoming term.
-/
import FracDenom.FanArea

open Finset
namespace FracDenom.Fan

def west (p : Pair) : Pair := (p.1+p.2,p.2)
def east (p : Pair) : Pair := (p.1,p.1+p.2)
def root : Pair := (1,1)

def score (N d : ℕ) (p : Pair) : ℕ :=
  if _h : p ∈ active N d then
    5200 + 402*fee N d (total p) + score N d (west p) + score N d (east p)
  else 0
termination_by N+1-total p
decreasing_by
  all_goals
    obtain ⟨a,b,c,_⟩ := active_iff.mp _h
    simp only [total,west,east]
    omega

variable {N d : ℕ} {p : Pair}

theorem score_zero (h : p ∉ active N d) : score N d p = 0 := by
  rw [score,dite_eq_right h]

theorem score_eq (h : p ∈ active N d) :
    score N d p = 5200 + 402*fee N d (total p) + score N d (west p) +
      score N d (east p) := by
  rw [score,dite_eq_left h]

theorem children (N d : ℕ) :
    score N d root + (∑ p ∈ active N d, score N d (west p)) +
      (∑ p ∈ active N d, score N d (east p)) ≤ ∑ p ∈ active N d, score N d p := by
  let S := active N d
  have i : Set.InjOn west (S : Set Pair) := by
    intro p _ q _ e
    have h := Prod.mk.inj e
    exact Prod.ext (by omega) h.2
  have j : Set.InjOn east (S : Set Pair) := by
    intro p _ q _ e
    have h := Prod.mk.inj e
    exact Prod.ext h.1 (by omega)
  have a : Disjoint ({root} : Finset Pair) (S.image west) := by
    rw [disjoint_singleton_left]
    rintro h
    obtain ⟨p,t,e⟩ := mem_image.mp h
    have := active_iff.mp t
    have := Prod.mk.inj e
    omega
  have b : Disjoint ({root} ∪ S.image west) (S.image east) := by
    rw [disjoint_left]
    intro p u v
    obtain ⟨q,t,rfl⟩ := mem_image.mp v
    have := active_iff.mp t
    rcases mem_union.mp u with l|l
    · have := Prod.mk.inj (mem_singleton.mp l)
      omega
    obtain ⟨p,h,e⟩ := mem_image.mp l
    have := active_iff.mp h
    have := Prod.mk.inj e
    omega
  let T := {root} ∪ S.image west ∪ S.image east
  have g : ∑ p ∈ T, score N d p ≤ ∑ p ∈ S, score N d p := by
    have f := sum_le_sum_of_subset (f := score N d) (subset_union_right (s₁ := S) (s₂ := T))
    rw [← sum_subset (subset_union_left (s₁ := S) (s₂ := T))
      (fun p _ h => score_zero (N := N) (d := d) h)] at f
    exact f
  unfold T at g
  rw [sum_union b,sum_union a,sum_singleton,sum_image i,sum_image j] at g
  exact g

theorem score_bound (N d : ℕ) : score N d root ≤ 11204*(N*(N/2^d)) := by
  have h := children N d
  have e := sum_congr (s₁ := active N d) rfl (fun _ g => score_eq g)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at e
  have := fees N d
  have := area N d
  omega

end FracDenom.Fan
