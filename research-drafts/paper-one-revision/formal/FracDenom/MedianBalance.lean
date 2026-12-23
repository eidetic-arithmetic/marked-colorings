/-
A length-minimizing origin puts at most half the observations in any one branch.
-/
import FracDenom.MedianShift

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}
variable {I J : Type} [Fintype J] {P : I → List Ω} {B : J → I} {s t : ℕ}

def cost (B : J → I) (P : I → List Ω) : ℕ := ∑ i, (P (B i)).length

def loadAt (x : Ω) (p : List Ω) : ℕ := if p.getLast? = some x then 1 else 0

def Balanced (B : J → I) (P : I → List Ω) : Prop :=
  ∀ x : Ω, 2 * ∑ i, loadAt x (P (B i)) ≤ Fintype.card J

theorem improved (x : Ω) (B : J → I) (P : I → List Ω) :
    cost B (fun i => shift x (P i)) + 2 * ∑ i, loadAt x (P (B i)) ≤
      cost B P + Fintype.card J := by
  have h := sum_le_sum (s := univ) (fun i _ => shift_cost x (P (B i)))
  unfold cost
  rw [Finset.mul_sum]
  simp only [loadAt,mul_ite,mul_one,mul_zero]
  simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] using h

theorem minimize (B : J → I) {ok : (I → List Ω) → Prop} (h : ∃ P, ok P)
    (hs : ∀ P, ok P → ∀ x, ok (fun i => shift x (P i))) :
    ∃ P, ok P ∧ Balanced B P := by
  classical
  have ha : ∃ n, ∃ P, ok P ∧ cost B P = n := by
    obtain ⟨P,hp⟩ := h
    exact ⟨_,P,hp,rfl⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec ha
  refine ⟨P,hp,fun x => ?_⟩
  have hh : Nat.find ha ≤ cost B (fun i => shift x (P i)) :=
    Nat.find_min' ha ⟨_,hs P hp x,rfl⟩
  have := improved x B P
  omega

theorem Balanced.somewhere (h : Balanced B P) [Nonempty J] (x : Ω) :
    ∃ i, (P i).getLast? ≠ some x := by
  by_contra! he
  have ht := h x
  simp [loadAt,he] at ht
  have := Fintype.card_pos (α := J)
  omega

theorem Balanced.avoid {Q : I → List Ω} (h : Balanced B P) (g : Balanced B Q)
    (hn : Fintype.card J = 2*s+1) (e : J ≃ J) (x y : Ω) :
    ∃ i, (P (B i)).getLast? ≠ some x ∧ (Q (B (e i))).getLast? ≠ some y := by
  by_contra! he
  have hu : ∑ i, loadAt y (Q (B (e i))) = ∑ i, loadAt y (Q (B i)) :=
    e.sum_comp (fun i => loadAt y (Q (B i)))
  have ht : ∑ _i : J, (1 : ℕ) ≤ ∑ i, (loadAt x (P (B i)) + loadAt y (Q (B (e i)))) := by
    apply sum_le_sum
    intro i _
    by_cases hv : (P (B i)).getLast? = some x
    · simp [loadAt,hv]
    simp [loadAt,hv,he i hv]
  rw [sum_add_distrib,hu,sum_const,card_univ,smul_eq_mul,mul_one] at ht
  have := h x
  have := g y
  omega

end FracDenom.Median
