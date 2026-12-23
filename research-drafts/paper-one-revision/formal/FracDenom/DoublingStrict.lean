/-
A bounded-degree graph dominating the unattained alternation and matching a given prefix.
-/
import FracDenom.DoublingRaise

open Finset SimpleGraph
namespace FracDenom.Doubling

open Base3 Higher Levels
variable {c b k t s q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def limitDegree (c : ℕ) := factor c * (degreeCap (2*c-3)+1) - 1
def coefficient (c : ℕ) := factor c * allowance (2*c-3)

theorem odd_fee (hc : 3 ≤ c) (k : ℕ) :
    fees c (alternate c) (2*k+1) = c*(2*k+1)+(c-2)+1 := by
  simp only [fees,alternate,ite_eq_right (show 2*k+1 ≠ 0 by omega),
    ite_eq_right (show ¬ 2 ∣ 2*k+1 by omega)]
  omega

theorem even_fee (c k : ℕ) :
    fees c (alternate c) (2*(k+1)) = c*(2*(k+1))+1 := by
  rw [fees,alternate,ite_eq_right (show 2*(k+1) ≠ 0 by omega),ite_eq_left (dvd_mul_right ..)]

theorem by_pair (P : ℕ → Prop) (z : P 0) (a : ∀ k, P (2*k+1)) (b : ∀ k, P (2*(k+1)))
    (i : ℕ) : P i := by
  by_cases h : i = 0
  · exact h.symm ▸ z
  by_cases m : 2 ∣ i
  · rw [show i = 2*(i/2-1+1) by omega]
    exact b _
  rw [show i = 2*(i/2)+1 by omega]
  exact a _

variable [Fintype V] (hc : 3 ≤ c) (u : G.Connected) (p : StrictAt (2*c-3) L G)
include u p

theorem StrictAt.dominates : fees c (alternate c) ≤ foldPrice (graph hc G) := by
  apply by_pair
  · simp [fees,alternate]
  · intro k
    rw [odd_fee hc]
    exact Nat.lt_of_not_ge fun h => p.1 _ (by omega) ((odd hc u k).mp (foldPrice.le.mp h))
  intro k
  rw [even_fee]
  exact Nat.lt_of_not_ge fun h => p.1 _ (by omega) ((even hc u k).mp (foldPrice.le.mp h))

theorem StrictAt.prefix : PrefixAt c (2*L) (graph hc G) := by
  have w (i) := StrictAt.dominates hc u p i
  apply by_pair
  · intro _
    exact le_antisymm (Nat.le_trans ((foldPrice.series _).zero.le) (Nat.zero_le _)) (w _)
  · intro k h
    refine le_antisymm ?_ (w _)
    rw [odd_fee hc]
    exact (descend hc (lift hc (p.2 (k+1) (by omega) (by omega)))).bound
  intro k h
  refine le_antisymm ?_ (w _)
  rw [even_fee]
  exact (lift hc (p.2 (k+1) (by omega) (by omega))).bound

omit u p in
theorem scale (s : (Fintype.card V : ℝ) ≤ (allowance (2*c-3) : ℝ) * forcingSize L) :
    (Fintype.card (Nodes c V) : ℝ) ≤ (coefficient c : ℝ) * forcingSize L := by
  rw [order,coefficient,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)

omit u p in
include hc in
theorem strict (hp : 0 < L) :
    ∃ (U : Type) (_ : Fintype U) (K : SimpleGraph U),
      DegLE K (limitDegree c) ∧ fees c (alternate c) ≤ foldPrice K ∧
      PrefixAt c (2*L) K ∧ (Fintype.card U : ℝ) ≤ (coefficient c : ℝ) * forcingSize L := by
  obtain ⟨U,j,H,w,e,h,m⟩ := strict_graph (show 3 ≤ 2*c-3 by omega) hp
  exact ⟨_,inferInstance,graph hc H,degree hc e,StrictAt.dominates hc w h,
    StrictAt.prefix hc w h,scale m⟩

end FracDenom.Doubling
