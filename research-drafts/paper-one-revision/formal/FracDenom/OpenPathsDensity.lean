/-
Counting by the number of edges of a triple. Open paths occur with coefficient one.
-/
import FracDenom.OpenPathsCount

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}


noncomputable def opened (W : Finset V) (G : Finset (Finset V)) :=
  (tri W).filter (fun T => (inside G T).card = 2)
noncomputable def paths (W : Finset V) (G : Finset (Finset V)) :=
  ∑ x ∈ W, (atLetter G x).offDiag.card

theorem avoid_iff : Avoid G T ↔ (inside G T).card = 0 := by
  simp [Avoid,card_eq_zero,eq_empty_iff_forall_notMem]

theorem card_three (u : T.card = 3) : (pairs T).card = 3 := by
  rw [pairs,card_powersetCard,u]; decide

theorem local_count (h : G ⊆ pairs W) (k : T ∈ tri W) :
    (if Avoid G T then 3 else 0) + 3*(inside G T).card =
      3 + (inside G T).offDiag.card + (if (inside G T).card = 2 then 1 else 0) := by
  have u := (card_le_card (inside_pairs h T)).trans (card_three (size k)).le
  rw [offDiag_card]
  simp only [avoid_iff]
  interval_cases (inside G T).card <;> decide

theorem count (h : G ⊆ pairs W) :
    3*(leftOver G (tri W)).card + 3*(G.card*(W.card-2)) =
      3*(tri W).card + paths W G + (opened W G).card := by
  have k := sum_congr rfl (fun _ i => local_count h i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,inside_sum h,
    paths_sum h,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at k
  unfold leftOver paths opened
  linarith only [k]

theorem tangent (P : Finset (Finset V)) :
    4*P.card ≤ P.offDiag.card + 6 := by
  by_cases k : P.card ≤ 3
  · rw [offDiag_card]
    interval_cases P.card <;> decide
  have z : P.card ≤ P.card * P.card := by nlinarith
  have t : 5*P.card < P.card*P.card+6 := by nlinarith
  rw [offDiag_card]
  omega

theorem tangent_eq (P : Finset (Finset V)) (k : 4*P.card = P.offDiag.card+6) :
    P.card = 2 ∨ P.card = 3 := by
  by_cases j : P.card ≤ 3
  · rw [offDiag_card] at k
    interval_cases P.card <;> omega
  have z : P.card ≤ P.card * P.card := by nlinarith
  have t : 5*P.card < P.card*P.card+6 := by nlinarith
  rw [offDiag_card] at k
  omega

theorem pressure (h : G ⊆ pairs W) : 8*G.card ≤ paths W G + 6*W.card := by
  have k := sum_le_sum (s:=W) (fun x _ => tangent (atLetter G x))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at k
  have w := sum_freq h
  unfold freq at w
  unfold paths
  omega

theorem balanced (h : G ⊆ pairs W) (s : paths W G + 6*W.card ≤ 8*G.card)
    (k : x ∈ W) : freq G x = 2 ∨ freq G x = 3 := by
  apply tangent_eq
  refine (sum_eq_sum_iff_of_le (s:=W) (fun x _ => tangent (atLetter G x))).mp ?_ x k
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul]
  have u := pressure h
  have w := sum_freq h
  unfold freq at w
  unfold paths at s u
  omega

end FracDenom.OpenPaths
