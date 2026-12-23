/-
The complement of a packing with one forbidden unit is a small nonempty
balanced submultiset. Keep the original names of all selected elements.
-/
import FracDenom.Peel

open Finset
namespace FracDenom
variable {R C Ω : Type} [DecidableEq C]

def hist (f : Ω → C) (S : Finset Ω) (j : C) := (S.filter fun o => f o = j).card

lemma hist_select {f : Ω → C} {S : Finset Ω} {x : C → ℕ} (hx : ∀ j, x j ≤ hist f S j) :
    ∃ T ⊆ S, hist f T = x := by
  classical
  choose D hd hc using fun j => Finset.exists_subset_card_eq (hx j)
  let T := S.filter fun o => o ∈ D (f o)
  refine ⟨T,filter_subset _ _,funext fun j => ?_⟩
  have he : T.filter (fun o => f o = j) = D j := by
    ext o
    simp only [T,mem_filter]
    constructor
    · rintro ⟨⟨-,h⟩,rfl⟩; exact h
    · intro h
      obtain ⟨hs,hj⟩ := mem_filter.mp (hd j h)
      exact ⟨⟨hs,hj.symm ▸ h⟩,hj⟩
  rw [hist,he,hc]

variable [Fintype C]

lemma hist_total (f : Ω → C) (S : Finset Ω) : ∑ j, hist f S j = S.card :=
  (card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)).symm

lemma hist_sum {K : Type} [Semiring K] (f : Ω → C) (S : Finset Ω) (g : C → K) :
    ∑ j, g j * (hist f S j : K) = ∑ o ∈ S, g (f o) := by
  rw [← sum_fiberwise_of_maps_to' (s := S) (g := f) (t := univ) (fun _ _ => mem_univ _) g]
  exact sum_congr rfl fun j _ => by simp [hist,nsmul_eq_mul,Nat.cast_comm]

lemma hist_filter (f : Ω → C) (S : Finset Ω) (P : C → Prop) [DecidablePred P] :
    ∑ j ∈ univ.filter P, hist f S j = (S.filter fun o => P (f o)).card := by
  simpa [sum_filter] using hist_sum f S (fun j => if P j then 1 else (0:ℕ))

namespace LPBasis
variable [Fintype R] {A : R → C → ℤ}

theorem small_piece (hA : ∀ i j, A i j ^ 2 ≤ 1)
    (f : Ω → C) (S : Finset Ω) (hs : 0 < S.card)
    (ha : ∀ i, ∑ o ∈ S, (A i (f o) : ℝ) = 0) :
    ∃ T ⊆ S, 0 < T.card ∧ T.card ≤ (Fintype.card C + 1) * rayBound (Fintype.card R + 1) ∧
      ∀ i, ∑ o ∈ T, (A i (f o) : ℝ) = 0 := by
  classical
  let x j := (hist f S j : ℝ)
  let b (_ : Unit) := S.card - 1
  have hb : Balanced A x := fun i =>
    (hist_sum f S (fun j => (A i j : ℝ))).trans (ha i)
  have htot : ∑ j, x j = (S.card : ℝ) := by rw [← hist_total f S,Nat.cast_sum]
  have hv : overload (fun _ => univ) x b = 1 := by
    simp [overload,b,htot,Nat.cast_sub hs]
  obtain ⟨z,hz,haz,hcap,hl⟩ := peel hA (x := x) (fun _ => Nat.cast_nonneg _) hb
    (fun _ => univ) b
  obtain ⟨U,hU,he⟩ := hist_select (x := z) (f := f) (S := S)
    (fun j => Nat.cast_le (α := ℝ) |>.mp (hz j))
  have hzu : ∑ j, z j = U.card := by rw [← he,hist_total]
  have hlt : U.card ≤ S.card - 1 := hzu ▸ hcap ()
  refine ⟨S \ U,sdiff_subset,?_,?_,fun i => ?_⟩
  · rw [card_sdiff_of_subset hU]; omega
  · rw [card_sdiff_of_subset hU]
    rw [htot,hzu,hv,← Nat.cast_sub (card_le_card hU)] at hl
    have hu : S.card - U.card ≤ ((supp x).card + 1) * rayBound (Fintype.card R + 1) := by
      exact_mod_cast hl
    exact hu.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_univ _) _))
  · have hu : ∑ o ∈ U, (A i (f o) : ℝ) = 0 := by
      rw [← hist_sum f U (fun j => (A i j : ℝ)),he]
      exact haz i
    have h := sum_sdiff (f := fun o => (A i (f o) : ℝ)) hU
    rwa [hu,add_zero,ha] at h

end LPBasis
end FracDenom
