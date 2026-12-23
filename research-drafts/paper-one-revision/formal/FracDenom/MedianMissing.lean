/-
The unique missing name of an edge inside an alphabet of size twice the fold plus one.
-/
import FracDenom.MedianCones

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω : Type} [DecidableEq Ω] {x y a b : Ω} {p q r : List Ω}
variable {I J : Type} [Fintype J] {P : I → List Ω} {B : J → I} {s t : ℕ}
variable {A C R : Finset Ω}
variable {D : I → I → Prop} {U V : I → Finset Ω} {Q : I → List Ω}
    {i j k l : I} {g : I → I → Ω}

theorem fits_of_subset (hs : A ⊆ R) (hc : R.card = A.card+1) : Fits A R := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R \ A).card by rw [card_sdiff_of_subset hs,hc]; omega)
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  exact ⟨x,h₂,eq_of_subset_of_card_le (insert_subset h₁ hs)
    (by rw [card_insert_of_notMem h₂,hc])⟩

theorem missing (h : R.card = 2*t+1) (ha : A.card = t) (hc : C.card = t)
    (hx : A ⊆ R) (hy : C ⊆ R) (he : Disjoint A C) :
    ∃ x, x ∉ A ∧ insert x A = R \ C ∧ x ∉ C ∧ insert x C = R \ A := by
  have ha' : A ⊆ R \ C := fun _ i => mem_sdiff.mpr ⟨hx i,disjoint_left.mp he i⟩
  obtain ⟨x,hx',hh⟩ := fits_of_subset ha' (by rw [card_sdiff_of_subset hy,h,ha,hc]; omega)
  obtain ⟨hr,hn⟩ := mem_sdiff.mp (show x ∈ R \ C by rw [← hh]; simp)
  refine ⟨x,hx',hh,hn,eq_of_subset_of_card_le (insert_subset (mem_sdiff.mpr ⟨hr,hx'⟩) ?_) ?_⟩
  · exact fun _ i => mem_sdiff.mpr ⟨hy i,disjoint_right.mp he i⟩
  rw [card_sdiff_of_subset hx,h,ha,card_insert_of_notMem hn,hc]
  omega

theorem pairing [Nonempty Ω] (h : R.card = 2*t+1) (hu : ∀ i, (U i).card = t)
    (hv : ∀ i, (V i).card = t) (hx : ∀ i, U i ⊆ R) (hy : ∀ i, V i ⊆ R)
    (he : ∀ i j, D i j → Disjoint (U i) (V j)) : ∃ g, Pairing D U V R g := by
  classical
  have hm (i j) : ∃ x, D i j → x ∉ U i ∧ insert x (U i) = R \ V j ∧
      x ∉ V j ∧ insert x (V j) = R \ U i := by
    by_cases hd : D i j
    · obtain ⟨x,hx⟩ := missing h (hu i) (hv j) (hx i) (hy j) (he i j hd)
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary Ω,fun e => (hd e).elim⟩
  choose g hg using hm
  exact ⟨g,fun e => (hg _ _ e).1,fun e => (hg _ _ e).2.1,
    fun e => (hg _ _ e).2.2.1,fun e => (hg _ _ e).2.2.2⟩

end FracDenom.Median
