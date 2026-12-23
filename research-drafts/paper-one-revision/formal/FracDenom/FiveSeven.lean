/-
The ordinary and two-fold prices of the disjointness graph
on pairs of a nine-element alphabet suffice.
-/
import FracDenom.FiveCount

open SimpleGraph Finset
namespace FracDenom.Five
open Interpolation

abbrev Pairs := Palette 9 2

def nine : SimpleGraph Pairs where
  Adj a b := Disjoint a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < a.val.card by rw [a.property];decide)
    exact disjoint_left.mp h hx hx⟩

theorem six : ¬HasFold nine 1 6 := by
  classical
  rintro ⟨X,i,he,⟨f⟩⟩
  let g := f.relabel (Fintype.equivFinOfCardEq he)
  let F : Fin 6 → Family := fun k =>
    univ.filter fun A => ∃ ha : A.card = 2, k ∈ g.colors ⟨A,ha⟩
  apply impossible F
  · intro k A h
    exact (mem_filter.mp h).2.choose
  · intro k A h B u ha
    obtain ⟨hx,hm⟩ := (mem_filter.mp h).2
    obtain ⟨hy,hn⟩ := (mem_filter.mp u).2
    exact disjoint_left.mp (g.separate (show nine.Adj ⟨A,hx⟩ ⟨B,hy⟩ from ha)) hm hn
  intro A h
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (g.colors ⟨A,h⟩).card by rw [g.size];decide)
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,h,hk⟩⟩

theorem choice (A : Pairs) :
    ∃ k : Fin 7, (k.val < 6 ∧ (⟨k.val,by omega⟩ : Point) ∈ A.val) ∨
      (k.val = 6 ∧ ∀ x ∈ A.val, 6 ≤ x.val) := by
  by_cases h : ∃ x ∈ A.val, x.val < 6
  · obtain ⟨x,hx,hk⟩ := h
    exact ⟨⟨x.val,by omega⟩,Or.inl ⟨hk,hx⟩⟩
  push Not at h
  exact ⟨6,Or.inr ⟨rfl,h⟩⟩

theorem seven : HasFold nine 1 7 := by
  choose f hf using choice
  refine ⟨Fin 7,inferInstance,Fintype.card_fin _,⟨fun A => {f A},fun _ => card_singleton _,?_⟩⟩
  intro A B h
  apply disjoint_singleton.mpr
  intro e
  have hu := hf A
  rw [e] at hu
  rcases hu with ⟨ha,hu⟩|⟨ha,hu⟩ <;> rcases hf B with ⟨hb,hv⟩|⟨hb,hv⟩
  · exact disjoint_left.mp h hu hv
  · omega
  · omega
  let S := univ.filter fun x : Point => 6 ≤ x.val
  have hm : A.val ∪ B.val ⊆ S := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hx).elim (hu x) (hv x)⟩
  have hn := card_le_card hm
  rw [card_union_of_disjoint (show Disjoint A.val B.val from h),A.property,B.property,
    show S.card = 3 from by decide] at hn
  omega

theorem one : foldPrice nine 1 = 7 :=
  le_antisymm seven.bound (Nat.lt_of_not_ge fun h => six (foldPrice.le.mp h))

theorem two : HasFold nine 2 9 :=
  ⟨Point,inferInstance,Fintype.card_fin _,⟨fun A => A.val,fun A => A.property,fun _ _ h => h⟩⟩

theorem later {s : ℕ} (hs : s ≠ 1) :
    foldPrice nine s ≤ 5*s + if s = 3 then 1 else 0 := by
  have he := (two.mul (s/2)).bound
  have ho := ((two.mul (s/2)).add seven).bound
  by_cases h : s%2 = 0
  · rw [show s/2*2 = s by omega] at he
    omega
  rw [show s/2*2+1 = s by omega] at ho
  split <;> omega

end FracDenom.Five
