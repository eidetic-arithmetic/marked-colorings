/-
An unassigned name repeats on at most one line in a given direction.
-/
import FracDenom.BlocksMarking

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

variable (m : Marking W) {x y u v z : I} {a : Ω}

def Marking.rich (x y : I) : Finset Ω :=
  m.M.filter fun a => ∃ i j, i ≠ j ∧ a ∈ W x y i ∧ a ∈ W x y j

theorem Marking.agree (p : Cube t d W) (ha : a ∈ m.rich x y)
    (hb : a ∈ W u v z) : x = u ∨ y = v := by
  obtain ⟨i,j,hij,hi,hj⟩ := (mem_filter.mp ha).2
  by_contra! hn
  by_cases h : i = z
  · exact Finset.disjoint_left.mp (p.apart hn.1 hn.2 (show j ≠ z from fun e =>
      hij (h.trans e.symm))) hj hb
  exact Finset.disjoint_left.mp (p.apart hn.1 hn.2 h) hi hb

theorem Marking.unique (p : Cube t d W) (ha : a ∈ m.rich x y)
    (hb : a ∈ m.rich u v) : x = u ∧ y = v := by
  obtain ⟨i,_,_,hi,_⟩ := (mem_filter.mp hb).2
  have hm := (mem_filter.mp ha).1
  rcases m.agree p ha hi with rfl|rfl
  · obtain ⟨s,t,r,h,hx⟩ := m.first.2 a hm x
    exact ⟨rfl,((m.agree p ha h).resolve_left hx).trans
      ((m.agree p hb h).resolve_left hx).symm⟩
  obtain ⟨s,t,r,h,hy⟩ := m.second.2 a hm y
  change a ∈ W r s t at h
  exact ⟨((m.agree p ha h).resolve_right hy).trans ((m.agree p hb h).resolve_right hy).symm,rfl⟩

theorem Marking.rich_bound (p : Cube t d W) :
    ∑ x, ∑ y, (m.rich x y).card ≤ m.M.card := by
  let V (z : I × I) := m.rich z.1 z.2
  have hd : (↑(univ : Finset (I × I)) : Set (I × I)).PairwiseDisjoint V := by
    intro x _ y _ he
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hh := m.unique p ha hb
    exact he (Prod.ext hh.1 hh.2)
  have he : univ.biUnion V ⊆ m.M := by
    intro a ha
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hz).1
  have h := card_le_card he
  rw [card_biUnion hd,Fintype.sum_prod_type] at h
  exact h

end FracDenom.Blocks
