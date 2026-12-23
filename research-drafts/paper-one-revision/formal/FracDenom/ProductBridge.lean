/-
Two nearby contexts for a fixed exchange have a common opposite
context. This is the only place where one position of room beyond
twice the fold is needed in every factor.
-/
import FracDenom.ProductPath

open SimpleGraph Finset
namespace FracDenom.Palettes
open Rings

variable {I : Type} {p k : ℕ} {P : I → Layer p k} {i : I}
    {a b : Letter (P i)} {u u' v v' w : Point P}

def Ready (i : I) (a b : Letter (P i)) (v : Point P) :=
  a ∈ (v i).val ∧ b ∉ (v i).val

theorem Ready.middle (e : Ready i a b u) (g : Ready i a b w)
    (z : Within u w v) : Ready i a b v :=
  ⟨(z i).1 (mem_inter.mpr ⟨e.1,g.1⟩),fun h => (mem_union.mp ((z i).2 h)).elim e.2 g.2⟩

theorem Move.ready (m : Move i a b v w) : Ready i a b v := ⟨m.here.old,m.here.fresh⟩

theorem Move.opposite (m : Move i a b u u') (n : Move i a b v v')
    (he : Apart P u v') : Apart P v u' := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [Finset.disjoint_left]
    intro z h₁ h₂
    have hz : z ≠ b := by rintro rfl; exact n.here.fresh h₁
    obtain ⟨hn,hu⟩ := ((m.here.entry z).mp h₂).resolve_left hz
    exact Finset.disjoint_left.mp (he i) hu ((n.here.entry z).mpr (Or.inr ⟨hn,h₁⟩))
  rw [← m.away j hj,n.away j hj]
  exact (he j).symm

variable (h : Ratio p k)
include h

theorem reserve (E : ∀ j, Finset (Letter (P j))) (he : ∀ j, (E j).card ≤ (P j).s + 1)
    (ha : a ∈ E i) (hb : b ∉ E i) :
    ∃ m : Point P, Ready i b a m ∧ ∀ j, Disjoint (E j) (m j).val := by
  classical
  have hr (j) : (P j).s ≤ (univ \ E j).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := (P j).room h
    specialize he j
    omega
  choose f hf hs using fun j => exists_subset_card_eq (hr j)
  obtain ⟨S,hs',ht,hu⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ b,hb⟩))
    (by rw [card_singleton]; exact (P i).pos) (hr i)
  let t : Point P := fun j => ⟨f j,hs j⟩
  let m := Function.update t i (⟨S,hu⟩ : State (P i))
  refine ⟨m,?_,?_⟩
  · simp only [Ready,m,Function.update_self]
    exact ⟨hs' (mem_singleton_self _),fun e => (mem_sdiff.mp (ht e)).2 ha⟩
  · intro j
    by_cases hj : j = i
    · subst j; rw [show m i = _ from Function.update_self ..]
      exact (sdiff_disjoint.mono_left ht).symm
    rw [show m j = t j from Function.update_of_ne hj ..]
    exact (sdiff_disjoint.mono_left (hf j)).symm

theorem bridge (e : Ready i a b u) (f : Ready i a b v)
    (hn : ∀ j, ((u j).val ∪ (v j).val).card ≤ (P j).s+1) :
    ∃ m m', Move i a b m m' ∧ Apart P u m' ∧ Apart P v m' := by
  obtain ⟨m',hm,hd⟩ := reserve h _ hn (mem_union_left _ e.1)
    (fun hb => (mem_union.mp hb).elim e.2 f.2)
  obtain ⟨m,he⟩ := Move.exists hm.1 hm.2
  exact ⟨m,m',he.flip,fun j => (hd j).mono_left subset_union_left,
    fun j => (hd j).mono_left subset_union_right⟩

theorem avoid (v : Point P) (hab : a ≠ b) (hb : b ∉ (v i).val) :
    ∃ w, Ready i b a w ∧ Apart P v w := by
  classical
  let E := Function.update (fun j => (v j).val) i (insert a (v i).val)
  have hs (j) : (E j).card ≤ (P j).s+1 := by
    by_cases hj : j = i
    · subst j; simp only [E,Function.update_self]
      exact (card_insert_le ..).trans_eq (by rw [(v i).property])
    simp [E,hj,(v j).property]
  obtain ⟨w,hw,hd⟩ := reserve h E hs (a := a) (by simp [E]) (b := b) (by simp [E,hb,hab.symm])
  refine ⟨w,hw,fun j => (hd j).mono_left ?_⟩
  by_cases hj : j = i
  · subst j; simp [E]
  simp [E,hj]

end FracDenom.Palettes
