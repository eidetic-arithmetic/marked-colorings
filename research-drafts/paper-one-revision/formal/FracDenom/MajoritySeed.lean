/-
An explicit two-name array using two chosen letters and a fixed pair of replacements.
-/
import FracDenom.MajorityWeights

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U : I → Finset Ω} {W : I → I → I → Finset Ω}
variable {x y z a b i j k : I} {t : ℕ} {σ : Equiv.Perm I}

abbrev Tokens (y z : I) := I ⊕ {i : I // i ≠ y} ⊕ {i : I // i ≠ z}

noncomputable def normal (y j : I) : Finset {i : I // i ≠ y} :=
  if h : j=y then ∅ else {⟨j,h⟩}

noncomputable def fill (y z a b i j k : I) : Finset I :=
  if j=y then (if k=z then {a,b} else {i}) else (if k=z then {i} else ∅)

noncomputable def seed (y z a b i j k : I) : Finset (Tokens y z) :=
  (fill y z a b i j k).disjSum ((normal y j).disjSum (normal z k))

omit [Fintype I] in
theorem normal_index {u : {i : I // i ≠ y}} (h : u ∈ normal y j) : u.val = j := by
  unfold normal at h
  split at h
  · simp at h
  simp [mem_singleton.mp h]

omit [Fintype I] in
theorem fill_near {u : I} (h : u ∈ fill y z a b i j k) : Near u y z i j k := by
  unfold fill at h
  unfold Near
  split_ifs at h <;> simp only [mem_singleton,mem_insert,notMem_empty] at h <;> grind

omit [Fintype I] in
theorem seed_size (hab : a ≠ b) (i j k : I) : (seed y z a b i j k).card = 2 := by
  unfold seed
  rw [card_disjSum,card_disjSum]
  by_cases hj : j=y <;> by_cases hk : k=z <;> simp [fill,normal,hj,hk,card_pair hab]

theorem seed_cube (hc : 3 ≤ Fintype.card I) (hab : a ≠ b) (y z : I) :
    Cube 2 (seed y z a b) where
  size := hc
  names := by
    simp only [Tokens,Fintype.card_sum,ne_eq,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  lists _ _ _ := seed_size hab ..
  apart := by
    intro i j k s u v hi hj hk
    apply Finset.disjoint_left.mpr
    rintro (p|p|p) g h <;> simp only [seed,inl_mem_disjSum,inr_mem_disjSum] at g h
    · have h₁ := fill_near g
      have h₂ := fill_near h
      unfold Near at h₁ h₂
      grind
    · exact hj ((normal_index g).symm.trans (normal_index h))
    exact hk ((normal_index g).symm.trans (normal_index h))

end FracDenom.Majority
