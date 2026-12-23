/-
Split generators by their low bit, then add the two contributions.
-/
import FracDenom.CoinDigit

namespace FracDenom.Coins
open Finset

def sums (T : Finset ℕ) : M :=
  AddSubmonoid.closure ((fun p => (p,1)) '' (T : Set ℕ))

def root (T : Finset ℕ) : M :=
  if 1 ∈ T then single else ⊥

def residue (T : Finset ℕ) (b : ℕ) :=
  T.filter fun p => 1 < p ∧ p%2 = b

def branch (T : Finset ℕ) (b : ℕ) := (residue T b).image (· / 2)

variable {T : Finset ℕ} {b h p : ℕ}

theorem root_test (T : Finset ℕ) : Checks (root T) 148 := by
  unfold root
  split
  · exact one
  exact zero.grow (by decide)

theorem branch_bound (e : ∀ p ∈ T, p < 2^(h+1)) (x : p ∈ branch T b) :
    0 < p ∧ p < 2^h := by
  obtain ⟨u,c,rfl⟩ := mem_image.mp x
  obtain ⟨t,g,_⟩ := mem_filter.mp c
  have := e u t
  rw [pow_succ] at this
  omega

theorem branch_card (T : Finset ℕ) :
    #(branch T 0) + #(branch T 1) ≤ #T := by
  have f : Disjoint (residue T 0) (residue T 1) := by
    rw [disjoint_left]
    intro x a b
    have h := (mem_filter.mp a).2.2
    have e := (mem_filter.mp b).2.2
    omega
  unfold branch
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  rw [← card_union_of_disjoint f]
  exact card_le_card (union_subset (filter_subset _ T) (filter_subset _ T))

theorem summand (x : p ∈ T) : (p,1) ∈ sums T :=
  AddSubmonoid.subset_closure ⟨p,x,rfl⟩

theorem restore (T : Finset ℕ) (b : ℕ) :
    (sums (branch T b)).map (digit b) ≤ sums T := by
  rw [sums, AddMonoidHom.map_mclosure, AddSubmonoid.closure_le]
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨u,c,rfl⟩ := mem_image.mp (show p ∈ branch T b from hp)
  obtain ⟨t,_,rfl⟩ := mem_filter.mp c
  change (2*(u/2)+u%2*1,1) ∈ sums T
  rw [show 2*(u/2)+u%2*1 = u by omega]
  exact summand t

theorem quotient_mem (x : p ∈ T) (h : 1 < p) (e : p%2 = b) :
    (p,1) ∈ (sums (branch T b)).map (digit b) :=
  digit_iff.mpr ⟨p/2,summand (mem_image.mpr ⟨p,mem_filter.mpr ⟨x,h,e⟩,rfl⟩),by omega⟩

private theorem inl {U V : M} {v : ℕ × ℕ} (e : v ∈ U) : v ∈ U ⊔ V :=
  (le_sup_left : U ≤ U ⊔ V) e

private theorem inr {U V : M} {v : ℕ × ℕ} (e : v ∈ V) : v ∈ U ⊔ V :=
  (le_sup_right : V ≤ U ⊔ V) e

theorem quotient (a : ∀ p ∈ T, 0 < p) :
    sums T = root T ⊔ (sums (branch T 0)).map (digit 0) ⊔
      (sums (branch T 1)).map (digit 1) := by
  apply le_antisymm
  · rw [sums, AddSubmonoid.closure_le]
    rintro _ ⟨p,hp,rfl⟩
    change p ∈ T at hp
    have z := a _ hp
    by_cases s : p = 1
    · subst p
      refine inl (inl (show (1,1) ∈ root T from ?_))
      rw [root, ite_eq_left hp]
      exact single_iff.mpr rfl
    by_cases e : p%2 = 0
    · exact inl (inr (quotient_mem hp (by omega) e))
    exact inr (quotient_mem hp (by omega) (show p%2 = 1 by omega))
  refine sup_le (sup_le ?_ (restore T 0)) (restore T 1)
  unfold root
  split
  · rename_i h
    rw [single, AddSubmonoid.closure_le, Set.singleton_subset_iff]
    exact summand h
  exact bot_le

end FracDenom.Coins
