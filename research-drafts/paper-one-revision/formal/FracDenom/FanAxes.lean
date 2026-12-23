/-
Restore the two axes. The digit surcharge for each is no
larger than the first row of the decreasing length estimate.
-/
import FracDenom.FanTree

open Finset
namespace FracDenom.Fan

def small (N : ℕ) (T : Finset Pair) := ∀ u ∈ T, 0 < u.1+u.2 ∧ u.1+u.2 ≤ N

variable {T : Finset Pair} {N : ℕ}

theorem small.axis (h : small N T) (i : Set.InjOn total (T : Set Pair)) (d : ℕ) :
    Test (amount (span T)) (1+unit d * #T+402*fee N d 1) := by
  apply cheap
  · have a : T.image total ⊆ Icc 1 N := by
      intro x t
      obtain ⟨u,e,rfl⟩ := mem_image.mp t
      exact mem_Icc.mpr (h u e)
    have f := card_le_card a
    rw [card_image_of_injOn i,Nat.card_Icc] at f
    rw [Nat.div_one]
    omega
  intro u e
  have := h u e
  rw [Nat.div_one]
  omega

def budget (N d r : ℕ) := 301+unit d * r+12812*(N*(N/2^d))

theorem small.test (h : small N T) (d : ℕ) :
    Test (amount (span T)) (budget N d #T) := by
  let X := T.filter (fun u => u.1 = 0)
  let Z := T.filter (fun u => ¬ u.1 = 0)
  let Y := Z.filter (fun u => u.2 = 0)
  let I := Z.filter (fun u => ¬ u.2 = 0)
  have a : #X+#Z = #T := two_parts _ _
  have b : #Y+#I = #Z := two_parts _ _
  have sx : small N X := fun u e => h u (mem_filter.mp e).1
  have sy : small N Y := fun u e => h u (mem_filter.mp (mem_filter.mp e).1).1
  have si : Within I N root := by
    intro u e
    obtain ⟨g,l⟩ := mem_filter.mp e
    obtain ⟨t,r⟩ := mem_filter.mp g
    exact ⟨Nat.pos_of_ne_zero r,Nat.pos_of_ne_zero l,by simpa [root] using (h u t).2⟩
  have p := sx.axis (by
    intro u e v f g
    have x : u.1 = 0 := (mem_filter.mp e).2
    have y : v.1 = 0 := (mem_filter.mp f).2
    unfold total at g
    exact Prod.ext (by omega) (by omega)) d
  have q := sy.axis (by
    intro u e v f g
    have x : u.2 = 0 := (mem_filter.mp e).2
    have y : v.2 = 0 := (mem_filter.mp f).2
    unfold total at g
    exact Prod.ext (by omega) (by omega)) d
  have r := build_tree N d I root (by decide) (by decide) si
  have j := p.join (q.join r)
  have e : X ∪ (Y ∪ I) = T := by
    rw [show Y ∪ I = Z from filter_union_filter_not_eq _ _]
    exact filter_union_filter_not_eq _ _
  rw [← span_union,← span_union,e] at j
  apply j.grow
  have g := score_bound N d
  have f := fee_one N d
  unfold budget
  rw [← a,← b,mul_add (unit d),mul_add (unit d)]
  omega

end FracDenom.Fan
