/-
A reverse inequality from the names unavailable at both endpoints.
-/
import FracDenom.NeighborhoodRate

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}

variable [Fintype V] [DecidableEq V] {p q k a : ℝ}


omit [Fintype V] [DecidableEq V] in
theorem avoids (c : pairCount G x y s n z) :
    ∃ m, HasFold (core G x y) s m ∧ m + 2*s = n + z := by
  obtain ⟨Ω,i,j,f,rfl,h⟩ := c
  let D := f.colors x ∪ f.colors y
  let L (w : meet G x y) := f.colors w.val
  refine ⟨#(univ \ D),constant.mp (portion (univ \ D) L ?_ (fun _ _ e => f.separate e)),?_⟩
  · intro w
    have q : L w ⊆ univ \ D := by
      intro o u
      have v : Disjoint (L w) D := disjoint_union_right.mpr
        ⟨f.separate w.property.1.symm,f.separate w.property.2.symm⟩
      exact mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp v u⟩
    rw [inter_eq_left.mpr q]
    exact (f.size _).ge
  have v := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at v
  have e : #D + z = 2*s := by
    have l : #(f.colors x ∩ f.colors y) = z := h ()
    unfold D
    rw [← l,card_union_add_card_inter,f.size,f.size,two_mul]
  omega

theorem room_rate (c : pairCount G x y s n z) (hs : 0 < s)
    (r : (n : ℝ) = p*s) (u : (z : ℝ) = a*s) :
    fracChromaticNumber (core G x y) ≤ p-2+a := by
  obtain ⟨m,k,b⟩ := avoids c
  have hr : (0:ℝ) < s := by exact_mod_cast hs
  have v : (m : ℝ) + 2*s = n + (z : ℝ) := by exact_mod_cast b
  apply (k.ratio hs).trans
  rw [div_le_iff₀ hr]
  linarith

theorem floor_joined (ne : x ≠ y) :
    fracChromaticNumber (core G x y) + 2 ≤ fracChromaticNumber (G ⊔ edge x y) := by
  obtain ⟨s,hs,⟨n,h,e⟩,_⟩ := small_tight_fold (G ⊔ edge x y)
  have l := (pairCount.join_iff ne).mpr h
  linarith [room_rate l hs e (a := 0) (by simp)]

end FracDenom.Neighborhood
