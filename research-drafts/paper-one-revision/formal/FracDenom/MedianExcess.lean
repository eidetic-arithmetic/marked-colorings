/-
The residual coloring is tight and only the smallest input alphabet can be copied.
-/
import FracDenom.MedianCore

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}
variable {r : α → Ω}

theorem Board.copy_bound (h : Board c s t G F) (u : Copy s F r)
    (v : V) (hx : X.card = s) :
    s ≤ t ∧ Fintype.card α = c*s+1 ∧ (univ \ univ.image r).card = c*(t-s) := by
  have hl : s ≤ t := by have := h.rest_size u v hx; omega
  obtain ⟨w,e⟩ := h.frames.next v
  obtain ⟨p,_,_,_,_,_,hp⟩ := h.frames.through e
  let C (i : Fin c) := rest r F (p i) X
  have hm (i) : (C i).card = t-s := by
    have := h.rest_size u (p i) hx
    unfold C
    omega
  have hd : ((univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint C := by
    intro i _ j _ hn
    exact h.rest_apart u (hp i j hn) hx
  have hu : univ.biUnion C ⊆ univ \ univ.image r := by
    intro a ha
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp ha
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have hb := card_le_card hu
  rw [card_biUnion hd] at hb
  simp only [hm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hb
  have hh : (univ \ univ.image r).card = c*t+1-Fintype.card α := by
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ (h.inj u v),
      card_univ,card_univ,h.output]
  have ht := Nat.mul_le_mul_left c hl
  have ha := card_le_univ (univ.image r)
  rw [card_image_of_injective _ (h.inj u v),card_univ,h.output] at ha
  have := h.input
  rw [Nat.mul_sub] at hb ⊢
  omega

theorem Board.factor (h : Board c s t G F) (u : Copy s F r) (v : V) :
    s ≤ t ∧ Fintype.card α = c*s+1 ∧ HasFold G (t-s) (c*(t-s)) := by
  obtain ⟨X,-,hx⟩ := exists_subset_card_eq (show s ≤ (univ : Finset α).card by
    rw [card_univ]; have := h.long; omega)
  obtain ⟨hl,he,hk⟩ := h.copy_bound u v hx
  let R := univ \ univ.image r
  let C (w) : Finset R := univ.filter (fun x => x.val ∈ rest r F w X)
  have hu (w) : rest r F w X ⊆ R := by
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ha).2⟩
  have hm (w) : (C w).card = t-s := by
    have hs : (C w).image (fun z : R => z.val) = rest r F w X := by
      ext a
      simp [C]
      exact fun e => hu w e
    have ho := h.rest_size u w hx
    rw [← hs,card_image_of_injective _ Subtype.val_injective] at ho
    omega
  refine ⟨hl,he,R,inferInstance,(Fintype.card_coe R).trans hk,⟨C,hm,?_⟩⟩
  intro i j hij
  exact Finset.disjoint_left.mpr fun a hi hj => disjoint_left.mp (h.rest_apart u hij hx)
    (mem_filter.mp hi).2 (mem_filter.mp hj).2

end FracDenom.Median
