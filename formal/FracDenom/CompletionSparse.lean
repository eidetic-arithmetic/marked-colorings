/-
The number of splits is bounded by the number of unmarked vertices.
A single completion enjoys both the support and denominator bounds.
-/
import FracDenom.CompletionPieces

open Finset SimpleGraph
namespace FracDenom.Tables
open LPBasis

variable {M V Ω : Type} [Fintype M] [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {G : SimpleGraph V} {a : M → V} {X : M → Finset Ω} {d : V → ℕ}
    {u : Piece Ω V → ℝ}

theorem Pieces.compress (h : Pieces G a d X u) :
    ∃ y, Pieces G a d X y ∧ (∀ j, u j = 0 → y j = 0) ∧
      (LPBasis.supp y).card ≤ Fintype.card Ω + (hidden a).card ∧
      ∃ q, 0 < q ∧ q ≤ limit a ∧ Clears q y := by
  let r (v : ↥(hidden a)) := (d v.val:ℤ)
  let A (v : ↥(hidden a)) (j : Piece Ω V) : ℤ := if v.val ∈ j.2 then 1 else 0
  have ha (v j) : A v j = 0 ∨ A v j = 1 := by unfold A; split <;> simp
  have hf (w) : Feas A r w ↔ (∀ j, 0 ≤ w j) ∧
      ∀ v : ↥(hidden a), ∑ j ∈ univ.filter (fun j : Piece Ω V => v.val ∈ j.2), w j = d v.val := by
    simp [Feas,A,r,sum_filter]
  have hu := (hf u).mpr ⟨h.pos,fun v => h.cover v⟩
  have hb (o) : ∑ j ∈ univ.filter (fun j : Piece Ω V => j.1 = o), u j = ((1:ℕ):ℝ) := by
    simpa using h.unit o
  obtain ⟨y,hy,hm,hs,hn,hq⟩ := Blocks.all (z := fun _ => 1) hb hu ha
  simp only [Nat.cast_one] at hy
  simp only [ne_eq,one_ne_zero,not_false_eq_true,filter_true,card_univ,Fintype.card_coe] at hn hq
  obtain ⟨hp,hd⟩ := (hf y).mp hm
  have hsub (j) (hj : y j ≠ 0) := h.ok j (mt (hs j) hj)
  refine ⟨y,⟨hp,hsub,hy,fun v => ?_⟩,hs,hn,hq⟩
  by_cases hv : v ∈ univ.image a
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [piece_count (fun j hj => (hsub j hj).2) hy,h.count]
  exact hd ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩

noncomputable def pieceCount (u : Piece Ω V → ℝ) (o : Ω) :=
  ((LPBasis.supp u).filter fun j => j.1 = o).card

omit [Fintype M] [DecidableEq V] in
theorem total_pieces (u : Piece Ω V → ℝ) : ∑ o, pieceCount u o = (LPBasis.supp u).card := by
  exact (card_eq_sum_card_fiberwise (s := LPBasis.supp u) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)).symm

omit [Fintype M] in
theorem Pieces.positive (h : Pieces G a d X u) (o : Ω) : 0 < pieceCount u o := by
  have he := h.unit o
  rw [pieceCount,card_pos]
  by_contra hn
  have hz : ∑ j ∈ univ.filter (fun j : Piece Ω V => j.1 = o), u j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    by_contra hj'
    exact hn ⟨j,mem_filter.mpr ⟨by simp [LPBasis.supp,hj'],(mem_filter.mp hj).2⟩⟩
  exact one_ne_zero (he.symm.trans hz)

theorem Pieces.few (h : Pieces G a d X u)
    (hn : (LPBasis.supp u).card ≤ Fintype.card Ω + (hidden a).card) :
    (univ.filter fun o => 2 ≤ pieceCount u o).card ≤ (hidden a).card := by
  have he : ∑ o, (1 + if 2 ≤ pieceCount u o then 1 else 0 : ℕ) ≤
      ∑ o, pieceCount u o := by
    apply sum_le_sum
    intro i _
    have := h.positive i
    split <;> omega
  rw [sum_add_distrib,total_pieces] at he
  simpa using he.trans hn

theorem named_pieces (h : SplitPlan G a d (data X)) :
    ∃ y, Pieces G a d X y ∧ (LPBasis.supp y).card ≤ Fintype.card Ω + (hidden a).card ∧
      (univ.filter fun o => 2 ≤ pieceCount y o).card ≤ (hidden a).card ∧
      ∃ q, 0 < q ∧ q ≤ limit a ∧ Clears q y := by
  obtain ⟨u,hu⟩ := h.pieces
  obtain ⟨y,hy,_,hn,hq⟩ := hu.compress
  exact ⟨y,hy,hn,hy.few hn,hq⟩

end FracDenom.Tables
