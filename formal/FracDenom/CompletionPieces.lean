/-
Individual symbols of a fractional completion. Each symbol has
unit mass. Its pieces must all agree on the marked vertices.
-/
import FracDenom.CompletionPoint

open Finset SimpleGraph
namespace FracDenom.Tables

variable {M V Ω : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V} {a : M → V}
    {X : M → Finset Ω} {d : V → ℕ}

abbrev Piece (Ω V : Type) := Ω × Finset V

structure Pieces (G : SimpleGraph V) (a : M → V) (d : V → ℕ)
    (X : M → Finset Ω) (u : Piece Ω V → ℝ) : Prop where
  pos : ∀ j, 0 ≤ u j
  ok : ∀ j, u j ≠ 0 → G.IsIndepSet (j.2 : Set V) ∧ bits a j.2 = membership X j.1
  unit : ∀ o, ∑ j ∈ univ.filter (fun j : Piece Ω V => j.1 = o), u j = 1
  cover : ∀ v, ∑ j ∈ univ.filter (fun j : Piece Ω V => v ∈ j.2), u j = d v

omit [Fintype M] [DecidableEq M] [DecidableEq V] in
theorem symbol_total (u : Piece Ω V → ℝ) (o : Ω) :
    ∑ j ∈ univ.filter (fun j : Piece Ω V => j.1 = o), u j = ∑ I, u (o,I) := by
  rw [sum_filter,Fintype.sum_prod_type,sum_comm]
  simp

omit [Fintype M] [DecidableEq M] [DecidableEq Ω] in
theorem piece_total (u : Piece Ω V → ℝ) (v : V) :
    ∑ j ∈ univ.filter (fun j : Piece Ω V => v ∈ j.2), u j =
      load (fun I => ∑ o, u (o,I)) v := by
  simp only [load,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [ite_sum_zero]

omit [DecidableEq M] in
theorem SplitPlan.pieces (h : SplitPlan G a d (data X)) :
    ∃ u, Pieces G a d X u := by
  obtain ⟨w,hp,hw,hd,hx⟩ := h
  let u (j : Piece Ω V) := if bits a j.2 = membership X j.1 then
      w j.2 / data X (bits a j.2) else 0
  have hs (I) : ∑ o, u (o,I) = w I := by
    have he (o : Ω) : u (o,I) =
        if membership X o = bits a I then w I / data X (bits a I) else 0 := by
      simp [u,eq_comm]
    simp_rw [he]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change (data X (bits a I):ℝ)*(w I / data X (bits a I)) = w I
    by_cases h : data X (bits a I) = 0
    · have hh := hx (bits a I)
      rw [h,Nat.cast_zero] at hh
      have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hh I
        (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      simp [hz]
    exact mul_div_cancel₀ _ (by exact_mod_cast h)
  refine ⟨u,fun j => ?_,?_,fun o => ?_,fun v => ?_⟩
  · unfold u; split
    · exact div_nonneg (hp _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro j hj
    have he : bits a j.2 = membership X j.1 := by
      by_contra hn; exact hj (by simp [u,hn])
    exact ⟨by by_contra h; exact hj (by simp [u,hw _ h]),he⟩
  · have hh (I : Finset V) : u (o,I) = if bits a I = membership X o then
        w I / data X (membership X o) else 0 := by
      by_cases he : bits a I = membership X o <;> simp [u,he]
    rw [symbol_total]
    simp_rw [hh]
    rw [← sum_filter,← sum_div]
    change observe a w (membership X o) / data X (membership X o) = 1
    have hz : 0 < data X (membership X o) := card_pos.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [hx,div_self (by positivity)]
  · rw [piece_total]
    simp_rw [hs,hd]

variable {u : Piece Ω V → ℝ}

omit [Fintype M] [DecidableEq M] in
theorem piece_count (h : ∀ j, u j ≠ 0 → bits a j.2 = membership X j.1)
    (hn : ∀ o, ∑ j ∈ univ.filter (fun j : Piece Ω V => j.1 = o), u j = 1) (i : M) :
    ∑ j ∈ univ.filter (fun j : Piece Ω V => a i ∈ j.2), u j = (X i).card := by
  have he (o : Ω) (I : Finset V) :
      (if a i ∈ I then u (o,I) else 0) = if o ∈ X i then u (o,I) else 0 := by
    by_cases hn : u (o,I) = 0
    · simp [hn]
    have hh : a i ∈ I ↔ o ∈ X i := by
      simpa [bits,membership] using Bool.eq_iff_iff.mp (congrFun (h (o,I) hn) i)
    simp [hh]
  have ht (o) : ∑ I, u (o,I) = 1 := (symbol_total u o).symm.trans (hn o)
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [he,← ite_sum_zero,ht]
  simp

omit [Fintype M] [DecidableEq M] in
theorem Pieces.count (h : Pieces G a d X u) (i : M) : (X i).card = d (a i) := by
  have he := (piece_count (fun j hj => (h.ok j hj).2) h.unit i).symm.trans (h.cover _)
  exact_mod_cast he

end FracDenom.Tables
