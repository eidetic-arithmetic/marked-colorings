/-
Hadamard's inequality and the bound `q ≤ N^{N/2}`.

`abs_det_le_prod_norm`: for a real square matrix, `|det M| ≤ ∏ᵢ ‖Mᵢ‖₂`.  It is the volume-form
bound `Orientation.abs_volumeForm_apply_le` of Mathlib (Gram–Schmidt), read in the standard
orthonormal basis of `ℝⁿ`.  For a `0/1` matrix of order `c` each row has norm at most `√c`, so
`(det M)² ≤ c^c` (`det_sq_le_of_zero_one`).
-/
import FracDenom.Prelude

open Finset

namespace FracDenom

/-- **Hadamard's inequality.** -/
theorem abs_det_le_prod_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ i, Real.sqrt (∑ j, M i j ^ 2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let o := b.toBasis.orientation
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (M i)
  have h1 := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b v] at h1
  have h2 : b.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  rw [h2] at h1
  refine h1.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  rw [EuclideanSpace.norm_eq]
  simp [v, Real.norm_eq_abs, sq_abs]

/-- Hadamard's inequality for any finite index type. -/
theorem abs_det_le_prod_norm' {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    |M.det| ≤ ∏ i, Real.sqrt (∑ j, M i j ^ 2) := by
  let e := Fintype.equivFin ι
  have h := abs_det_le_prod_norm (Matrix.reindex e e M)
  rw [Matrix.det_reindex_self] at h
  refine h.trans (le_of_eq ?_)
  rw [← e.symm.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [← e.symm.sum_comp]
  simp

/-- **A `0/1` matrix of order `c` has `(det M)² ≤ c^c`.** -/
theorem det_sq_le_of_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) : M.det ^ 2 ≤ (Fintype.card ι : ℤ) ^ Fintype.card ι := by
  set c := Fintype.card ι
  let MR := (Int.castRingHom ℝ).mapMatrix M
  have hdet : MR.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
  have hrow : ∀ i, ∑ j, MR i j ^ 2 ≤ c := fun i => by
    calc ∑ j, MR i j ^ 2 ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          rcases hM i j with h | h <;> simp [MR, h]
      _ = c := by simp [c]
  have hp : ∏ i, Real.sqrt (∑ j, MR i j ^ 2) ≤ ∏ _i : ι, Real.sqrt c := by
    gcongr with i; exact hrow i
  have h := (abs_det_le_prod_norm' MR).trans hp
  rw [Finset.prod_const, Finset.card_univ, hdet] at h
  have h2 : ((M.det : ℝ)) ^ 2 ≤ (c : ℝ) ^ c := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)] at this
    exact this
  exact_mod_cast h2

end FracDenom
