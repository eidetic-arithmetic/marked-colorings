/-
Theorem C with the carry-save size: the polytope `A x ≤ c` is represented on
`O(1 + m + ∑ r, (b_r + L_r))` vertices, where `b_r` is the number of ones in the binary
expansions of the coefficients and right side of row `r`, and `L_r` is its bit length.

The row programs are glued along the coordinates as in `SparseProgram.lean`; the graph of
maximum degree four is the one of `exact_of_prog4`.
-/
import FracDenom.CarrySaveRow
import FracDenom.SectorDegree

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.CarrySave

open _root_.FracDenom.Count Lin Base3

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin m → ℤ) (c : R → ℤ)

/-- The number of ones in the binary expansions of the entries of a row. -/
def rowOnes (r : R) : ℕ := ∑ i, popcount (A r i).natAbs + popcount (c r).natAbs

lemma popcount_pos {a : ℕ} (h : a ≠ 0) : 1 ≤ popcount a := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    unfold popcount
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h), List.sum_cons]
    by_cases h2 : a / 2 = 0
    · omega
    · have := ih (a / 2) (by omega) h2
      unfold popcount at this; omega

lemma ones_row (r : R) : ones (rowA A r) (rowC c r) = rowOnes A c r := by
  have h := sum_support A r (fun i => popcount (A r i).natAbs) (fun i hi => by simp [hi, popcount])
  unfold ones rowOnes
  rw [← h]; rfl

lemma support_le_ones (r : R) : supportSize A r ≤ rowOnes A c r := by
  have h := sum_support A r (fun i => popcount (A r i).natAbs) (fun i hi => by simp [hi, popcount])
  unfold rowOnes
  rw [← h]
  refine le_trans ?_ (Nat.le_add_right _ _)
  calc supportSize A r = ∑ _j : Fin (supportSize A r), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      popcount_pos (Int.natAbs_ne_zero.2 (supportEnum A r j).property)

/-- **The polytope program of carry-save size.** -/
theorem polytopeProgram : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : Prog V)
    (v : Fin m → V), Function.Injective v ∧
    (∀ (s : ℝ) (u : V → ℝ), P.Sol s u → ∀ r, ∑ i, (A r i : ℝ) * u (v i) ≤ c r * s) ∧
    (∀ (s : ℕ) (z : Fin m → ℕ), (∀ i, z i ≤ s) → (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) →
      ∃ u : V → ℕ, P.Sol s u ∧ ∀ i, u (v i) = z i) ∧
    cost P ≤ 12 + 6 * m + 5421 * ∑ r, (rowOnes A c r + rowLength A c r) := by
  classical
  choose V i1 i2 P v port hport hs hc hcost using fun r => rowProgram (rowA A r) (rowC c r)
  let prt : ∀ r, V r → Option (Fin m) := fun r w => (port r w).map fun j => (supportEnum A r j).val
  have hv : ∀ r j, prt r (v r j) = some (supportEnum A r j).val := fun r j => by
    simp [prt, (hport r (v r j) j).2 rfl]
  refine ⟨GlueVar prt, inferInstance, inferInstance, glueProg prt P, Sum.inl, Sum.inl_injective, ?_, ?_, ?_⟩
  · intro s u hu r
    have h := hs r s _ (glue_sound prt P hu r)
    have he := sum_support A r (fun i => (A r i : ℝ) * u (Sum.inl i)) (fun i hi => by simp [hi])
    have hread : ∀ j, (u ∘ glueMap prt r) (v r j) = u (Sum.inl (supportEnum A r j).val) := by
      intro j; rw [Function.comp_apply, glueMap_some prt r _ _ (hv r j)]
    rw [← he]
    simpa only [rowA, rowC, hread] using h
  · intro s z hz hA
    choose a ha hpin using fun r => hc r s (fun j => z (supportEnum A r j).val) (fun j => hz _) (by
      have he := sum_support A r (fun i => A r i * (z i : ℤ)) (fun i hi => by simp [hi])
      change (∑ j : Fin (supportSize A r), A r (supportEnum A r j).val *
        (z (supportEnum A r j).val : ℤ)) ≤ c r * s
      rw [he]; exact hA r)
    refine glue_complete prt P z (fun i => ⟨Nat.zero_le _, hz i⟩) a ha ?_
    intro r w x h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [(hport r w j).1 hj]; exact hpin r j
  · have hg := glue_cost prt P
    rw [Fintype.card_fin] at hg
    refine hg.trans (Nat.add_le_add_left ?_ _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => (hcost r).trans ?_
    rw [ones_row, show len (rowA A r) (rowC c r) = bitLen (rowA A r) (rowC c r) + 1 from rfl,
      row_bitLen]
    have h1 := support_le_ones A c r
    have h2 : Nat.size (Mr A c r) ≤ rowLength A c r := le_max_right _ _
    have h3 : 1 ≤ rowLength A c r := le_max_left _ _
    omega

/-- **Theorem C, carry-save size.**  Every nonempty polytope `A x ≤ c` in the unit cube is
represented exactly, over the reals and at every integral scale, by a graph with `χ_f = 3` and
maximum degree at most four on `O(1 + m + ∑ r, (b_r + L_r))` vertices. -/
theorem polytope3_carrySave4 (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (A₀ : Finset W) (B : Fin m → Finset W),
      Exact A c G A₀ B ∧ DegLE G 4 ∧ A₀.card = 2 ∧
      (∀ i, (B i).card = 2 ∧ DegLE (joinAB G A₀ (B i)) 4) ∧
      Fintype.card W ≤ 33 * (12 + 6 * m + 5421 * ∑ r, (rowOnes A c r + rowLength A c r)) := by
  obtain ⟨V, i1, i2, P, v, -, hs, hc, hcost⟩ := polytopeProgram A c
  obtain ⟨W, j1, j2, G, A₀, B, h, hd, ha, hb, hN⟩ := exact_of_prog4 hne hbox P v
    (fun u hu r => by simpa [Poly.val] using hs 1 u hu r) (fun s _ z hz hA => hc s z hz hA)
  exact ⟨W, j1, j2, G, A₀, B, h, hd, ha, hb, hN.trans (Nat.mul_le_mul_left _ hcost)⟩

end FracDenom.CarrySave
