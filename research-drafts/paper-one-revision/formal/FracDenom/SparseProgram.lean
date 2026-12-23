/-
Sparse row compilation. Compress a row to its support, give it its own
bit length, and glue the existing one-row programs along the original
coordinates. No ripple-adder or slack proof is duplicated.
-/
import FracDenom.CountGlue
import FracDenom.LinearRowProgram

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Base3

open _root_.FracDenom.Count Lin

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
variable (A : R → Fin m → ℤ) (c : R → ℤ)

abbrev RowSupport (r : R) := {i : Fin m // A r i ≠ 0}

/-- Number of nonzero entries of a row. -/
def supportSize (r : R) : ℕ := Fintype.card (RowSupport A r)

/-- Enumerate exactly the nonzero coordinates; no ordering assumption. -/
noncomputable def supportEnum (r : R) : Fin (supportSize A r) ≃ RowSupport A r :=
  (Fintype.equivFin (RowSupport A r)).symm

noncomputable def rowA (r : R) : Unit → Fin (supportSize A r) → ℤ :=
  fun _ j => A r (supportEnum A r j).val

def rowC (r : R) : Unit → ℤ := fun _ => c r

/-- A sum whose terms vanish off the support can be evaluated in compressed
coordinates. This lemma applies equally to real, integral and size sums. -/
lemma sum_support {K : Type} [AddCommMonoid K] (r : R) (f : Fin m → K)
    (hf : ∀ i, A r i = 0 → f i = 0) :
    (∑ j : Fin (supportSize A r), f (supportEnum A r j).val) = ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ univ.filter (fun i => A r i ≠ 0), f i := by
      refine Finset.sum_bij (fun j _ => (supportEnum A r j).val) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (supportEnum A r j).property⟩
      · intro j _ j' _ h
        exact (supportEnum A r).injective (Subtype.ext h)
      · intro i hi
        let v : RowSupport A r := ⟨i, (Finset.mem_filter.1 hi).2⟩
        exact ⟨(supportEnum A r).symm v, Finset.mem_univ _,
          congrArg Subtype.val ((supportEnum A r).apply_symm_apply v)⟩
      · intro j _; rfl
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : A r i = 0 <;> simp [hi, hf i]

lemma supportSize_le (r : R) : supportSize A r ≤ m := by
  unfold supportSize
  exact (Fintype.card_le_of_injective
    (fun i : RowSupport A r => i.val) Subtype.val_injective).trans_eq (Fintype.card_fin _)

/-- The actual binary length of the compressed one-row instance is exactly
the binary length of the original row's absolute coefficient sum. -/
lemma row_bitLen (r : R) :
    bitLen (rowA A r) (rowC c r) = Nat.size (Mr A c r) := by
  have h := sum_support A r (fun i => (A r i).natAbs) (fun i hi => by simp [hi])
  unfold bitLen Mr
  simp [rowA, rowC, h]

/-- The paper's row length (even a zero row has length one). -/
def rowLength (r : R) : ℕ := max 1 (Nat.size (Mr A c r))

noncomputable abbrev RowVar (r : R) :=
  EV (LB (supportSize A r) Unit (len (rowA A r) (rowC c r)))
    (LG (supportSize A r) Unit (len (rowA A r) (rowC c r)))

/-- The only shared variables are the original coordinates. All constants,
slack digits, partial sums and auxiliary gadget variables are row-private. -/
noncomputable def rowPort (r : R) : RowVar A c r → Option (Fin m)
  | Sum.inl (Sum.inl j) => some (supportEnum A r j).val
  | _ => none

noncomputable def rowProg (r : R) : Prog (RowVar A c r) :=
  linProg (rowA A r) (rowC c r)

noncomputable abbrev SparseVar := GlueVar (rowPort A c)

noncomputable def sparseProg : Prog (SparseVar A c) :=
  glueProg (rowPort A c) (rowProg A c)

/-- Real soundness follows from one-row soundness, with no new algebra. -/
theorem sparseProg_sound {s : ℝ} {u : SparseVar A c → ℝ}
    (hu : (sparseProg A c).Sol s u) (r : R) :
    ∑ i, (A r i : ℝ) * u (Sum.inl i) ≤ c r * s := by
  have hr := glue_sound (rowPort A c) (rowProg A c) hu r
  have h := linProg_sound (rowA A r) (rowC c r) hr ()
  have he := sum_support A r (fun i => (A r i : ℝ) * u (Sum.inl i))
    (fun i hi => by simp [hi])
  have hread : ∀ j : Fin (supportSize A r),
      (u ∘ glueMap (rowPort A c) r) (Sum.inl (lx j)) =
        u (Sum.inl (supportEnum A r j).val) := by
    intro j
    rw [Function.comp_apply, glueMap_some (rowPort A c) r _ _ rfl]
  rw [← he]
  simpa only [rowA, rowC, hread] using h

/-- Integral completeness at exactly the original scale, by gluing the local
integral extensions. No division or rescaling is introduced. -/
theorem sparseProg_complete {s : ℕ} (z : Fin m → ℕ) (hz : ∀ i, z i ≤ s)
    (hA : ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) :
    ∃ u : SparseVar A c → ℕ, (sparseProg A c).Sol s u ∧
      ∀ i, u (Sum.inl i) = z i := by
  have hlocal : ∀ r, ∃ u : RowVar A c r → ℕ,
      (rowProg A c r).Sol s u ∧
        ∀ j, u (Sum.inl (lx j)) = z (supportEnum A r j).val := by
    intro r
    apply linProg_complete (rowA A r) (rowC c r)
    · exact fun j => hz _
    · intro t
      have he := sum_support A r (fun i => A r i * (z i : ℤ)) (fun i hi => by simp [hi])
      change (∑ j : Fin (supportSize A r), A r (supportEnum A r j).val *
        (z (supportEnum A r j).val : ℤ)) ≤ c r * s
      rw [he]
      exact hA r
  choose a ha hpin using hlocal
  refine glue_complete (rowPort A c) (rowProg A c) z
    (fun i => ⟨Nat.zero_le _, hz i⟩) a ha ?_
  intro r v x h
  rcases v with (b | d)
  · rcases b with (j | b)
    · have hx : (supportEnum A r j).val = x := Option.some.inj h
      simpa [hx] using hpin r j
    · simp [rowPort] at h
  · simp [rowPort] at h

/-- Exact additive bound in terms of local row lengths. -/
theorem sparseProg_cost_raw :
    cost (sparseProg A c) ≤ 12 + 6 * m + 6717 *
      ∑ r, (supportSize A r + 1) * (Nat.size (Mr A c r) + 2) := by
  have hg := glue_cost (rowPort A c) (rowProg A c)
  rw [Fintype.card_fin] at hg
  refine hg.trans (Nat.add_le_add_left ?_ _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => by
    simpa [rowProg, row_bitLen A c r] using linProg_cost_one (rowA A r) (rowC c r)

/-- The sparse bound stated in the paper, with the absolute-coefficient
sum's binary length rounded up to one. -/
theorem sparseProg_cost :
    cost (sparseProg A c) ≤ 12 + 6 * m + 20151 *
      ∑ r, (supportSize A r + 1) * rowLength A c r := by
  refine (sparseProg_cost_raw A c).trans ?_
  apply Nat.add_le_add_left
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hL : Nat.size (Mr A c r) + 2 ≤ 3 * rowLength A c r := by
    unfold rowLength
    have h1 := le_max_left 1 (Nat.size (Mr A c r))
    have h2 := le_max_right 1 (Nat.size (Mr A c r))
    omega
  calc
    _ ≤ 6717 * ((supportSize A r + 1) * (3 * rowLength A c r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL)
    _ = _ := by ring

/-- The previous dense constant is retained, not merely its order. -/
theorem sparseProg_cost_dense :
    cost (sparseProg A c) ≤
      33 * (m + 1) + 6717 * (Fintype.card R * (m + 1) * (bitLen A c + 2)) := by
  have hsum :
      (∑ r, (supportSize A r + 1) * (Nat.size (Mr A c r) + 2)) ≤
        ∑ r : R, (m + 1) * (bitLen A c + 2) := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hk := supportSize_le A r
    have hL : Nat.size (Mr A c r) ≤ bitLen A c := by
      apply Nat.size_le.mpr
      exact Mr_lt A c r
    exact Nat.mul_le_mul (Nat.add_le_add_right hk _) (Nat.add_le_add_right hL _)
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hsum
  have hsum' : (∑ r, (supportSize A r + 1) * (Nat.size (Mr A c r) + 2)) ≤
      Fintype.card R * (m + 1) * (bitLen A c + 2) := by
    simpa only [Nat.mul_assoc] using hsum
  exact (sparseProg_cost_raw A c).trans
    (Nat.add_le_add (by omega) (Nat.mul_le_mul_left 6717 hsum'))

end FracDenom.Base3
