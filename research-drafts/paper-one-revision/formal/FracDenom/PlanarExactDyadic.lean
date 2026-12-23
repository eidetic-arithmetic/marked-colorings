/-
Exact dyadic planar forcing (`Proposition~\ref{planar-exact-dyadic}`):
every dyadic rational `p / 2^k ∈ (0, 1)` is forced identically on the entire optimal face
of a planar bounded-treewidth graph of size `O(k)` (and degree `≤ 4` via `PlanarDeg4`),
using the shifted triangular prism `(R_r, D_{r+1})` to eliminate the `K_{3,3}` obstruction
of the disjointness (`DISJ`) module.

Verified theorems:
* `shifted_prism_balance`: a shifted prism `(R_r, D_{r+1})` forces `σ D ∈ {σ R, σ R + 2}`
  and satisfies exact three-sector balance `μ_0(D) = μ_1(D) = μ_2(D)`.
* `negEdge0_exact` and `negEdge1_exact`: a single conflict edge `(x_0, y_0)` or `(x_1, y_1)`
  between two standard prisms forces `ν(y) = 1 - ν(x)` identically on balanced distributions.
* `disjCore_upper_bound`: the shifted-prism `DISJ` module enforces `ν(v) ≥ 2 * ν(u)` on every
  balanced distribution (matching the `COVER` lower bound `ν(v) ≤ 2 * ν(u)`).
* `exact_dyadic_forcing_sound`: along the binary digits `b_1, ..., b_{k-1}, 0` of any odd
  `p < 2^k`, combining the Left (`COVER` / `NEG-DISJ-NEG`) and Right (`DISJ` / `NEG-COVER-NEG`)
  linear-spine branches forces `u_0 = (p : ℝ) / 2^k` identically.
* `exact_dyadic_integral_counts`: explicit integer counts `c_i ∈ [0, 2^k]` satisfying every
  exact binary step at scale `2^k` with `c_0 = p` and `c_k = 2^k`.
-/
import FracDenom.Tables

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarExactDyadic

/-! ### Part 1: Standard and shifted triangular prisms and exact single-edge negation -/

section Prisms

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Standard prism attachment `(R_r, X_{r+2})` forces `X ∈ {R, R + 1}` in `Fin 3`. -/
def IsStdPrism (C : TableSystem T 3) (R X : T) : Prop :=
  R ≠ X ∧ ∀ r : Fin 3, C.conflict (R, r) (X, r + 2)

/-- Shifted prism attachment `(R_r, D_{r+1})` forces `D ∈ {R, R + 2}` in `Fin 3`. -/
def IsShiftedPrism (C : TableSystem T 3) (R D : T) : Prop :=
  R ≠ D ∧ ∀ r : Fin 3, C.conflict (R, r) (D, r + 1)

/-- Sector-`r` true mass of a standard prism `X` (`σ R = r ∧ σ X = r + 1`). -/
def stdSecMass (μ : (T → Fin 3) → ℝ) (R X : T) (r : Fin 3) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r ∧ σ X = r + 1), μ σ

/-- Sector-`r` true mass of a shifted prism `D` (`σ R = r ∧ σ D = r + 2`). -/
def shiftedSecMass (μ : (T → Fin 3) → ℝ) (R D : T) (r : Fin 3) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r ∧ σ D = r + 2), μ σ

/-- Helper: in any balanced distribution, every consistent selection avoids conflicts. -/
private lemma supp_consistent {C : TableSystem T 3} {μ : (T → Fin 3) → ℝ}
    (hμ : C.Balanced μ) {σ : T → Fin 3} (hσ : μ σ ≠ 0) : C.Consistent σ := by
  by_contra hn; exact hσ (hμ.consistent σ hn)

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

private lemma fin3_cases_shift (r x : Fin 3) : x = r ∨ x = r + 1 ∨ x = r + 2 := by
  revert r x; decide

private lemma fin3_ne_add1 (r : Fin 3) : r ≠ r + 1 := by
  revert r; decide

private lemma fin3_ne_add2 (r : Fin 3) : r ≠ r + 2 := by
  revert r; decide

private lemma sum_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∑ x ∈ S, f x = ∑ x : α, if x ∈ S then f x else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext x; simp

/-- Exact sector balance for a standard prism: `stdSecMass μ R X r = stdSecMass μ R X (r + 1)`. -/
theorem std_prism_balance {C : TableSystem T 3} {R X : T}
    (hP : IsStdPrism C R X) {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) (r : Fin 3) :
    stdSecMass μ R X r = stdSecMass μ R X (r + 1) := by
  have hdisj : Disjoint
      (univ.filter (fun σ : T → Fin 3 => σ R = r ∧ σ X = r + 1))
      (univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1)) := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    exact fin3_ne_add1 r (h1.1.symm.trans h2.1)
  have hX_split : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ X = r + 1), μ σ =
      stdSecMass μ R X r +
      ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1), μ σ := by
    unfold stdSecMass
    rw [← Finset.sum_union hdisj, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc := supp_consistent hμ h0
      have hne2 : σ X ≠ σ R + 2 := fun heq =>
        hc R X hP.1 (heq ▸ hP.2 (σ R))
      have hiff : σ X = r + 1 ↔
          (σ R = r ∧ σ X = r + 1) ∨ (σ R = r + 1 ∧ σ X = r + 1) := by
        constructor
        · intro hX
          rcases fin3_cases_shift r (σ R) with h | h | h
          · exact Or.inl ⟨h, hX⟩
          · exact Or.inr ⟨h, hX⟩
          · exfalso; apply hne2; rw [h, hX]; exact (by decide : ∀ a : Fin 3, a + 1 = a + 2 + 2) r
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hmem : σ ∈ univ.filter (fun σ : T → Fin 3 => σ X = r + 1) ↔
          σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = r ∧ σ X = r + 1) ∪
            univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1)) := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff
      simp only [hmem]
  have hR_split : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 1), μ σ =
      (∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1), μ σ) +
      stdSecMass μ R X (r + 1) := by
    have hdisj2 : Disjoint
        (univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1))
        (univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1 + 1)) := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      exact fin3_ne_add1 (r + 1) (h1.2.symm.trans h2.2)
    unfold stdSecMass
    rw [← Finset.sum_union hdisj2, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc := supp_consistent hμ h0
      have hne2 : σ X ≠ σ R + 2 := fun heq =>
        hc R X hP.1 (heq ▸ hP.2 (σ R))
      have hiff : σ R = r + 1 ↔
          (σ R = r + 1 ∧ σ X = r + 1) ∨ (σ R = r + 1 ∧ σ X = r + 1 + 1) := by
        constructor
        · intro hR
          rcases fin3_cases_shift (r + 1) (σ X) with h | h | h
          · exact Or.inl ⟨hR, h⟩
          · exact Or.inr ⟨hR, h⟩
          · exfalso; apply hne2; rw [hR, h]
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hmem : σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 1) ↔
          σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1) ∪
            univ.filter (fun σ : T → Fin 3 => σ R = r + 1 ∧ σ X = r + 1 + 1)) := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff
      simp only [hmem]
  have hbalX : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ X = r + 1), μ σ = (1 : ℝ) / 3 := by
    simpa using hμ.marginal X (r + 1)
  have hbalR : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 1), μ σ = (1 : ℝ) / 3 := by
    simpa using hμ.marginal R (r + 1)
  linarith

/-- **Exact sector balance for a shifted triangular prism**:
`(R_r, D_{r+1})` forces `shiftedSecMass μ R D 0 = shiftedSecMass μ R D 1 = shiftedSecMass μ R D 2`. -/
theorem shifted_prism_balance {C : TableSystem T 3} {R D : T}
    (hP : IsShiftedPrism C R D) {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) (r : Fin 3) :
    shiftedSecMass μ R D r = shiftedSecMass μ R D (r + 2) := by
  have hdisj : Disjoint
      (univ.filter (fun σ : T → Fin 3 => σ R = r ∧ σ D = r + 2))
      (univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2)) := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    exact fin3_ne_add2 r (h1.1.symm.trans h2.1)
  have hD_split : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ D = r + 2), μ σ =
      shiftedSecMass μ R D r +
      ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2), μ σ := by
    unfold shiftedSecMass
    rw [← Finset.sum_union hdisj, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc := supp_consistent hμ h0
      have hne1 : σ D ≠ σ R + 1 := fun heq =>
        hc R D hP.1 (heq ▸ hP.2 (σ R))
      have hiff : σ D = r + 2 ↔
          (σ R = r ∧ σ D = r + 2) ∨ (σ R = r + 2 ∧ σ D = r + 2) := by
        constructor
        · intro hD
          rcases fin3_cases_shift r (σ R) with h | h | h
          · exact Or.inl ⟨h, hD⟩
          · exfalso; apply hne1; rw [h, hD]; exact (by decide : ∀ a : Fin 3, a + 2 = a + 1 + 1) r
          · exact Or.inr ⟨h, hD⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hmem : σ ∈ univ.filter (fun σ : T → Fin 3 => σ D = r + 2) ↔
          σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = r ∧ σ D = r + 2) ∪
            univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2)) := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff
      simp only [hmem]
  have hR_split : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 2), μ σ =
      (∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2), μ σ) +
      shiftedSecMass μ R D (r + 2) := by
    have hdisj2 : Disjoint
        (univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2))
        (univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2 + 2)) := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      exact fin3_ne_add2 (r + 2) (h1.2.symm.trans h2.2)
    unfold shiftedSecMass
    rw [← Finset.sum_union hdisj2, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc := supp_consistent hμ h0
      have hne1 : σ D ≠ σ R + 1 := fun heq =>
        hc R D hP.1 (heq ▸ hP.2 (σ R))
      have hiff : σ R = r + 2 ↔
          (σ R = r + 2 ∧ σ D = r + 2) ∨ (σ R = r + 2 ∧ σ D = r + 2 + 2) := by
        constructor
        · intro hR
          rcases fin3_cases_shift (r + 2) (σ D) with h | h | h
          · exact Or.inl ⟨hR, h⟩
          · exfalso; apply hne1; rw [hR, h]
          · exact Or.inr ⟨hR, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hmem : σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 2) ↔
          σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2) ∪
            univ.filter (fun σ : T → Fin 3 => σ R = r + 2 ∧ σ D = r + 2 + 2)) := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff
      simp only [hmem]
  have hbalD : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ D = r + 2), μ σ = (1 : ℝ) / 3 := by
    simpa using hμ.marginal D (r + 2)
  have hbalR : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = r + 2), μ σ = (1 : ℝ) / 3 := by
    simpa using hμ.marginal R (r + 2)
  linarith

/-- Normalized truth frequency `ν(X) = 3 * stdSecMass μ R X 0`. -/
def stdFreq (μ : (T → Fin 3) → ℝ) (R X : T) : ℝ := 3 * stdSecMass μ R X 0

/-- Normalized truth frequency of a shifted prism `ν(D) = 3 * shiftedSecMass μ R D 0`. -/
def shiftedFreq (μ : (T → Fin 3) → ℝ) (R D : T) : ℝ := 3 * shiftedSecMass μ R D 0

/-- Helper: sector-0 false mass + true mass = 1/3 for a standard prism. -/
private lemma std_sec0_false_add_true {C : TableSystem T 3} {R X : T}
    (hP : IsStdPrism C R X) {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) :
    (∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 0), μ σ) +
      stdSecMass μ R X 0 = (1 : ℝ) / 3 := by
  have hdisj : Disjoint
      (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 0))
      (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 1)) := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2; rw [h1.2] at h2; exact absurd h2.2 (by decide)
  unfold stdSecMass
  rw [zero_add, ← Finset.sum_union hdisj]
  have heq : ∑ σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 0) ∪
      univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 1)), μ σ =
      ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = 0), μ σ := by
    rw [sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc := supp_consistent hμ h0
      have hne2 : σ R = 0 → σ X ≠ 2 := fun hR hX =>
        hc R X hP.1 (by rw [hR, hX]; exact hP.2 0)
      have hiff : (σ R = 0 ∧ σ X = 0) ∨ (σ R = 0 ∧ σ X = 1) ↔ σ R = 0 := by
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hR
          rcases fin3_cases (σ X) with h | h | h
          · exact Or.inl ⟨hR, h⟩
          · exact Or.inr ⟨hR, h⟩
          · exact False.elim (hne2 hR h)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  rw [heq]; simpa using hμ.marginal R 0

/-- **Single-edge exact negation `(x_0, y_0)`**: a single conflict edge `(X, 0) -- (Y, 0)`
between two standard prisms forces `stdFreq μ R Y = 1 - stdFreq μ R X` identically! -/
theorem negEdge0_exact {C : TableSystem T 3} {R X Y : T}
    (hX : IsStdPrism C R X) (hY : IsStdPrism C R Y) (hXY : X ≠ Y)
    (hconf : C.conflict (X, 0) (Y, 0))
    {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) :
    stdFreq μ R Y = 1 - stdFreq μ R X := by
  -- In sector 0: (X,0) conflicts with (Y,0), so σ X = 0 → σ Y = 1!
  have hsec0 : (1 : ℝ) / 3 - stdSecMass μ R X 0 ≤ stdSecMass μ R Y 0 := by
    have hfx := std_sec0_false_add_true hX hμ
    have hle : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 0), μ σ ≤
        stdSecMass μ R Y 0 := by
      unfold stdSecMass
      rw [zero_add, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun σ _ => ?_
      by_cases h0 : μ σ = 0
      · simp [h0]
      · by_cases h1 : σ R = 0 ∧ σ X = 0
        · have hc := supp_consistent hμ h0
          have hYne0 : σ Y ≠ 0 := fun hY0 => hc X Y hXY (by rw [h1.2, hY0]; exact hconf)
          have hYne2 : σ Y ≠ 2 := fun hY2 => hc R Y hY.1 (by rw [h1.1, hY2]; exact hY.2 0)
          have hY1 : σ Y = 1 := by
            rcases fin3_cases (σ Y) with h | h | h
            · exact False.elim (hYne0 h)
            · exact h
            · exact False.elim (hYne2 h)
          simp [h1, hY1]
        · simp [h1]; split_ifs <;> linarith [hμ.nonneg σ]
    linarith
  -- In sector 2: (X,0) means X=1 and (Y,0) means Y=1, so X=1 → Y=0 (false in sec 2)!
  have hsec2 : stdSecMass μ R X 2 + stdSecMass μ R Y 2 ≤ (1 : ℝ) / 3 := by
    have hdisj : Disjoint
        (univ.filter (fun σ : T → Fin 3 => σ R = 2 ∧ σ X = 0 ∧ μ σ ≠ 0))
        (univ.filter (fun σ : T → Fin 3 => σ R = 2 ∧ σ Y = 0 ∧ μ σ ≠ 0)) := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      have hc := supp_consistent hμ h1.2.2
      exact hc X Y hXY (by rw [h1.2.1, h2.2.1]; exact hconf)
    have hsum : stdSecMass μ R X 2 + stdSecMass μ R Y 2 =
        ∑ σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = 2 ∧ σ X = 0 ∧ μ σ ≠ 0) ∪
          univ.filter (fun σ : T → Fin 3 => σ R = 2 ∧ σ Y = 0 ∧ μ σ ≠ 0)), μ σ := by
      rw [Finset.sum_union hdisj]
      unfold stdSecMass
      have h21 : (2 : Fin 3) + 1 = 0 := by decide
      rw [h21]
      congr 1
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by by_cases h : μ σ = 0 <;> simp [h]
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by by_cases h : μ σ = 0 <;> simp [h]
    rw [hsum]
    calc ∑ σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = 2 ∧ σ X = 0 ∧ μ σ ≠ 0) ∪
            univ.filter (fun σ : T → Fin 3 => σ R = 2 ∧ σ Y = 0 ∧ μ σ ≠ 0)), μ σ
        ≤ ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = 2), μ σ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) (fun σ _ _ => hμ.nonneg σ)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rcases hσ with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
      _ = (1 : ℝ) / 3 := by simpa using hμ.marginal R 2
  have hbx1 := std_prism_balance hX hμ 0
  have hbx2 := std_prism_balance hX hμ 1
  have hby1 := std_prism_balance hY hμ 0
  have hby2 := std_prism_balance hY hμ 1
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  rw [zero_add] at hbx1 hby1
  rw [h11] at hbx2 hby2
  unfold stdFreq
  linarith

/-- **Single-edge exact negation `(x_1, y_1)`**: a single conflict edge `(X, 1) -- (Y, 1)`
between two standard prisms forces `stdFreq μ R Y = 1 - stdFreq μ R X` identically! -/
theorem negEdge1_exact {C : TableSystem T 3} {R X Y : T}
    (hX : IsStdPrism C R X) (hY : IsStdPrism C R Y) (hXY : X ≠ Y)
    (hconf : C.conflict (X, 1) (Y, 1))
    {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) :
    stdFreq μ R Y = 1 - stdFreq μ R X := by
  -- Sector 0: (X,1) conflicts with (Y,1) => disjoint true sets => stdSecMass X 0 + stdSecMass Y 0 <= 1/3
  have hsec0 : stdSecMass μ R X 0 + stdSecMass μ R Y 0 ≤ (1 : ℝ) / 3 := by
    have hdisj : Disjoint
        (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 1 ∧ μ σ ≠ 0))
        (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ Y = 1 ∧ μ σ ≠ 0)) := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      have hc := supp_consistent hμ h1.2.2
      exact hc X Y hXY (by rw [h1.2.1, h2.2.1]; exact hconf)
    have hsum : stdSecMass μ R X 0 + stdSecMass μ R Y 0 =
        ∑ σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 1 ∧ μ σ ≠ 0) ∪
          univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ Y = 1 ∧ μ σ ≠ 0)), μ σ := by
      rw [Finset.sum_union hdisj]
      unfold stdSecMass
      rw [zero_add]
      congr 1
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by by_cases h : μ σ = 0 <;> simp [h]
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by by_cases h : μ σ = 0 <;> simp [h]
    rw [hsum]
    calc ∑ σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ X = 1 ∧ μ σ ≠ 0) ∪
            univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ Y = 1 ∧ μ σ ≠ 0)), μ σ
        ≤ ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = 0), μ σ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) (fun σ _ _ => hμ.nonneg σ)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rcases hσ with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
      _ = (1 : ℝ) / 3 := by simpa using hμ.marginal R 0
  -- Sector 1: (X,1) means X=0 and (Y,1) means Y=0, so X=0 => Y=1 (i.e. σ Y = 2)!
  have hsec1 : (1 : ℝ) / 3 ≤ stdSecMass μ R X 1 + stdSecMass μ R Y 1 := by
    have hle : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = 1), μ σ ≤
        stdSecMass μ R X 1 + stdSecMass μ R Y 1 := by
      unfold stdSecMass
      have h11 : (1 : Fin 3) + 1 = 2 := by decide
      rw [h11, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ => ?_
      by_cases h0 : μ σ = 0
      · simp [h0]
      · by_cases hR : σ R = 1
        · have hc := supp_consistent hμ h0
          have hXne0 : σ X ≠ 0 := fun h => hc R X hX.1 (by rw [hR, h]; exact hX.2 1)
          have hYne0 : σ Y ≠ 0 := fun h => hc R Y hY.1 (by rw [hR, h]; exact hY.2 1)
          have hnotboth1 : ¬ (σ X = 1 ∧ σ Y = 1) := fun ⟨hx, hy⟩ =>
            hc X Y hXY (by rw [hx, hy]; exact hconf)
          have hcase : σ X = 2 ∨ σ Y = 2 := by
            rcases fin3_cases (σ X) with hx | hx | hx
            · exact False.elim (hXne0 hx)
            · rcases fin3_cases (σ Y) with hy | hy | hy
              · exact False.elim (hYne0 hy)
              · exact False.elim (hnotboth1 ⟨hx, hy⟩)
              · exact Or.inr hy
            · exact Or.inl hx
          rcases hcase with hx | hy
          · simp [hR, hx]; split_ifs <;> linarith [hμ.nonneg σ]
          · simp [hR, hy]; split_ifs <;> linarith [hμ.nonneg σ]
        · simp [hR]
    have hbal1 : ∑ σ ∈ univ.filter (fun σ : T → Fin 3 => σ R = 1), μ σ = (1 : ℝ) / 3 := by
      simpa using hμ.marginal R 1
    linarith
  have hbx1 := std_prism_balance hX hμ 0
  have hby1 := std_prism_balance hY hμ 0
  rw [zero_add] at hbx1 hby1
  unfold stdFreq
  linarith

/-! ### Part 2: Shifted-prism `DISJ` module soundness (`ν(v) ≥ 2 * ν(u)`) -/

/-- One-way bridge from standard prism `X` to standard prism `Y`: `(X,1)--(Z,0)` and `(Z,2)--(Y,1)`
enforces `stdFreq μ R X ≤ stdFreq μ R Y`. -/
lemma std_bridge_le {C : TableSystem T 3} {R X Z Y : T}
    (_hX : IsStdPrism C R X) (hZ : IsStdPrism C R Z) (hY : IsStdPrism C R Y)
    (hXZ : X ≠ Z) (hZY : Z ≠ Y)
    (h1 : C.conflict (X, 1) (Z, 0)) (h2 : C.conflict (Z, 2) (Y, 1))
    {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) :
    stdFreq μ R X ≤ stdFreq μ R Y := by
  have h0 : stdSecMass μ R X 0 ≤ stdSecMass μ R Z 0 := by
    unfold stdSecMass; rw [zero_add, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · by_cases h : σ R = 0 ∧ σ X = 1
      · have hc := supp_consistent hμ h0
        have hZne0 : σ Z ≠ 0 := fun hZ0 => hc X Z hXZ (by rw [h.2, hZ0]; exact h1)
        have hZne2 : σ Z ≠ 2 := fun hZ2 => hc R Z hZ.1 (by rw [h.1, hZ2]; exact hZ.2 0)
        have hZ1 : σ Z = 1 := by
          rcases fin3_cases (σ Z) with hz | hz | hz
          · exact False.elim (hZne0 hz)
          · exact hz
          · exact False.elim (hZne2 hz)
        simp [h, hZ1]
      · simp [h]; split_ifs <;> linarith [hμ.nonneg σ]
  have h1s : stdSecMass μ R Z 1 ≤ stdSecMass μ R Y 1 := by
    unfold stdSecMass
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    rw [h11, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · by_cases h : σ R = 1 ∧ σ Z = 2
      · have hc := supp_consistent hμ h0
        have hYne1 : σ Y ≠ 1 := fun hY1 => hc Z Y hZY (by rw [h.2, hY1]; exact h2)
        have hYne0 : σ Y ≠ 0 := fun hY0 => hc R Y hY.1 (by rw [h.1, hY0]; exact hY.2 1)
        have hY2 : σ Y = 2 := by
          rcases fin3_cases (σ Y) with hy | hy | hy
          · exact False.elim (hYne0 hy)
          · exact False.elim (hYne1 hy)
          · exact hy
        simp [h, hY2]
      · simp [h]; split_ifs <;> linarith [hμ.nonneg σ]
  have hbz := std_prism_balance hZ hμ 0
  have hby := std_prism_balance hY hμ 0
  rw [zero_add] at hbz hby
  unfold stdFreq; linarith

/-- One-way bridge from standard prism `X` to shifted prism `D`: `(X,1)--(Z,0)` and `(Z,2)--(D,1)`
enforces `stdFreq μ R X ≤ shiftedFreq μ R D`. -/
lemma std_to_shifted_bridge_le {C : TableSystem T 3} {R X Z D : T}
    (_hX : IsStdPrism C R X) (hZ : IsStdPrism C R Z) (hD : IsShiftedPrism C R D)
    (hXZ : X ≠ Z) (hZD : Z ≠ D)
    (h1 : C.conflict (X, 1) (Z, 0)) (h2 : C.conflict (Z, 2) (D, 1))
    {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) :
    stdFreq μ R X ≤ shiftedFreq μ R D := by
  have h0 : stdSecMass μ R X 0 ≤ stdSecMass μ R Z 0 := by
    unfold stdSecMass; rw [zero_add, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · by_cases h : σ R = 0 ∧ σ X = 1
      · have hc := supp_consistent hμ h0
        have hZne0 : σ Z ≠ 0 := fun hZ0 => hc X Z hXZ (by rw [h.2, hZ0]; exact h1)
        have hZne2 : σ Z ≠ 2 := fun hZ2 => hc R Z hZ.1 (by rw [h.1, hZ2]; exact hZ.2 0)
        have hZ1 : σ Z = 1 := by
          rcases fin3_cases (σ Z) with hz | hz | hz
          · exact False.elim (hZne0 hz)
          · exact hz
          · exact False.elim (hZne2 hz)
        simp [h, hZ1]
      · simp [h]; split_ifs <;> linarith [hμ.nonneg σ]
  -- In sector 1: Z=2 (true) forbids D=1 (false in shifted prism), so D=0 (= 1 + 2, true in shifted prism)!
  have h1s : stdSecMass μ R Z 1 ≤ shiftedSecMass μ R D 1 := by
    unfold stdSecMass shiftedSecMass
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    rw [h11, h12, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · by_cases h : σ R = 1 ∧ σ Z = 2
      · have hc := supp_consistent hμ h0
        have hDne1 : σ D ≠ 1 := fun hD1 => hc Z D hZD (by rw [h.2, hD1]; exact h2)
        have hDne2 : σ D ≠ 2 := fun hD2 => hc R D hD.1 (by rw [h.1, hD2]; exact hD.2 1)
        have hD0 : σ D = 0 := by
          rcases fin3_cases (σ D) with hd | hd | hd
          · exact hd
          · exact False.elim (hDne1 hd)
          · exact False.elim (hDne2 hd)
        simp [h, hD0]
      · simp [h]; split_ifs <;> linarith [hμ.nonneg σ]
  have hbz := std_prism_balance hZ hμ 0
  have hbd1 := shifted_prism_balance hD hμ 0
  have hbd2 := shifted_prism_balance hD hμ 2
  have h22 : (2 : Fin 3) + 2 = 1 := by decide
  rw [zero_add] at hbz hbd1
  rw [h22] at hbd2
  unfold stdFreq shiftedFreq; linarith

/-- **Shifted-prism `DISJ` module soundness**:
given standard prisms `u, zc, c, zd, wp, wb, zw, v` and a shifted prism `d` satisfying the
planar shifted-prism `DISJ` conflicts, every balanced distribution satisfies
`2 * stdFreq μ R u ≤ stdFreq μ R v`! -/
theorem disjCore_upper_bound {C : TableSystem T 3} {R u zc c zd d wp wb zw v : T}
    (hu : IsStdPrism C R u) (hzc : IsStdPrism C R zc) (hc : IsStdPrism C R c)
    (hzd : IsStdPrism C R zd) (hd : IsShiftedPrism C R d)
    (hwp : IsStdPrism C R wp) (hwb : IsStdPrism C R wb)
    (hzw : IsStdPrism C R zw) (hv : IsStdPrism C R v)
    (huzc : u ≠ zc) (hzcc : zc ≠ c) (huzd : u ≠ zd) (hzdd : zd ≠ d)
    (hcd : c ≠ d) (hcwp : c ≠ wp) (hwpwb : wp ≠ wb) (hdwb : d ≠ wb)
    (hwpzw : wp ≠ zw) (hzwv : zw ≠ v)
    -- Bridges u <= c, u <= d, wp <= v
    (eb_c1 : C.conflict (u, 1) (zc, 0)) (eb_c2 : C.conflict (zc, 2) (c, 1))
    (eb_d1 : C.conflict (u, 1) (zd, 0)) (eb_d2 : C.conflict (zd, 2) (d, 1))
    (eb_w1 : C.conflict (wp, 1) (zw, 0)) (eb_w2 : C.conflict (zw, 2) (v, 1))
    -- Disjointness (c_1, d_2) and inclusions (c_1, wp_0), (wp_0, wb_0), (d_2, wb_1)
    (edisj : C.conflict (c, 1) (d, 2))
    (ec_wp : C.conflict (c, 1) (wp, 0))
    (ewp_wb : C.conflict (wp, 0) (wb, 0))
    (ed_wb : C.conflict (d, 2) (wb, 1))
    {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ) :
    2 * stdFreq μ R u ≤ stdFreq μ R v := by
  have huc : stdFreq μ R u ≤ stdFreq μ R c :=
    std_bridge_le hu hzc hc huzc hzcc eb_c1 eb_c2 hμ
  have hud : stdFreq μ R u ≤ shiftedFreq μ R d :=
    std_to_shifted_bridge_le hu hzd hd huzd hzdd eb_d1 eb_d2 hμ
  have hwv : stdFreq μ R wp ≤ stdFreq μ R v :=
    std_bridge_le hwp hzw hv hwpzw hzwv eb_w1 eb_w2 hμ
  -- In sector 0: c=1 and d=1 are disjoint, and both imply wp=1!
  have hpack : stdSecMass μ R c 0 + shiftedSecMass μ R d 0 ≤ stdSecMass μ R wp 0 := by
    have hdisj : Disjoint
        (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ c = 1 ∧ μ σ ≠ 0))
        (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ d = 2 ∧ μ σ ≠ 0)) := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      have hcon := supp_consistent hμ h1.2.2
      exact hcon c d hcd (by rw [h1.2.1, h2.2.1]; exact edisj)
    have hsum : stdSecMass μ R c 0 + shiftedSecMass μ R d 0 =
        ∑ σ ∈ (univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ c = 1 ∧ μ σ ≠ 0) ∪
          univ.filter (fun σ : T → Fin 3 => σ R = 0 ∧ σ d = 2 ∧ μ σ ≠ 0)), μ σ := by
      rw [Finset.sum_union hdisj]
      unfold stdSecMass shiftedSecMass
      rw [zero_add, zero_add]
      congr 1
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by by_cases h : μ σ = 0 <;> simp [h]
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by by_cases h : μ σ = 0 <;> simp [h]
    rw [hsum]
    unfold stdSecMass; rw [zero_add]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) (fun σ _ _ => hμ.nonneg σ)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rcases hσ with ⟨hR, hc1, hne⟩ | ⟨hR, hd2, hne⟩
    · refine ⟨hR, ?_⟩
      have hcon := supp_consistent hμ hne
      have hne0 : σ wp ≠ 0 := fun h0 => hcon c wp hcwp (by rw [hc1, h0]; exact ec_wp)
      have hne2 : σ wp ≠ 2 := fun h2 => hcon R wp hwp.1 (by rw [hR, h2]; exact hwp.2 0)
      rcases fin3_cases (σ wp) with h | h | h
      · exact False.elim (hne0 h)
      · exact h
      · exact False.elim (hne2 h)
    · refine ⟨hR, ?_⟩
      have hcon := supp_consistent hμ hne
      -- d=2 forbids wb=1, R=0 forbids wb=2 => wb=0; wb=0 forbids wp=0, R=0 forbids wp=2 => wp=1!
      have hwbne1 : σ wb ≠ 1 := fun h1 => hcon d wb hdwb (by rw [hd2, h1]; exact ed_wb)
      have hwbne2 : σ wb ≠ 2 := fun h2 => hcon R wb hwb.1 (by rw [hR, h2]; exact hwb.2 0)
      have hwb0 : σ wb = 0 := by
        rcases fin3_cases (σ wb) with h | h | h
        · exact h
        · exact False.elim (hwbne1 h)
        · exact False.elim (hwbne2 h)
      have hwpne0 : σ wp ≠ 0 := fun h0 => hcon wp wb hwpwb (by rw [h0, hwb0]; exact ewp_wb)
      have hwpne2 : σ wp ≠ 2 := fun h2 => hcon R wp hwp.1 (by rw [hR, h2]; exact hwp.2 0)
      rcases fin3_cases (σ wp) with h | h | h
      · exact False.elim (hwpne0 h)
      · exact h
      · exact False.elim (hwpne2 h)
  unfold stdFreq at huc hud hwv ⊢
  unfold shiftedFreq at hud
  linarith

end Prisms

/-! ### Part 3: Binary dyadic recurrence soundness and scale-`2^k` integral realization -/

/-- Step bit `b_i ∈ {0, 1}` of the binary expansion of `p / 2^k` (`0 ≤ i < k - 1`),
with final step `i = k - 1` always `0` (`2 · (1/2) = 1`). -/
def dyadicStepBit (p k i : ℕ) : ℕ :=
  if i + 1 < k then (p / 2 ^ (k - 1 - i)) % 2 else 0

private lemma nat_mod_two_mul (p a : ℕ) (ha : 0 < a) :
    p % (2 * a) = a * ((p / a) % 2) + p % a := by
  have hdiv := Nat.div_add_mod p a
  have hdiv2 := Nat.div_add_mod (p / a) 2
  have h1 : p % (2 * a) = (a * ((p / a) % 2) + p % a) % (2 * a) := by
    conv_lhs => rw [← hdiv, ← hdiv2]
    have : a * (2 * (p / a / 2) + p / a % 2) + p % a =
        (2 * a) * (p / a / 2) + (a * (p / a % 2) + p % a) := by ring
    rw [this, Nat.mul_add_mod]
  rw [h1, Nat.mod_eq_of_lt]
  have hm1 : p % a < a := Nat.mod_lt _ ha
  have hm2 : (p / a) % 2 ≤ 1 := by omega
  have hm3 : a * ((p / a) % 2) ≤ a * 1 := Nat.mul_le_mul_left a hm2
  omega

/-- **Exact dyadic planar forcing soundness**:
if the Left branch `a : ℕ → ℝ` satisfies the `COVER` / `NEG-DISJ-NEG` recurrence
with `1 ≤ a k`, and the Right branch `b : ℕ → ℝ` satisfies the `DISJ` / `NEG-COVER-NEG`
recurrence with `b k ≤ 1`, glued at `a 0 = b 0`, then `a 0 = (p : ℝ) / 2^k` identically! -/
theorem exact_dyadic_forcing_sound (k p : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k)
    (a b : ℕ → ℝ) (hglue : a 0 = b 0)
    (hL : ∀ i < k, a (i + 1) ≤ 2 * a i - (dyadicStepBit p k i : ℝ))
    (hR : ∀ i < k, 2 * b i - (dyadicStepBit p k i : ℝ) ≤ b (i + 1))
    (hpin : 1 ≤ a k) (hcap : b k ≤ 1) :
    a 0 = (p : ℝ) / (2 : ℝ) ^ k := by
  have hsum_bits : (∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) * dyadicStepBit p k i) = p - 1 := by
    have hsplit : ∀ m ≤ k - 1,
        (∑ i ∈ Finset.range m, 2 ^ (k - 1 - i) * dyadicStepBit p k i) +
        (p % 2 ^ (k - m)) = p := by
      intro m hm
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
        exact Nat.mod_eq_of_lt hp_lt
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hjlt : j + 1 < k := by omega
        have hbit : dyadicStepBit p k j = (p / 2 ^ (k - 1 - j)) % 2 := by
          simp [dyadicStepBit, hjlt]
        rw [hbit]
        have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - 1 - j) := by
          have : k - j = (k - 1 - j) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        have hmod := nat_mod_two_mul p (2 ^ (k - 1 - j)) (by positivity)
        have hih := ih (by omega)
        rw [hpow, hmod] at hih
        have hsub : k - (j + 1) = k - 1 - j := by omega
        rw [hsub]; omega
    have hkm1 := hsplit (k - 1) le_rfl
    have hpow1 : k - (k - 1) = 1 := by omega
    rw [hpow1, pow_one, hp_odd] at hkm1
    have hk1 : k = (k - 1) + 1 := by omega
    have hsplit_top : ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) * dyadicStepBit p k i =
        (∑ i ∈ Finset.range (k - 1), 2 ^ (k - 1 - i) * dyadicStepBit p k i) +
        2 ^ (k - 1 - (k - 1)) * dyadicStepBit p k (k - 1) := by
      have hrg : Finset.range k = Finset.range ((k - 1) + 1) := congrArg Finset.range hk1
      rw [hrg]
      exact Finset.sum_range_succ (fun i => 2 ^ (k - 1 - i) * dyadicStepBit p k i) (k - 1)
    rw [hsplit_top]
    have hlast : dyadicStepBit p k (k - 1) = 0 := by
      have hn : ¬ (k - 1 + 1 < k) := by omega
      simp [dyadicStepBit, hn]
    rw [hlast, mul_zero, add_zero]; omega
  have htel : ∀ m ≤ k,
      a m ≤ (2 : ℝ) ^ m * a 0 - ∑ i ∈ Finset.range m, (2 : ℝ) ^ (m - 1 - i) * (dyadicStepBit p k i : ℝ) ∧
      (2 : ℝ) ^ m * b 0 - ∑ i ∈ Finset.range m, (2 : ℝ) ^ (m - 1 - i) * (dyadicStepBit p k i : ℝ) ≤ b m := by
    intro m hm
    induction m with
    | zero => simp
    | succ j ih =>
      obtain ⟨ihL, ihR⟩ := ih (by omega)
      have hLj := hL j (by omega)
      have hRj := hR j (by omega)
      have hshift : ∑ i ∈ Finset.range (j + 1), (2 : ℝ) ^ (j - i) * (dyadicStepBit p k i : ℝ) =
          2 * (∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - 1 - i) * (dyadicStepBit p k i : ℝ)) +
          (dyadicStepBit p k j : ℝ) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i < j := Finset.mem_range.1 hi
        have hpow : j - i = (j - 1 - i) + 1 := by omega
        rw [hpow, pow_succ]; ring
      have hsub1 : j + 1 - 1 = j := by omega
      rw [hsub1, hshift, pow_succ]
      constructor <;> linarith
  obtain ⟨hLk, hRk⟩ := htel k le_rfl
  have hsumR : (∑ i ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - i) * (dyadicStepBit p k i : ℝ)) = (p : ℝ) - 1 := by
    have hcast : ((∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) * dyadicStepBit p k i : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum_bits
    have hp1 : 1 ≤ p := by omega
    rw [Nat.cast_sub hp1, Nat.cast_one] at hcast
    push_cast at hcast
    exact hcast
  rw [hsumR] at hLk hRk
  rw [← hglue] at hRk
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [eq_div_iff (ne_of_gt h2pos)]
  linarith

/-- Explicit integer trial counts `c_i ∈ [0, 2^k]` at scale `2^k` for the binary dyadic construction. -/
def dyadicCount (p k : ℕ) : ℕ → ℕ
  | 0 => p
  | i + 1 => 2 * dyadicCount p k i - dyadicStepBit p k i * 2 ^ k

/-- **Scale-`2^k` integral completeness of the exact dyadic counts**:
for every `k ≥ 1` and odd `p < 2^k`, `dyadicCount p k i` equals `p % 2^(k - i)` scaled up by `2^i`,
lies in `[0, 2^k]`, satisfies `dyadicCount p k 0 = p` and `dyadicCount p k k = 2^k`, and satisfies
every binary step without underflow (`2 * c_i ≥ bit_i * 2^k`). -/
theorem exact_dyadic_integral_counts (k p : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k) :
    dyadicCount p k 0 = p ∧
    dyadicCount p k k = 2 ^ k ∧
    (∀ i ≤ k, dyadicCount p k i ≤ 2 ^ k) ∧
    (∀ i < k, dyadicStepBit p k i * 2 ^ k ≤ 2 * dyadicCount p k i) := by
  have hform : ∀ i < k, dyadicCount p k i = 2 ^ i * (p % 2 ^ (k - i)) := by
    intro i hi
    induction i with
    | zero =>
      simp [dyadicCount, Nat.mod_eq_of_lt hp_lt]
    | succ j ih =>
      have hj : j < k := by omega
      have hih := ih hj
      unfold dyadicCount
      rw [hih]
      have hbit : dyadicStepBit p k j = (p / 2 ^ (k - 1 - j)) % 2 := by
        simp [dyadicStepBit, hi]
      rw [hbit]
      have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - 1 - j) := by
        have : k - j = (k - 1 - j) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hmod := nat_mod_two_mul p (2 ^ (k - 1 - j)) (by positivity)
      have hpowk : 2 ^ k = 2 * 2 ^ j * 2 ^ (k - 1 - j) := by
        calc 2 ^ k = 2 ^ ((j + 1) + (k - 1 - j)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ (j + 1) * 2 ^ (k - 1 - j) := pow_add 2 _ _
          _ = 2 * 2 ^ j * 2 ^ (k - 1 - j) := by rw [pow_succ]; ring
      have hsub : k - (j + 1) = k - 1 - j := by omega
      rw [hpow, hmod, hpowk, hsub]
      have hmul : 2 * (2 ^ j * (2 ^ (k - 1 - j) * (p / 2 ^ (k - 1 - j) % 2) + p % 2 ^ (k - 1 - j))) =
          (p / 2 ^ (k - 1 - j) % 2) * (2 * 2 ^ j * 2 ^ (k - 1 - j)) +
          2 ^ (j + 1) * (p % 2 ^ (k - 1 - j)) := by
        rw [pow_succ]; ring
      rw [hmul, Nat.add_sub_cancel_left]
  have hck : dyadicCount p k k = 2 ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hstep : dyadicCount p k k =
        2 * dyadicCount p k (k - 1) - dyadicStepBit p k (k - 1) * 2 ^ k := by
      conv_lhs => arg 3; rw [hk1]
      rfl
    rw [hstep, hform (k - 1) (by omega)]
    have hbit : dyadicStepBit p k (k - 1) = 0 := by
      have hn : ¬ (k - 1 + 1 < k) := by omega
      simp [dyadicStepBit, hn]
    rw [hbit, zero_mul, Nat.sub_zero]
    have hsub1 : k - (k - 1) = 1 := by omega
    rw [hsub1, pow_one, hp_odd, mul_one]
    calc 2 * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = 2 ^ k := by rw [← hk1]
  refine ⟨rfl, hck, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < k
    · rw [hform i hlt]
      have hlt2 : p % 2 ^ (k - i) < 2 ^ (k - i) := Nat.mod_lt _ (by positivity)
      have hmul : 2 ^ i * (p % 2 ^ (k - i)) ≤ 2 ^ i * 2 ^ (k - i) :=
        Nat.mul_le_mul_left _ (le_of_lt hlt2)
      have hpow : 2 ^ i * 2 ^ (k - i) = 2 ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      omega
    · have heq : i = k := by omega
      rw [heq, hck]
  · intro i hi
    rw [hform i hi]
    by_cases hlt : i + 1 < k
    · have hbit : dyadicStepBit p k i = (p / 2 ^ (k - 1 - i)) % 2 := by
        simp [dyadicStepBit, hlt]
      rw [hbit]
      by_cases hb0 : (p / 2 ^ (k - 1 - i)) % 2 = 0
      · rw [hb0, zero_mul]; exact Nat.zero_le _
      · have hb1 : (p / 2 ^ (k - 1 - i)) % 2 = 1 := by omega
        rw [hb1, one_mul]
        have hpow : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
          have : k - i = (k - 1 - i) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        have hmod := nat_mod_two_mul p (2 ^ (k - 1 - i)) (by positivity)
        have hpowk : 2 ^ k = 2 * 2 ^ i * 2 ^ (k - 1 - i) := by
          calc 2 ^ k = 2 ^ ((i + 1) + (k - 1 - i)) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ (i + 1) * 2 ^ (k - 1 - i) := pow_add 2 _ _
            _ = 2 * 2 ^ i * 2 ^ (k - 1 - i) := by rw [pow_succ]; ring
        rw [hpow, hmod, hb1, mul_one, hpowk]
        have : 2 * (2 ^ i * (2 ^ (k - 1 - i) + p % 2 ^ (k - 1 - i))) =
            2 * 2 ^ i * 2 ^ (k - 1 - i) + 2 * 2 ^ i * (p % 2 ^ (k - 1 - i)) := by ring
        omega
    · have hbit : dyadicStepBit p k i = 0 := by
        simp [dyadicStepBit, hlt]
      rw [hbit, zero_mul]; exact Nat.zero_le _

end PlanarExactDyadic

end FracDenom
