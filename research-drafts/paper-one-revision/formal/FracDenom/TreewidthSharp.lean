/-
Sharpened bounded-treewidth denominator bound (`Proposition~\ref{nice-treewidth}`).

Grouping the consistency rows of `Treewidth.lean` by tree edge eliminates the factor of `t`
from the exponent of `treewidth_bound`:
* `LPBasis.exists_denominator_prod`: row-wise Hadamard bound `q^2 ≤ ∏ i, K i` for any
  finite row index `R`;
* `treewidth_denominator_sharp`: `q^2 ≤ (2 ^ (2 ^ t)) ^ (2 * (N - 1)) * (2 ^ t + 1) ^ N`;
* `treewidth_bound_sharp`: for reduced `p / q = χ_f(G)`,
  `q ≤ exp ((log 2 * 2^t + log (2^t + 1) / 2) * N)`;
* `treewidth_increase_sharp`: matching sharpened one-edge perturbation lower bound.
-/
import FracDenom.Treewidth

open Finset
open scoped Matrix

set_option linter.unusedSectionVars false

namespace FracDenom

/-! ### Row-product Hadamard bound for LPs -/

namespace LPBasis

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
variable {M : R → C → ℤ} {b : R → ℤ} {c : C → ℤ}

/-- The row-product bound clears every coordinate of a single optimal point. -/
theorem optimal_denominator_prod {K : R → ℕ} (hK1 : ∀ i, 1 ≤ K i)
    (hK : ∀ i, ∑ j, M i j ^ 2 ≤ (K i : ℤ)) {x : C → ℝ} (hx : Opt M b c x) :
    ∃ (y : C → ℝ) (q : ℕ), Opt M b c y ∧ 0 < q ∧ q ^ 2 ≤ ∏ i : R, K i ∧
      ∀ j, ∃ p : ℤ, (q : ℝ) * y j = (p : ℝ) := by
  classical
  obtain ⟨y, hy, hmin⟩ := exists_basic hx
  have hspan := span_rows hy hmin
  let σ := {j // y j ≠ 0}
  let row : R → σ → ℝ := fun i j => (M i j.1 : ℝ)
  obtain ⟨B, hBR, hBspan, hli⟩ := exists_linearIndependent ℝ (Set.range row)
  let basis := Module.Basis.mk hli (by rw [Subtype.range_coe, hBspan]; exact hspan.ge)
  let _ : Fintype B := FiniteDimensional.fintypeBasisIndex basis
  have hcard : Fintype.card B = Fintype.card σ := by
    have := Module.finrank_eq_card_basis basis
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let e : σ ≃ B := Fintype.equivOfCardEq hcard.symm
  have hrow : ∀ j, ∃ i, row i = (e j).1 := fun j => hBR (e j).2
  choose r hr using hrow
  have hr_inj : Function.Injective r := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hr i, ← hr j, hij]
  let Nz : Matrix σ σ ℤ := Matrix.of fun i j => M (r i) j.1
  let N := (Int.castRingHom ℝ).mapMatrix Nz
  have hNrow : ∀ i, N i = (e i).1 := fun i => by rw [← hr i]; rfl
  have hunit : IsUnit N := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have : N.row = Subtype.val ∘ e := funext hNrow
    rw [this]
    exact hli.comp e e.injective
  have hdet : N.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det N).1 hunit).ne_zero
  set D := Nz.det with hD
  have hdetN : N.det = (D : ℝ) := ((Int.castRingHom ℝ).map_det Nz).symm
  have hD0 : D ≠ 0 := fun h => hdet (by rw [hdetN, h, Int.cast_zero])
  -- Hadamard bound with per-row upper bounds K (r i)
  have hbound : D.natAbs ^ 2 ≤ ∏ i : R, K i := by
    have h1 := abs_det_le_prod_norm' N
    have h2 : ∏ i : σ, Real.sqrt (∑ j, N i j ^ 2) ≤ ∏ i : σ, Real.sqrt (K (r i)) := by
      gcongr with i
      have h3 : ∑ j : σ, (Nz i j) ^ 2 ≤ (K (r i) : ℤ) := by
        refine le_trans ?_ (hK (r i))
        have : ∑ j ∈ univ.filter (fun j => y j ≠ 0), M (r i) j ^ 2 =
            ∑ j : σ, M (r i) j.1 ^ 2 := Finset.sum_subtype _ (by simp) _
        refine (this.symm.le).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
      have h4 : ((∑ j : σ, (Nz i j) ^ 2 : ℤ) : ℝ) ≤ ((K (r i) : ℤ) : ℝ) := by exact_mod_cast h3
      push_cast at h4
      exact h4
    have h := h1.trans h2
    rw [hdetN] at h
    have h5 : (D : ℝ) ^ 2 ≤ ∏ i : σ, (K (r i) : ℝ) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, ← Finset.prod_pow] at hsq
      refine hsq.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
      exact Real.sq_sqrt (Nat.cast_nonneg _)
    have h6 : D.natAbs ^ 2 ≤ ∏ i : σ, K (r i) := by
      have : ((D.natAbs ^ 2 : ℕ) : ℤ) = D ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq D
      have h7 : (D ^ 2 : ℤ) ≤ ((∏ i : σ, K (r i) : ℕ) : ℤ) := by
        have h8 : ((∏ i : σ, K (r i) : ℕ) : ℝ) = ∏ i : σ, (K (r i) : ℝ) := by push_cast; rfl
        exact_mod_cast h8 ▸ h5
      exact_mod_cast this ▸ h7
    refine h6.trans ?_
    rw [← Finset.prod_image (f := K) (g := r) (fun a _ b _ hab => hr_inj hab)]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      fun i _ _ => hK1 i
  -- Use the same determinant for every coordinate.
  let v : σ → ℝ := fun j => y j.1
  have hNv : N *ᵥ v = fun i => (b (r i) : ℝ) := by
    ext i
    rw [← hy.1.2 (r i), ← sum_supp (x := y) (fun j => (M (r i) j : ℝ) * y j)
      (fun j hj => by rw [hj, mul_zero])]
    rfl
  have key : N.det • v = N.adjugate *ᵥ fun i => (b (r i) : ℝ) := by
    rw [← hNv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hadj : N.adjugate = (Int.castRingHom ℝ).mapMatrix Nz.adjugate := by rw [RingHom.map_adjugate]
  have hint : ∀ j : σ, (D : ℝ) * y j.1 = ((∑ k, Nz.adjugate j k * b (r k) : ℤ) : ℝ) := by
    intro j
    have h := congrFun key j
    rw [hdetN, hadj] at h
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom] at h
    push_cast
    exact h
  have hq : ((D.natAbs : ℕ) : ℝ) = (D.sign : ℝ) * D := by
    have h1 : ((D.natAbs : ℕ) : ℝ) = ((|D| : ℤ) : ℝ) := by rw [← Int.natCast_natAbs]; rfl
    rw [h1, ← Int.sign_mul_self_eq_abs]; push_cast; rfl
  refine ⟨y, D.natAbs, hy, Int.natAbs_pos.2 hD0, hbound, fun j => ?_⟩
  by_cases hj : y j = 0
  · exact ⟨0, by simp [hj]⟩
  · refine ⟨D.sign * ∑ k, Nz.adjugate ⟨j,hj⟩ k * b (r k), ?_⟩
    rw [hq, mul_assoc, Int.cast_mul]
    exact congrArg ((D.sign : ℝ) * ·) (hint ⟨j,hj⟩)

/-- **Row-product denominator bound**: if row `i` of `M` has squared Euclidean length at most
`K i ≥ 1`, then the LP optimum has a denominator `q > 0` with `q^2 ≤ ∏ i : R, K i`. -/
theorem exists_denominator_prod {K : R → ℕ} (hK1 : ∀ i, 1 ≤ K i)
    (hK : ∀ i, ∑ j, M i j ^ 2 ≤ (K i : ℤ)) {x : C → ℝ} (hx : Opt M b c x) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ q ^ 2 ≤ ∏ i : R, K i ∧ obj c x = p / q := by
  obtain ⟨y,q,hy,hq,hb,hp⟩ := optimal_denominator_prod hK1 hK hx
  have hval : obj c x = obj c y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  rw [hval]
  choose p hp using hp
  refine ⟨∑ j, c j * p j, q, hq, hb, ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hq0, obj, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, ← hp j]
  ring

end LPBasis

/-! ### Per-row bounds for the treewidth LP -/

namespace Tree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Elementary inequality `(k + 2) ≤ 2 ^ (k + 1)` for all `k : ℕ`. -/
lemma add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- Edge-product arithmetic bound: `(2 ^ (t + 2 - s)) ^ (2 ^ s) ≤ (2 ^ (2 ^ t)) ^ 2` for `s ≤ t`. -/
lemma edge_prod_bound {t s : ℕ} (hs : s ≤ t) :
    (2 ^ (t + 2 - s)) ^ (2 ^ s) ≤ (2 ^ (2 ^ t)) ^ 2 := by
  rw [← pow_mul, ← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set k := t - s with hk
  have hts : t = s + k := by omega
  have h1 : t + 2 - s = k + 2 := by omega
  rw [h1, hts, pow_add]
  have h2 := add_two_le_two_pow_succ k
  calc
    (k + 2) * 2 ^ s ≤ 2 ^ (k + 1) * 2 ^ s := Nat.mul_le_mul_right _ h2
    _ = 2 ^ s * 2 ^ k * 2 := by ring

/-- Number of subsets `S ⊆ A` whose intersection with `D` equals `U` (for `U ⊆ D ⊆ A`)
is at most `2 ^ (A.card - D.card)`. -/
lemma card_subsets_inter_eq {A D U : Finset V} (hDA : D ⊆ A) :
    (univ.filter fun S : Finset V => S ⊆ A ∧ S ∩ D = U).card ≤ 2 ^ (A.card - D.card) := by
  classical
  have hcard : (A \ D).card = A.card - D.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hDA]
  rw [← hcard, ← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S => S \ D) (fun S hS => ?_) (fun S hS T hT hST => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hS.1 subset_rfl))
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    dsimp only at hST
    ext x
    by_cases hx : x ∈ D
    · have h1 : x ∈ S ∩ D ↔ x ∈ T ∩ D := by rw [hS.2, hT.2]
      simpa [hx] using h1
    · have h1 : x ∈ S \ D ↔ x ∈ T \ D := by rw [hST]
      simpa [hx] using h1

/-- Number of cells `c` at bag `w` with `c.1.2 ∩ D = U` is at most `2 ^ ((B w).card - D.card)`
whenever `D ⊆ B w`. -/
lemma card_cell_inter_eq {G : SimpleGraph V} {B : V → Finset V} {w : V} {D U : Finset V}
    (hD : D ⊆ B w) :
    (univ.filter fun c : Cell G B => c.1.1 = w ∧ c.1.2 ∩ D = U).card ≤ 2 ^ ((B w).card - D.card) := by
  classical
  refine le_trans ?_ (card_subsets_inter_eq (U := U) hD)
  refine Finset.card_le_card_of_injOn (fun c => c.1.2) (fun c hc => ?_) (fun c hc d hd h => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hc.1 ▸ c.2.1, hc.2⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc hd
    exact Subtype.ext (Prod.ext (hc.1.trans hd.1.symm) h)

/-- Number of cells `c` at bag `v` containing `v` is at most `2 ^ ((B v).card - 1)`. -/
lemma card_cell_mem {G : SimpleGraph V} {B : V → Finset V} {v : V} (hv : v ∈ B v) :
    (univ.filter fun c : Cell G B => c.1.1 = v ∧ v ∈ c.1.2).card ≤ 2 ^ ((B v).card - 1) := by
  classical
  have hsub : ({v} : Finset V) ⊆ B v := Finset.singleton_subset_iff.2 hv
  have h := card_cell_inter_eq (G := G) (B := B) (w := v) (U := {v}) hsub
  simp only [Finset.card_singleton] at h
  refine le_trans (Finset.card_le_card fun c hc => ?_) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  refine ⟨hc.1, ?_⟩
  ext x; simp [hc.2]

/-- Per-row squared-norm bound `K` for the treewidth LP. -/
def rowBound (B : V → Finset V) (rk : V → ℕ) (t : ℕ) : (V × Finset V) ⊕ V → ℕ
  | Sum.inl (v, U) => if rk v ≠ 0 ∧ U ⊆ X B v then 2 ^ (t + 2 - (X B v).card) else 1
  | Sum.inr _ => 2 ^ t + 1

lemma rowBound_pos (B : V → Finset V) (rk : V → ℕ) (t : ℕ) (i : (V × Finset V) ⊕ V) :
    1 ≤ rowBound B rk t i := by
  rcases i with ⟨v, U⟩ | v
  · simp only [rowBound]; split_ifs
    · exact Nat.one_le_two_pow
    · exact le_rfl
  · simp only [rowBound]; exact Nat.le_add_left 1 (2 ^ t)

lemma row_sq_sharp {G : SimpleGraph V} {B : V → Finset V} {rk : V → ℕ} {par : V → V} {t : ℕ}
    (hB : ∀ v, (B v).card ≤ t + 1) (hmem : ∀ v, v ∈ B v)
    (hpar : ∀ v, rk v ≠ 0 → X B v ⊆ B (par v)) (i : (V × Finset V) ⊕ V) :
    ∑ c, mat G B rk par i c ^ 2 ≤ (rowBound B rk t i : ℤ) := by
  classical
  rw [Fintype.sum_sum_type]
  rcases i with ⟨v, U⟩ | v
  · have h2 : ∑ w : V, mat G B rk par (Sum.inl (v, U)) (Sum.inr w) ^ 2 = 0 := by simp [mat]
    rw [h2, add_zero]
    by_cases h : rk v ≠ 0 ∧ U ⊆ X B v
    · simp only [rowBound, h.1, h.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hXv : X B v ⊆ B v := Finset.erase_subset v (B v)
      have hXp : X B v ⊆ B (par v) := hpar v h.1
      have h1 : ∑ c : Cell G B, mat G B rk par (Sum.inl (v, U)) (Sum.inl c) ^ 2 ≤
          ∑ c : Cell G B, ((if c.1.1 = v ∧ c.1.2 ∩ X B v = U then (1 : ℤ) else 0) +
            (if c.1.1 = par v ∧ c.1.2 ∩ X B v = U then 1 else 0)) := by
        refine Finset.sum_le_sum fun c _ => ?_
        simp only [mat, h]
        by_cases hI : c.1.2 ∩ X B v = U
        · simp only [hI, and_true]
          split_ifs <;> norm_num
        · simp [hI]
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at h1
      have hc1 : (univ.filter fun c : Cell G B => c.1.1 = v ∧ c.1.2 ∩ X B v = U).card ≤
          2 ^ (t + 1 - (X B v).card) :=
        (card_cell_inter_eq hXv).trans (Nat.pow_le_pow_right (by norm_num) (by have := hB v; omega))
      have hc2 : (univ.filter fun c : Cell G B => c.1.1 = par v ∧ c.1.2 ∩ X B v = U).card ≤
          2 ^ (t + 1 - (X B v).card) :=
        (card_cell_inter_eq hXp).trans
          (Nat.pow_le_pow_right (by norm_num) (by have := hB (par v); omega))
      have hXle : (X B v).card ≤ t := by
        have hmemv := hmem v
        have hcardv := hB v
        have : (X B v).card = (B v).card - 1 := by
          unfold X; exact Finset.card_erase_of_mem hmemv
        omega
      have hpow : (2 ^ (t + 2 - (X B v).card) : ℕ) =
          2 ^ (t + 1 - (X B v).card) + 2 ^ (t + 1 - (X B v).card) := by
        have heq : t + 2 - (X B v).card = (t + 1 - (X B v).card) + 1 := by omega
        rw [heq, pow_succ]; ring
      have hc1' : ((univ.filter fun c : Cell G B => c.1.1 = v ∧ c.1.2 ∩ X B v = U).card : ℤ) ≤
          (2 ^ (t + 1 - (X B v).card) : ℕ) := by exact_mod_cast hc1
      have hc2' : ((univ.filter fun c : Cell G B => c.1.1 = par v ∧ c.1.2 ∩ X B v = U).card : ℤ) ≤
          (2 ^ (t + 1 - (X B v).card) : ℕ) := by exact_mod_cast hc2
      have hpow' : ((2 ^ (t + 2 - (X B v).card) : ℕ) : ℤ) =
          ((2 ^ (t + 1 - (X B v).card) : ℕ) : ℤ) + ((2 ^ (t + 1 - (X B v).card) : ℕ) : ℤ) := by
        exact_mod_cast hpow
      linarith
    · simp only [rowBound, h, ↓reduceIte]
      have hz : ∑ c : Cell G B, mat G B rk par (Sum.inl (v, U)) (Sum.inl c) ^ 2 = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [mat, h]
      rw [hz]; norm_num
  · have h2 : ∑ w : V, mat G B rk par (Sum.inr v) (Sum.inr w) ^ 2 = 1 := by simp [mat]
    rw [h2]
    have h1 : ∑ c : Cell G B, mat G B rk par (Sum.inr v) (Sum.inl c) ^ 2 ≤
        ∑ c : Cell G B, (if c.1.1 = v ∧ v ∈ c.1.2 then (1 : ℤ) else 0) := by
      refine Finset.sum_le_sum fun c _ => ?_
      simp only [mat]; split_ifs <;> norm_num
    rw [Finset.sum_boole] at h1
    have hc : (univ.filter fun c : Cell G B => c.1.1 = v ∧ v ∈ c.1.2).card ≤ 2 ^ t :=
      (card_cell_mem (hmem v)).trans (Nat.pow_le_pow_right (by norm_num) (by have := hB v; omega))
    have hc' : ((univ.filter fun c : Cell G B => c.1.1 = v ∧ v ∈ c.1.2).card : ℤ) ≤
        ((2 ^ t : ℕ) : ℤ) := by exact_mod_cast hc
    simp only [rowBound, Nat.cast_add, Nat.cast_one]
    linarith

/-- Product of `rowBound` over all rows of the treewidth LP. -/
lemma prod_rowBound_le {B : V → Finset V} {rk : V → ℕ} {t : ℕ} {r : V}
    (hB : ∀ v, (B v).card ≤ t + 1) (hmem : ∀ v, v ∈ B v) (hr : rk r = 0) :
    ∏ i : (V × Finset V) ⊕ V, rowBound B rk t i ≤
      (2 ^ (2 ^ t)) ^ (2 * (Fintype.card V - 1)) * (2 ^ t + 1) ^ Fintype.card V := by
  classical
  rw [Fintype.prod_sum_type]
  gcongr
  · rw [Fintype.prod_prod_type]
    have hv_bound : ∀ v : V,
        ∏ U : Finset V, rowBound B rk t (Sum.inl (v, U)) ≤
          if v = r then 1 else (2 ^ (2 ^ t)) ^ 2 := by
      intro v
      by_cases hvr : v = r
      · subst hvr
        simp only [↓reduceIte, rowBound, hr, ne_eq, not_true_eq_false, false_and, Finset.prod_const_one,
          le_refl]
      · simp only [hvr, ↓reduceIte]
        by_cases hrk : rk v = 0
        · simp only [rowBound, hrk, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
            Finset.prod_const_one]
          exact Nat.one_le_pow _ _ Nat.one_le_two_pow
        · have hXle : (X B v).card ≤ t := by
            have : (X B v).card = (B v).card - 1 := Finset.card_erase_of_mem (hmem v)
            have := hB v; omega
          have hprod : ∏ U : Finset V, rowBound B rk t (Sum.inl (v, U)) =
              (2 ^ (t + 2 - (X B v).card)) ^ (2 ^ (X B v).card) := by
            simp only [rowBound, hrk, ne_eq, not_false_eq_true, true_and]
            rw [← Finset.prod_filter]
            have hfilt : (univ.filter fun U : Finset V => U ⊆ X B v) = (X B v).powerset := by
              ext U; simp [Finset.mem_powerset]
            rw [hfilt, Finset.prod_const, Finset.card_powerset]
          rw [hprod]
          exact edge_prod_bound hXle
    have hprod_le : ∏ v : V, ∏ U : Finset V, rowBound B rk t (Sum.inl (v, U)) ≤
        ∏ v : V, (if v = r then 1 else (2 ^ (2 ^ t)) ^ 2) := by
      gcongr with v _
      exact hv_bound v
    refine hprod_le.trans_eq ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
    simp only [↓reduceIte, mul_one]
    have hcongr : ∏ v ∈ univ.erase r, (if v = r then 1 else (2 ^ (2 ^ t)) ^ 2) =
        ∏ _v ∈ univ.erase r, (2 ^ (2 ^ t)) ^ 2 :=
      Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_erase.1 hv).1]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      ← pow_mul, mul_comm]
  · simp [rowBound]

end Tree

/-! ### Main sharpened treewidth theorems -/

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

/-- Simultaneous integrality of all optimal bag tables after one dilation. -/
theorem Tree.cleared_tables [Nonempty V] (h : TreewidthLE G t) :
    ∃ (p q : ℕ), 0 < q ∧
      q ^ 2 ≤ (2 ^ (2 ^ t)) ^ (2 * (Fintype.card V - 1)) * (2 ^ t + 1) ^ Fintype.card V ∧
      fracChromaticNumber G = (p:ℝ)/q ∧
      ∃ (B : V → Finset V) (rk : V → ℕ) (par : V → V) (r : V)
        (z : V → Finset V → ℝ) (w : V → Finset V → ℕ),
        Elim G t univ B rk ∧ rk r = 0 ∧
        (∀ v, rk v ≠ 0 → rk (par v) < rk v ∧ Tree.X B v ⊆ B (par v)) ∧
        Tree.Loc G B rk par z ∧ (∀ v S, (w v S : ℝ) = q * z v S) ∧ ∑ S, w r S = p := by
  classical
  obtain ⟨B, rk, hE⟩ := exists_elim h
  obtain ⟨r, -, hrmin⟩ := (univ : Finset V).exists_min_image rk Finset.univ_nonempty
  have hr : rk r = 0 := by
    rcases hE.par r (Finset.mem_univ _) with h0 | ⟨p, -, hp, -⟩
    · exact h0
    · have := hrmin p (Finset.mem_univ _); omega
  have hpar : ∀ v, ∃ p, rk v ≠ 0 → rk p < rk v ∧ Tree.X B v ⊆ B p := by
    intro v
    rcases hE.par v (Finset.mem_univ _) with h0 | ⟨p, -, h1, h2⟩
    · exact ⟨v, fun h => absurd h0 h⟩
    · exact ⟨p, fun _ => ⟨h1, h2⟩⟩
  choose par hpar using hpar
  have hB : ∀ v, (B v).card ≤ t + 1 := fun v => hE.size v (Finset.mem_univ _)
  have hmem : ∀ v, v ∈ B v := fun v => hE.mem v (Finset.mem_univ _)
  obtain ⟨f, hf⟩ := exists_optimal G
  have hloc : Tree.Loc G B rk par (Tree.restrict B f) :=
    Tree.loc_restrict hmem (fun v hv => (hpar v hv).2) f
  have hobj : LPBasis.obj (Tree.cost G B r) (Tree.sol (Tree.restrict B f)) =
      fracChromaticNumber G := by
    rw [Tree.obj_eq, Tree.ext_sol hloc, Tree.restrict_total, hf]
  have hopt : LPBasis.Opt (Tree.mat G B rk par) Tree.rhs (Tree.cost G B r)
      (Tree.sol (Tree.restrict B f)) := by
    refine ⟨Tree.feas_of_loc hloc, fun y hy => ?_⟩
    obtain ⟨g, hg⟩ := Tree.exists_coloring hE (Tree.loc_of_feas hy) hpar hr
    rw [hobj, Tree.obj_eq, ← hg]
    exact fracChromaticNumber_le g
  obtain ⟨y,q,hy,hq,hbound,hclear⟩ := LPBasis.optimal_denominator_prod
    (Tree.rowBound_pos B rk t)
    (Tree.row_sq_sharp hB hmem fun v hv => (hpar v hv).2) hopt
  have hz := Tree.loc_of_feas hy.1
  have hh (v : V) (S : Finset V) : ∃ m : ℕ, (m:ℝ) = q * Tree.ext y v S := by
    unfold Tree.ext
    split_ifs with e
    · obtain ⟨m,hm⟩ := hclear (.inl ⟨(v,S),e⟩)
      have hnn : (0:ℝ) ≤ m := hm ▸ mul_nonneg (Nat.cast_nonneg q) (hy.1.1 _)
      refine ⟨m.toNat,Eq.trans ?_ hm.symm⟩
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m by exact_mod_cast hnn)
    exact ⟨0,by simp⟩
  choose w hw using hh
  refine ⟨∑ S, w r S,q,hq,hbound.trans (Tree.prod_rowBound_le hB hmem hr),?_,
    B,rk,par,r,Tree.ext y,w,hE,hr,hpar,hz,hw,rfl⟩
  have hv := le_antisymm (hopt.2 y hy.1) (hy.2 _ hopt.1)
  rw [hobj,Tree.obj_eq] at hv
  rw [hv,Nat.cast_sum,Finset.sum_congr rfl (fun S _ => hw r S),← Finset.mul_sum,
    mul_div_cancel_left₀ _ (by positivity)]

/-- **Sharpened bounded-treewidth denominator bound** (`Proposition~\ref{nice-treewidth}`):
eliminates the factor of `t` from the exponent of `treewidth_denominator`. -/
theorem treewidth_denominator_sharp (h : TreewidthLE G t) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧
      q ^ 2 ≤ (2 ^ (2 ^ t)) ^ (2 * (Fintype.card V - 1)) * (2 ^ t + 1) ^ Fintype.card V ∧
      fracChromaticNumber G = p / q := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 1, one_pos, by simp, by simp [fracChromaticNumber_of_isEmpty]⟩
  obtain ⟨p,q,hq,hb,he,_⟩ := Tree.cleared_tables h
  exact ⟨p,q,hq,hb,by simpa using he⟩

/-- The sharpened constant `C'_t = log 2 * 2^t + log (2^t + 1) / 2`. -/
noncomputable def treewidthConstantSharp (t : ℕ) : ℝ :=
  Real.log 2 * (2 ^ t : ℕ) + Real.log (2 ^ t + 1) / 2

lemma le_exp_of_sq_sharp {q N : ℕ}
    (h : q ^ 2 ≤ (2 ^ (2 ^ t)) ^ (2 * (N - 1)) * (2 ^ t + 1) ^ N) :
    (q : ℝ) ≤ Real.exp (treewidthConstantSharp t * N) := by
  have hleN : 2 * (N - 1) ≤ 2 * N := by omega
  have h1 : q ^ 2 ≤ (2 ^ (2 ^ t)) ^ (2 * N) * (2 ^ t + 1) ^ N :=
    h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.one_le_two_pow hleN))
  have h1' : (q : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 ^ t)) ^ (2 * N) * ((2 : ℝ) ^ t + 1) ^ N := by
    exact_mod_cast h1
  have h2 : Real.exp (treewidthConstantSharp t * N) ^ 2 =
      ((2 : ℝ) ^ (2 ^ t)) ^ (2 * N) * ((2 : ℝ) ^ t + 1) ^ N := by
    have hpos1 : (0 : ℝ) < 2 := by norm_num
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ t + 1 := by positivity
    rw [← Real.exp_nat_mul]
    have hA : ((2 : ℝ) ^ (2 ^ t)) ^ (2 * N) =
        Real.exp (Real.log 2 * (2 ^ t : ℕ) * (2 * (N : ℝ))) := by
      conv_lhs => rw [← pow_mul, ← Real.exp_log hpos1, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hB : ((2 : ℝ) ^ t + 1) ^ N = Real.exp (Real.log ((2 : ℝ) ^ t + 1) * N) := by
      conv_lhs => rw [← Real.exp_log hpos2, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hA, hB, ← Real.exp_add]
    congr 1
    unfold treewidthConstantSharp
    push_cast; ring
  rw [← h2] at h1'
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h1'

/-- **Sharpened exponential bound on reduced denominators**:
`q ≤ exp ((log 2 * 2^t + log (2^t + 1) / 2) * N)`. -/
theorem treewidth_bound_sharp (h : TreewidthLE G t) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) (hpq : fracChromaticNumber G = p / q) :
    (q : ℝ) ≤ Real.exp (treewidthConstantSharp t * Fintype.card V) := by
  obtain ⟨a, b, hb, hbound, hab⟩ := treewidth_denominator_sharp h
  refine le_trans ?_ (le_exp_of_sq_sharp hbound)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : (p : ℝ) * b = a * q := (div_eq_div_iff hq' hb').1 (hpq.symm.trans hab)
  have he' : p * (b : ℤ) = a * q := by exact_mod_cast he
  have hdvd : (q : ℤ) ∣ b := hcop.symm.dvd_of_dvd_mul_left (he' ▸ Dvd.intro_left a rfl)
  exact_mod_cast Nat.le_of_dvd hb (Int.natCast_dvd_natCast.1 hdvd)

/-- **Sharpened lower bound on positive one-edge increases.** -/
theorem treewidth_increase_sharp (h : TreewidthLE G t) (x y : V)
    (hlt : fracChromaticNumber G < fracChromaticNumber (G ⊔ SimpleGraph.edge x y)) :
    Real.exp (-((treewidthConstantSharp t + treewidthConstantSharp (t + 1)) * Fintype.card V)) ≤
      fracChromaticNumber (G ⊔ SimpleGraph.edge x y) - fracChromaticNumber G := by
  obtain ⟨a, b, hb, hbb, hab⟩ := treewidth_denominator_sharp h
  obtain ⟨c, d, hd, hdb, hcd⟩ := treewidth_denominator_sharp (h.sup_edge x y)
  have h1 := le_exp_of_sq_sharp hbb
  have h2 := le_exp_of_sq_sharp hdb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiff : fracChromaticNumber (G ⊔ SimpleGraph.edge x y) - fracChromaticNumber G =
      ((c * b - a * d : ℤ) : ℝ) / (b * d) := by
    rw [hab, hcd]; push_cast; field_simp
  have hpos : (1 : ℝ) ≤ ((c * b - a * d : ℤ) : ℝ) := by
    have : (0 : ℝ) < ((c * b - a * d : ℤ) : ℝ) := by
      have h3 : 0 < ((c * b - a * d : ℤ) : ℝ) / (b * d) := hdiff ▸ sub_pos.2 hlt
      exact (div_pos_iff_of_pos_right (mul_pos hb' hd')).1 h3
    have h4 : (0 : ℤ) < c * b - a * d := by exact_mod_cast this
    exact_mod_cast h4
  rw [hdiff, Real.exp_neg, inv_eq_one_div]
  refine div_le_div₀ (by linarith) hpos (mul_pos hb' hd') ?_
  rw [add_mul, Real.exp_add]
  exact mul_le_mul h1 h2 hd'.le (Real.exp_pos _).le

end FracDenom
