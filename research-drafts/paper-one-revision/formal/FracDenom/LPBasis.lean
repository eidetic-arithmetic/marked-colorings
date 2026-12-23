/-
The optimum of a linear program in equality form with integral data has a small denominator.

If `x ≥ 0` minimizes `c x` among the nonnegative solutions of `M x = b`, an optimal solution of
least support has linearly independent columns (by the ratio test), so it is given by Cramer's
rule on a square submatrix.  Hadamard's inequality bounds the determinant by the Euclidean
lengths of the rows, which is what makes sparse constraints give small denominators.
-/
import FracDenom.RatioTest
import FracDenom.Hadamard

open Finset
open scoped Matrix

set_option linter.unusedSectionVars false

namespace FracDenom.LPBasis

variable {R C : Type} [Fintype C] [DecidableEq C]

/-- Nonnegative solutions. -/
def Feas (M : R → C → ℤ) (b : R → ℤ) (x : C → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (M i j : ℝ) * x j = b i

/-- The objective. -/
def obj (c : C → ℤ) (x : C → ℝ) : ℝ := ∑ j, (c j : ℝ) * x j

/-- Optimal solutions. -/
def Opt (M : R → C → ℤ) (b : R → ℤ) (c : C → ℤ) (x : C → ℝ) : Prop :=
  Feas M b x ∧ ∀ y, Feas M b y → obj c x ≤ obj c y

noncomputable def supp (x : C → ℝ) : Finset C := univ.filter fun j => x j ≠ 0

/-- Sums of functions vanishing off the support may be taken over the support. -/
lemma sum_supp {K : Type} [AddCommMonoid K] {x : C → ℝ} [Fintype {j // x j ≠ 0}] (g : C → K)
    (hg : ∀ j, x j = 0 → g j = 0) : ∑ j : {j // x j ≠ 0}, g j.1 = ∑ j, g j := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun j => x j ≠ 0) (by simp) g]
  exact Finset.sum_filter_of_ne fun j _ h h0 => h (hg j h0)

variable {M : R → C → ℤ} {b : R → ℤ} {c : C → ℤ}

lemma feas_add {x d : C → ℝ} {t : ℝ} (hx : Feas M b x) (hd : ∀ i, ∑ j, (M i j : ℝ) * d j = 0)
    (hn : ∀ j, 0 ≤ x j + t * d j) : Feas M b fun j => x j + t * d j := by
  refine ⟨hn, fun i => ?_⟩
  have : ∀ j, (M i j : ℝ) * (x j + t * d j) = M i j * x j + t * (M i j * d j) := fun j => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hd, hx.2, mul_zero, add_zero]

lemma obj_add (x d : C → ℝ) (t : ℝ) : obj c (fun j => x j + t * d j) = obj c x + t * obj c d := by
  simp only [obj, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A dependence between supported columns lowers the support, in a direction which does not
raise the objective and has a negative coordinate. -/
lemma better_aux {x d : C → ℝ} (hx : Opt M b c x) (hs : ∀ j, x j = 0 → d j = 0)
    (hd : ∀ i, ∑ j, (M i j : ℝ) * d j = 0) (hneg : ∃ j, d j < 0) (hc : obj c d ≤ 0) :
    ∃ y, Opt M b c y ∧ (supp y).card < (supp x).card := by
  obtain ⟨t, ht, hnn, hcard⟩ := ratio_test x d hx.1.1 hs hneg
  have hy := feas_add hx.1 hd hnn
  refine ⟨_, ⟨hy, fun z hz => ?_⟩, ?_⟩
  · rw [obj_add]
    have := hx.2 z hz
    nlinarith
  · simpa [supp, loose] using hcard

lemma better {x d : C → ℝ} (hx : Opt M b c x) (hs : ∀ j, x j = 0 → d j = 0)
    (hd : ∀ i, ∑ j, (M i j : ℝ) * d j = 0) (hne : ∃ j, d j ≠ 0) :
    ∃ y, Opt M b c y ∧ (supp y).card < (supp x).card := by
  -- it suffices to have a direction which does not raise the objective
  have key : ∀ d : C → ℝ, (∀ j, x j = 0 → d j = 0) → (∀ i, ∑ j, (M i j : ℝ) * d j = 0) →
      (∃ j, d j ≠ 0) → obj c d ≤ 0 → ∃ y, Opt M b c y ∧ (supp y).card < (supp x).card := by
    intro d hs hd hne hc
    by_cases hneg : ∃ j, d j < 0
    · exact better_aux hx hs hd hneg hc
    · push Not at hneg
      have h0 : 0 ≤ obj c d := by
        have h := hx.2 _ (feas_add (t := 1) hx.1 hd fun j => by
          have := hx.1.1 j; have := hneg j; linarith)
        rw [obj_add] at h; linarith
      obtain ⟨j, hj⟩ := hne
      refine better_aux (d := fun j => -d j) hx (fun j h => by simp [hs j h]) (fun i => ?_)
        ⟨j, by have := lt_of_le_of_ne (hneg j) (Ne.symm hj); simpa using this⟩ ?_
      · simp only [mul_neg, Finset.sum_neg_distrib, hd, neg_zero]
      · have : obj c (fun j => -d j) = -obj c d := by simp [obj]
        rw [this]; linarith
  by_cases hc : obj c d ≤ 0
  · exact key d hs hd hne hc
  · refine key (fun j => -d j) (fun j h => by simp [hs j h]) (fun i => ?_)
      (by obtain ⟨j, hj⟩ := hne; exact ⟨j, by simpa using hj⟩) ?_
    · simp only [mul_neg, Finset.sum_neg_distrib, hd, neg_zero]
    · have : obj c (fun j => -d j) = -obj c d := by simp [obj]
      rw [this]; linarith

/-- An optimal solution of least support. -/
lemma exists_basic {x : C → ℝ} (hx : Opt M b c x) :
    ∃ y, Opt M b c y ∧ ∀ z, Opt M b c z → (supp y).card ≤ (supp z).card := by
  classical
  have hex : ∃ n, ∃ y, Opt M b c y ∧ (supp y).card = n := ⟨_, x, hx, rfl⟩
  obtain ⟨y, hy, hn⟩ := Nat.find_spec hex
  exact ⟨y, hy, fun z hz => hn ▸ Nat.find_min' hex ⟨z, hz, rfl⟩⟩

/-- The rows restricted to the support of a basic solution span. -/
lemma span_rows {x : C → ℝ} (hx : Opt M b c x)
    (hmin : ∀ z, Opt M b c z → (supp x).card ≤ (supp z).card) :
    Submodule.span ℝ (Set.range fun (i : R) (j : {j // x j ≠ 0}) => (M i j.1 : ℝ)) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨φ, hφ, hker⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set e : {j // x j ≠ 0} → ℝ := fun j => φ (fun k => if j = k then 1 else 0)
  have hφe : ∀ y, φ y = ∑ j, y j * e j := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [e, smul_eq_mul]
  let d : C → ℝ := fun j => if h : x j ≠ 0 then e ⟨j, h⟩ else 0
  have hde : ∀ j : {j // x j ≠ 0}, d j.1 = e j := fun j => by simp [d, j.2]
  have hs : ∀ j, x j = 0 → d j = 0 := fun j h => by simp [d, h]
  have hd : ∀ i, ∑ j, (M i j : ℝ) * d j = 0 := by
    intro i
    have h := LinearMap.mem_ker.1 (hker (Submodule.subset_span ⟨i, rfl⟩))
    rw [hφe] at h
    rw [← h, ← sum_supp (x := x) (fun j => (M i j : ℝ) * d j)
      (fun j hj => by rw [hs j hj, mul_zero])]
    exact Finset.sum_congr rfl fun j _ => by rw [hde]
  have hnz : ∃ j, d j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hφ (LinearMap.ext fun y => ?_)
    rw [hφe, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [← hde, hcon, mul_zero]
  obtain ⟨y, hy, hlt⟩ := better hx hs hd hnz
  exact absurd (hmin y hy) (not_le.2 hlt)

/-- One denominator clears every coordinate of a least-support optimum.
Only row lengths on that support enter the bound. -/
theorem basic_denominator {K : ℕ} {y : C → ℝ} (hy : Opt M b c y)
    (hmin : ∀ z, Opt M b c z → (supp y).card ≤ (supp z).card)
    (hK : ∀ i, ∑ j ∈ supp y, M i j ^ 2 ≤ (K : ℤ)) :
    ∃ q : ℕ, 0 < q ∧ q ^ 2 ≤ K ^ (supp y).card ∧
      ∀ j, ∃ p : ℤ, (q : ℝ) * y j = (p : ℝ) := by
  classical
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
  -- the bound
  have hbound : D.natAbs ^ 2 ≤ K ^ (supp y).card := by
    have h1 := abs_det_le_prod_norm' N
    have h2 : ∏ i, Real.sqrt (∑ j, N i j ^ 2) ≤ ∏ _i : σ, Real.sqrt K := by
      gcongr with i
      have h3 : ∑ j : σ, (Nz i j) ^ 2 ≤ (K : ℤ) := by
        have : ∑ j ∈ univ.filter (fun j => y j ≠ 0), M (r i) j ^ 2 = ∑ j : σ, M (r i) j.1 ^ 2 :=
          Finset.sum_subtype _ (by simp) _
        exact this.symm.trans_le (hK (r i))
      have h4 : ((∑ j : σ, (Nz i j) ^ 2 : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by exact_mod_cast h3
      push_cast at h4
      exact h4
    have h := h1.trans h2
    rw [Finset.prod_const, Finset.card_univ, hdetN] at h
    have h5 : (D : ℝ) ^ 2 ≤ (K : ℝ) ^ Fintype.card σ := by
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)] at this
      exact this
    have h6 : D.natAbs ^ 2 ≤ K ^ Fintype.card σ := by
      have : ((D.natAbs ^ 2 : ℕ) : ℤ) = D ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq D
      have h7 : (D ^ 2 : ℤ) ≤ (K : ℤ) ^ Fintype.card σ := by exact_mod_cast h5
      exact_mod_cast this ▸ h7
    simpa only [σ, Fintype.card_subtype, supp] using h6
  -- Cramer's rule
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
  refine ⟨D.natAbs, Int.natAbs_pos.2 hD0, hbound, fun j => ?_⟩
  by_cases hj : y j = 0
  · exact ⟨0, by simp [hj]⟩
  · refine ⟨D.sign * ∑ k, Nz.adjugate ⟨j,hj⟩ k * b (r k), ?_⟩
    rw [hq, mul_assoc, Int.cast_mul]
    exact congrArg ((D.sign : ℝ) * ·) (hint ⟨j,hj⟩)

/-- **The optimum has a small denominator**: if every row of `M` has squared length at most
`K ≥ 1`, the denominator `q` satisfies `q² ≤ K ^ (number of variables)`. -/
theorem exists_denominator {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ i, ∑ j, M i j ^ 2 ≤ (K : ℤ))
    {x : C → ℝ} (hx : Opt M b c x) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ q ^ 2 ≤ K ^ Fintype.card C ∧ obj c x = p / q := by
  classical
  obtain ⟨y, hy, hmin⟩ := exists_basic hx
  have hval : obj c x = obj c y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  rw [hval]
  obtain ⟨q,hq,hb,hp⟩ := basic_denominator (K := K) hy hmin fun i =>
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (hK i)
  choose p hp using hp
  refine ⟨∑ j, c j * p j, q, hq,
    hb.trans (Nat.pow_le_pow_right hK1 (card_le_univ _)), ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hq0, obj, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, ← hp j]
  ring

end FracDenom.LPBasis
