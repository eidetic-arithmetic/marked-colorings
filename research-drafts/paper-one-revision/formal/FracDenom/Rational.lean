/-
The fractional chromatic number is rational, with denominator at most `|V|!`.

This is the classical fact that a linear program with integral data attains its
optimum at a basic solution, made quantitative by Cramer's rule.

Proof.
* Among optimal colorings choose one minimizing `Φ = |support| + |non-tight rows|`,
  where a row `v` is tight if its coverage is exactly `1`.
* (`exists_better`) If some nonzero direction `d` supported on the support has zero
  coverage on every tight row, moving along `±d` (the sign chosen so that the weight
  does not increase) until the first support weight vanishes or the first non-tight
  row becomes tight gives an optimal coloring with smaller `Φ`.  This is the shared
  ratio test `ratio_test` (`RatioTest.lean`), applied to the rows `w ≥ 0`, `cov w ≥ 1`;
  `Φ` is exactly the number of rows that are not tight.  Using `Φ` rather than
  the support size alone avoids the usual small-`ε` argument.
* Hence the tight rows, restricted to the support, span `ℝ^support`.  A basis among
  them is a square `0/1` matrix `B` with `B w = 1` and `det B ≠ 0`.
* `adjugate B * B = det B • 1` gives `det B • w = adjugate B *ᵥ 1`, an integer vector,
  and `|det B| ≤ |support|! ≤ |V|!` by `Matrix.det_le`.
-/
import FracDenom.Basic
import FracDenom.RatioTest
import FracDenom.Hadamard

open Finset
open scoped Matrix

namespace FracDenom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### Coverage is linear -/

lemma cov_add_smul (w d : Finset V → ℝ) (t : ℝ) (v : V) :
    cov (fun I => w I + t * d I) v = cov w v + t * cov d v := by
  simp only [cov, Finset.sum_add_distrib, Finset.mul_sum]

/-! ### The potential -/

/-- The support of a coloring. -/
noncomputable def supp (f : FracColoring G) : Finset (Finset V) :=
  univ.filter fun I => f.w I ≠ 0

/-- The rows that are not tight. -/
noncomputable def slack (f : FracColoring G) : Finset V :=
  univ.filter fun v => cov f.w v ≠ 1

/-- The potential minimized by a basic optimal coloring. -/
noncomputable def pot (f : FracColoring G) : ℕ := (supp f).card + (slack f).card

/-! ### The improvement step -/

/-- The potential counts the rows `w I ≥ 0` and `cov w v - 1 ≥ 0` that are not tight. -/
lemma card_loose_rows (w : Finset V → ℝ) :
    (univ.filter fun x : Finset V ⊕ V =>
      Sum.elim (fun I => w I) (fun v => cov w v - 1) x ≠ 0).card =
    (univ.filter fun I => w I ≠ 0).card + (univ.filter fun v => cov w v ≠ 1).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp_all [sub_eq_zero]

/-- One improvement step, in a direction `D` of nonpositive total weight: the ratio test
(`ratio_test`) on the rows `w I ≥ 0` and `cov w v ≥ 1`. -/
lemma exists_better_aux (f : FracColoring G) (hopt : f.weight = fracChromaticNumber G)
    (D : Finset V → ℝ) (hsupp : ∀ I, f.w I = 0 → D I = 0) (hne : ∃ I, D I ≠ 0)
    (htight : ∀ v, cov f.w v = 1 → cov D v = 0) (hsum : ∑ I, D I ≤ 0) :
    ∃ f' : FracColoring G, f'.weight = fracChromaticNumber G ∧ pot f' < pot f := by
  classical
  -- some coordinate of `D` is negative
  obtain ⟨I₀, hI₀⟩ : ∃ I, D I < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨J, hJ⟩ := hne
    have h0 : ∑ I, D I = 0 := le_antisymm hsum (Finset.sum_nonneg fun I _ => hcon I)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun I _ => hcon I)] at h0
    exact hJ (h0 J (Finset.mem_univ J))
  -- the ratio test on the rows
  let a : Finset V ⊕ V → ℝ := Sum.elim (fun I => f.w I) (fun v => cov f.w v - 1)
  let b : Finset V ⊕ V → ℝ := Sum.elim D (fun v => cov D v)
  obtain ⟨t, ht, hnn, hcard⟩ := ratio_test a b
    (by rintro (I | v)
        · exact f.nonneg I
        · have : 1 ≤ cov f.w v := f.cover v
          simp only [a, Sum.elim_inr]; linarith)
    (by rintro (I | v) h
        · exact hsupp I h
        · exact htight v (by simp [a] at h; linarith))
    ⟨Sum.inl I₀, hI₀⟩
  let w' : Finset V → ℝ := fun I => f.w I + t * D I
  have hrow : ∀ s : ℝ, loose a b s = univ.filter fun x : Finset V ⊕ V =>
      Sum.elim (fun I => f.w I + s * D I) (fun v => cov (fun I => f.w I + s * D I) v - 1) x ≠ 0 := by
    intro s; ext x
    rcases x with I | v <;> simp [loose, a, b, cov_add_smul]
    ring_nf
  let f' : FracColoring G :=
    { w := w'
      nonneg := fun I => hnn (Sum.inl I)
      indep := fun I hI => by
        have h0 := f.indep I hI
        show f.w I + t * D I = 0
        rw [h0, hsupp I h0]; ring
      cover := fun v => by
        have := hnn (Sum.inr v)
        simp only [a, b, Sum.elim_inr] at this
        show 1 ≤ cov w' v
        rw [cov_add_smul]; linarith }
  have hweight : f'.weight = fracChromaticNumber G := by
    apply le_antisymm _ (fracChromaticNumber_le f')
    have : f'.weight = f.weight + t * ∑ I, D I := by
      simp only [FracColoring.weight, f', w', Finset.sum_add_distrib, Finset.mul_sum]
    rw [this, ← hopt]
    nlinarith
  refine ⟨f', hweight, ?_⟩
  have e1 : pot f' = (loose a b t).card := by
    rw [hrow, card_loose_rows]; rfl
  have e0 : pot f = (loose a b 0).card := by
    rw [hrow, card_loose_rows]; simp [pot, supp, slack]
  rw [e1, e0]; exact hcard

/-- **Improvement step.**  If a nonzero direction supported on the support of an
optimal coloring has zero coverage on every tight row, the potential can be lowered. -/
lemma exists_better (f : FracColoring G) (hopt : f.weight = fracChromaticNumber G)
    (D : Finset V → ℝ) (hsupp : ∀ I, f.w I = 0 → D I = 0) (hne : ∃ I, D I ≠ 0)
    (htight : ∀ v, cov f.w v = 1 → cov D v = 0) :
    ∃ f' : FracColoring G, f'.weight = fracChromaticNumber G ∧ pot f' < pot f := by
  by_cases hsum : ∑ I, D I ≤ 0
  · exact exists_better_aux f hopt D hsupp hne htight hsum
  · refine exists_better_aux f hopt (fun I => -D I) (fun I h => by simp [hsupp I h])
      (by obtain ⟨I, hI⟩ := hne; exact ⟨I, by simpa using hI⟩)
      (fun v h => ?_) (by rw [Finset.sum_neg_distrib]; linarith)
    have : cov (fun I => -D I) v = - cov D v := by simp [cov]
    rw [this, htight v h, neg_zero]

/-! ### A basic optimal coloring -/

/-- There is an optimal coloring whose potential cannot be lowered. -/
lemma exists_basic (G : SimpleGraph V) :
    ∃ f : FracColoring G, f.weight = fracChromaticNumber G ∧
      ∀ f' : FracColoring G, f'.weight = fracChromaticNumber G → pot f ≤ pot f' := by
  classical
  have hex : ∃ n, ∃ f : FracColoring G, f.weight = fracChromaticNumber G ∧ pot f = n := by
    obtain ⟨f, hf⟩ := exists_optimal G
    exact ⟨_, f, hf, rfl⟩
  obtain ⟨f, hf, hfn⟩ := Nat.find_spec hex
  refine ⟨f, hf, fun f' hf' => ?_⟩
  rw [hfn]
  exact Nat.find_min' hex ⟨f', hf', rfl⟩

/-! ### Linear algebra on the support -/

section LinAlg

variable (f : FracColoring G)

/-- The row of vertex `v`, restricted to the support. -/
noncomputable def suppRow (v : V) : {I : Finset V // f.w I ≠ 0} → ℝ :=
  fun I => if v ∈ I.1 then 1 else 0

/-- Sums of functions vanishing off the support may be taken over the support. -/
lemma sum_supp (g : Finset V → ℝ) (hg : ∀ I, f.w I = 0 → g I = 0) :
    ∑ I : {I : Finset V // f.w I ≠ 0}, g I.1 = ∑ I, g I := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun I => f.w I ≠ 0) (by simp) g]
  exact Finset.sum_filter_of_ne fun I _ h h0 => h (hg I h0)

/-- For a basic optimal coloring the tight rows span `ℝ^support`. -/
lemma span_tight_eq_top (hopt : f.weight = fracChromaticNumber G)
    (hmin : ∀ f' : FracColoring G, f'.weight = fracChromaticNumber G → pot f ≤ pot f') :
    Submodule.span ℝ (suppRow f '' {v | cov f.w v = 1}) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨φ, hφ, hker⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set d : {I : Finset V // f.w I ≠ 0} → ℝ := fun I => φ (fun J => if I = J then 1 else 0)
  have hφd : ∀ x, φ x = ∑ I, x I * d I := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [d, smul_eq_mul]
  let D : Finset V → ℝ := fun I => if h : f.w I ≠ 0 then d ⟨I, h⟩ else 0
  have hsupp : ∀ I, f.w I = 0 → D I = 0 := fun I h => by simp [D, h]
  have hne : ∃ I, D I ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hφ (LinearMap.ext fun x => ?_)
    rw [hφd, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun I _ => ?_
    have := hcon I.1
    have h2 : D I.1 = d I := by simp [D, I.2]
    rw [h2] at this
    rw [this, mul_zero]
  have hcovD : ∀ v, cov D v = φ (suppRow f v) := by
    intro v
    rw [hφd, cov_eq, ← sum_supp f (fun I => if v ∈ I then D I else 0)
      (fun I h => by simp [hsupp I h])]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h2 : D I.1 = d I := by simp [D, I.2]
    simp only [suppRow, h2]
    split_ifs <;> simp
  have htight : ∀ v, cov f.w v = 1 → cov D v = 0 := by
    intro v hv
    rw [hcovD]
    exact LinearMap.mem_ker.1 (hker (Submodule.subset_span ⟨v, hv, rfl⟩))
  obtain ⟨f', hf', hlt⟩ := exists_better f hopt D hsupp hne htight
  exact absurd (hmin f' hf') (not_le.2 hlt)

end LinAlg

/-! ### Rationality with a denominator bound -/

/-- An optimal fractional coloring has a common denominator bounded by the
absolute determinant of a square zero-one matrix of order at most the number
of vertices.  In particular the same bound applies to every event mass. -/
theorem exists_optimal_common_denominator (G : SimpleGraph V) :
    ∃ f : FracColoring G, f.weight = fracChromaticNumber G ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card V).factorial ∧
        q ^ 2 ≤ Fintype.card V ^ Fintype.card V ∧
        ∀ I, ∃ p : ℤ, f.w I = p / q := by
  classical
  obtain ⟨f, hopt, hmin⟩ := exists_basic G
  have hspan := span_tight_eq_top f hopt hmin
  set R := suppRow f '' {v | cov f.w v = 1} with hR
  obtain ⟨b, hbR, hbspan, hli⟩ := exists_linearIndependent ℝ R
  have hRfin : R.Finite := (Set.toFinite _).image _
  let _ : Fintype b := (hRfin.subset hbR).fintype
  let basis := Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan, hspan])
  have hcard : Fintype.card b = Fintype.card {I : Finset V // f.w I ≠ 0} := by
    have := Module.finrank_eq_card_basis basis
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let e : {I : Finset V // f.w I ≠ 0} ≃ b := Fintype.equivOfCardEq hcard.symm
  have hrow : ∀ i, ∃ v, cov f.w v = 1 ∧ suppRow f v = (e i).1 := fun i => hbR (e i).2
  choose vv hvv using hrow
  let Bz : Matrix {I : Finset V // f.w I ≠ 0} {I : Finset V // f.w I ≠ 0} ℤ :=
    Matrix.of fun i j => if vv i ∈ j.1 then 1 else 0
  let B := (Int.castRingHom ℝ).mapMatrix Bz
  have hBrow : ∀ i, B i = (e i).1 := by
    intro i; ext j
    rw [← (hvv i).2]
    simp only [B, Bz, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, suppRow]
    split_ifs <;> simp
  have hBunit : IsUnit B := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have : B.row = Subtype.val ∘ e := funext hBrow
    rw [this]
    exact hli.comp e e.injective
  have hdet : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).1 hBunit).ne_zero
  let x : {I : Finset V // f.w I ≠ 0} → ℝ := fun I => f.w I.1
  have hBx : B *ᵥ x = 1 := by
    ext i
    have h1 := (hvv i).1
    rw [Pi.one_apply, ← h1, cov_eq, ← sum_supp f (fun I => if vv i ∈ I then f.w I else 0)
      (fun I h => by simp [h])]
    simp only [Matrix.mulVec, dotProduct, x, B, Bz, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have key : B.det • x = B.adjugate *ᵥ 1 := by
    rw [← hBx, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- integrality
  set Dz := Bz.det with hDz
  have hdetB : B.det = (Dz : ℝ) := by
    have := (Int.castRingHom ℝ).map_det Bz
    rw [hDz]; exact this.symm
  have hadj : B.adjugate = (Int.castRingHom ℝ).mapMatrix Bz.adjugate := by
    rw [RingHom.map_adjugate]
  have hDz0 : Dz ≠ 0 := by
    intro h; apply hdet; rw [hdetB, h, Int.cast_zero]
  -- the determinant bound
  have hbound : |Dz| ≤ (Fintype.card {I : Finset V // f.w I ≠ 0}).factorial := by
    have := Matrix.det_le (A := Bz) (abv := AbsoluteValue.abs) (x := 1) (fun i j => by
      simp only [Bz, Matrix.of_apply]; split_ifs <;> simp)
    simpa using this
  have hinj : Function.Injective vv := by
    intro i j hij
    have : (e i).1 = (e j).1 := by rw [← (hvv i).2, ← (hvv j).2, hij]
    exact e.injective (Subtype.ext this)
  have hcardV : Fintype.card {I : Finset V // f.w I ≠ 0} ≤ Fintype.card V :=
    Fintype.card_le_of_injective vv hinj
  have hq : Dz.natAbs ≤ (Fintype.card V).factorial := by
    have h1 : (Dz.natAbs : ℤ) ≤ (Fintype.card {I : Finset V // f.w I ≠ 0}).factorial := by
      rw [Int.natCast_natAbs]; exact hbound
    have h2 := Nat.factorial_le hcardV
    omega
  have hsq : Dz.natAbs ^ 2 ≤ Fintype.card V ^ Fintype.card V := by
    have h1 := det_sq_le_of_zero_one Bz (fun i j => by
      simp only [Bz, Matrix.of_apply]; split_ifs <;> simp)
    rw [← hDz] at h1
    have h1' : Dz.natAbs ^ 2 ≤ Fintype.card {I : Finset V // f.w I ≠ 0} ^
        Fintype.card {I : Finset V // f.w I ≠ 0} := by
      have : ((Dz.natAbs ^ 2 : ℕ) : ℤ) = Dz ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq Dz
      exact_mod_cast this ▸ h1
    refine h1'.trans ?_
    set c := Fintype.card {I : Finset V // f.w I ≠ 0}
    set N := Fintype.card V
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have : c = 0 := by omega
      rw [this, hN]
    · exact (Nat.pow_le_pow_left hcardV c).trans (Nat.pow_le_pow_right hN hcardV)
  refine ⟨f, hopt, Dz.natAbs, Int.natAbs_pos.2 hDz0, hq, hsq, ?_⟩
  have hqR : ((Dz.natAbs : ℕ) : ℝ) = ((|Dz| : ℤ) : ℝ) := by
    rw [← Int.natCast_natAbs]; rfl
  have hDzR : (Dz : ℝ) ≠ 0 := by exact_mod_cast hDz0
  have hsign : (Dz.sign : ℝ) ≠ 0 := by
    rcases lt_or_gt_of_ne hDz0 with h | h <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  have habs : (|Dz| : ℤ) = Dz.sign * Dz := (Int.sign_mul_self_eq_abs Dz).symm
  intro I
  by_cases hI : f.w I = 0
  · exact ⟨0, by simp [hI]⟩
  let j : {J : Finset V // f.w J ≠ 0} := ⟨I,hI⟩
  refine ⟨Dz.sign * ∑ k, Bz.adjugate j k, ?_⟩
  have hD : (Dz : ℝ) * f.w I = ↑(∑ k, Bz.adjugate j k) := by
    have h := congrFun key j
    simp only [Pi.smul_apply, smul_eq_mul, x, hadj, Matrix.mulVec, dotProduct,
      Pi.one_apply, mul_one, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom] at h
    rw [hdetB] at h
    push_cast
    exact h
  rw [hqR, habs, eq_div_iff (by push_cast; exact mul_ne_zero hsign hDzR)]
  simp only [Int.cast_mul]
  rw [← hD]
  ring

/-- Every sum of weights of the common-denominator coloring has the same
denominator, including the total weight and every marked event. -/
theorem common_denominator_sum {f : FracColoring G} {q : ℕ}
    (h : ∀ I, ∃ p : ℤ, f.w I = p / q) (S : Finset (Finset V)) :
    ∃ p : ℤ, ∑ I ∈ S, f.w I = p / q := by
  classical
  choose p hp using h
  refine ⟨∑ I ∈ S, p I, ?_⟩
  simp only [hp, Int.cast_sum, Finset.sum_div]

/-- A reduced fraction forced on an event throughout the optimal face has
denominator squared at most `N^N`. This is the lower-bound half of exact forcing,
independent of the construction and of the base. -/
theorem forced_mass_denominator (G : SimpleGraph V) (A B : Finset V)
    {p q : ℕ} (hq : 0 < q) (hcop : p.Coprime q)
    (hforced : ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
      eventMass f.w A B = (p : ℝ) / q) :
    q ^ 2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨f,hf,d,hd,_,hbound,hweights⟩ := exists_optimal_common_denominator G
  obtain ⟨z,hz⟩ := common_denominator_sum hweights (univ.filter (MeetsBoth A B))
  change eventMass f.w A B = (z : ℝ) / d at hz
  have he : (p : ℝ) / q = (z : ℝ) / d := (hforced f hf).symm.trans hz
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hz0 : 0 ≤ z := by
    have hzR : (0 : ℝ) ≤ (z : ℝ) / d := by rw [← he]; positivity
    have h := mul_nonneg hzR hdr.le
    rw [div_mul_cancel₀ _ hdr.ne'] at h
    exact_mod_cast h
  have hm : (p : ℝ) * d = (z : ℝ) * q := (div_eq_div_iff hqr.ne' hdr.ne').1 he
  have hmN : p * d = z.toNat * q := by
    have hzN : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
    exact_mod_cast (show (p : ℝ) * d = (z.toNat : ℝ) * q by rw [hzN]; exact hm)
  have hqd : q ∣ d := hcop.symm.dvd_of_dvd_mul_left (by rw [hmN]; exact dvd_mul_left _ _)
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hd hqd) 2).trans hbound

/-- **The fractional chromatic number is rational**, with a denominator satisfying
the factorial and Hadamard bounds. -/
theorem fracChromaticNumber_eq_div' (G : SimpleGraph V) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card V).factorial ∧
      q ^ 2 ≤ Fintype.card V ^ Fintype.card V ∧ fracChromaticNumber G = p / q := by
  obtain ⟨f,hf,q,hq,hfac,hhad,h⟩ := exists_optimal_common_denominator G
  obtain ⟨p,hp⟩ := common_denominator_sum h Finset.univ
  exact ⟨p,q,hq,hfac,hhad,hf ▸ hp⟩

/-- **The fractional chromatic number is rational, with denominator at most `|V|!`.** -/
theorem fracChromaticNumber_eq_div (G : SimpleGraph V) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card V).factorial ∧
      fracChromaticNumber G = p / q := by
  obtain ⟨p, q, h0, h1, -, h3⟩ := fracChromaticNumber_eq_div' G
  exact ⟨p, q, h0, h1, h3⟩

/-- Rationality of the fractional chromatic number (the hypothesis of the earlier,
conditional version of the main theorem), now a theorem. -/
def FracChromaticRational : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ fracChromaticNumber G = p / q

theorem fracChromaticRational : FracChromaticRational := by
  intro V _ _ G
  obtain ⟨p, q, hq, -, h⟩ := fracChromaticNumber_eq_div G
  exact ⟨p, q, hq, h⟩

end FracDenom
