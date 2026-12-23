/-
Rational points of rational polytopes.

For integer data `A, c`, every point of a bounded polytope `P = {x : A x ≤ c}` is a convex
combination of rational points of `P` (`ratComb`).  In particular a nonempty bounded
rational polytope has a rational point.  This is the fact behind the paper's sentences "a
nonempty rational polytope has a rational point" and "rational points are dense in each
nonempty rational face".

Proof: induction on the number of slack rows.  If the tight rows span the dual space, the
point solves a nonsingular integer system and is rational (adjugate).  Otherwise some
nonzero direction `z` is orthogonal to every tight row; boundedness gives a first slack
row to become tight in each of the directions `±z` (ratio test), and the point is a convex
combination of the two endpoints, which have fewer slack rows.
-/
import FracDenom.Basic
import FracDenom.RatioTest

open Finset
open scoped Matrix

namespace FracDenom.Poly

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin m → ℤ) (c : R → ℤ)

/-- The value of row `r` at `x`. -/
def val (r : R) (x : Fin m → ℝ) : ℝ := ∑ i, (A r i : ℝ) * x i

/-- Membership in `P = {x : A x ≤ c}`. -/
def Mem (x : Fin m → ℝ) : Prop := ∀ r, val A r x ≤ c r

/-- Rational points. -/
def IsRat (x : Fin m → ℝ) : Prop := ∃ y : Fin m → ℚ, ∀ i, x i = y i

/-- Convex combinations of rational points of `P`. -/
def RatComb (x : Fin m → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (θ : ι → ℝ) (y : ι → Fin m → ℝ), (∀ k, 0 ≤ θ k) ∧
    ∑ k, θ k = 1 ∧ (∀ k, Mem A c (y k) ∧ IsRat (y k)) ∧ x = ∑ k, θ k • y k

/-- The slack rows. -/
noncomputable def slackRows (x : Fin m → ℝ) : Finset R :=
  univ.filter fun r => val A r x ≠ c r

omit [Fintype R] [DecidableEq R] in
lemma val_add_smul (r : R) (x z : Fin m → ℝ) (t : ℝ) :
    val A r (x + t • z) = val A r x + t * val A r z := by
  simp only [val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => by ring

/-- The row vectors. -/
def rowv (r : R) : Fin m → ℝ := fun i => (A r i : ℝ)

variable {A c}

omit [DecidableEq R] in
/-- **Ratio test** (an instance of `ratio_test`).  If `z ≠ 0` is orthogonal to the tight rows of `x ∈ P` and `P` lies in
the unit box, some `t > 0` keeps `x + t z` in `P` and makes a slack row tight. -/
lemma ratio (hbox : ∀ x, Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) {x z : Fin m → ℝ}
    (hx : Mem A c x) (hz : z ≠ 0) (htight : ∀ r, val A r x = c r → val A r z = 0) :
    ∃ t : ℝ, 0 < t ∧ Mem A c (x + t • z) ∧
      (slackRows A c (x + t • z)).card < (slackRows A c x).card := by
  classical
  let Pos := univ.filter fun r => 0 < val A r z
  have hPos : Pos.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    have hmem : ∀ t : ℝ, 0 ≤ t → Mem A c (x + t • z) := by
      intro t ht r
      rw [val_add_smul]
      have := hne (Finset.mem_univ r); push Not at this
      nlinarith [hx r]
    have hb := hbox _ (hmem (2 / |z i|) (by positivity)) i
    have hxi := hbox x hx i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb
    have habs : 0 < |z i| := abs_pos.2 hi
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · rw [abs_of_neg hneg] at hb habs
      have : 2 / -z i * z i = -2 := by field_simp
      linarith [hb.1]
    · rw [abs_of_pos hpos] at hb habs
      have : 2 / z i * z i = 2 := by field_simp
      linarith [hb.2]
  obtain ⟨t, ht, hnn, hcard⟩ := ratio_test (fun r => (c r : ℝ) - val A r x)
    (fun r => -val A r z) (fun r => sub_nonneg.2 (hx r))
    (fun r h => by rw [htight r (by linarith)]; simp)
    (by obtain ⟨r, hr⟩ := hPos; exact ⟨r, by simp [Pos] at hr; linarith⟩)
  have e : ∀ s : ℝ, slackRows A c (x + s • z) =
      loose (fun r => (c r : ℝ) - val A r x) (fun r => -val A r z) s := by
    intro s; ext r
    simp only [slackRows, loose, Finset.mem_filter, Finset.mem_univ, true_and, val_add_smul]
    constructor <;> intro h h' <;> apply h <;> linarith
  refine ⟨t, ht, fun r => ?_, ?_⟩
  · rw [val_add_smul]; have := hnn r; linarith
  · have e0 := e 0
    rw [zero_smul, add_zero] at e0
    rw [e t, e0]; exact hcard

omit [DecidableEq R] in
/-- **A point whose tight rows span is rational.** -/
lemma isRat_of_span {x : Fin m → ℝ}
    (hspan : Submodule.span ℝ (rowv A '' {r | val A r x = c r}) = ⊤) : IsRat x := by
  classical
  set S := rowv A '' {r | val A r x = c r}
  obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent ℝ S
  have hSfin : S.Finite := (Set.toFinite _).image _
  let _ : Fintype b := (hSfin.subset hbS).fintype
  let basis := Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan, hspan])
  have hcard : Fintype.card b = m := by
    have := Module.finrank_eq_card_basis basis
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    exact this.symm
  let e : Fin m ≃ b := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  have hrow : ∀ i, ∃ r, val A r x = c r ∧ rowv A r = (e i).1 := fun i => hbS (e i).2
  choose rr hrr using hrow
  let Bz : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => A (rr i) j
  let B := (Int.castRingHom ℝ).mapMatrix Bz
  have hBrow : ∀ i, B i = (e i).1 := by
    intro i; ext j
    rw [← (hrr i).2]
    simp [B, Bz, rowv]
  have hBunit : IsUnit B := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have : B.row = Subtype.val ∘ e := funext hBrow
    rw [this]
    exact hli.comp e e.injective
  have hdet : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).1 hBunit).ne_zero
  have hBx : B *ᵥ x = fun i => (c (rr i) : ℝ) := by
    ext i
    rw [← (hrr i).1]
    simp [Matrix.mulVec, dotProduct, B, Bz, val]
  have key : B.det • x = B.adjugate *ᵥ (fun i => (c (rr i) : ℝ)) := by
    rw [← hBx, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdetB : B.det = (Bz.det : ℝ) := ((Int.castRingHom ℝ).map_det Bz).symm
  have hadj : B.adjugate = (Int.castRingHom ℝ).mapMatrix Bz.adjugate := by
    rw [RingHom.map_adjugate]
  have hDz : (Bz.det : ℝ) ≠ 0 := by rw [← hdetB]; exact hdet
  refine ⟨fun i => ((Bz.adjugate *ᵥ (fun i => c (rr i))) i : ℚ) / (Bz.det : ℚ), fun i => ?_⟩
  have hi := congrFun key i
  simp only [Pi.smul_apply, smul_eq_mul, hdetB, hadj] at hi
  simp only [Rat.cast_div, Rat.cast_intCast]
  rw [eq_div_iff hDz, mul_comm, hi]
  simp [Matrix.mulVec, dotProduct]

omit [DecidableEq R] in
/-- **Every point of a bounded rational polytope is a convex combination of rational
points.** -/
theorem ratComb (hbox : ∀ x, Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ x, Mem A c x → RatComb A c x := by
  classical
  suffices h : ∀ n, ∀ x, Mem A c x → (slackRows A c x).card = n → RatComb A c x from
    fun x hx => h _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  by_cases hspan : Submodule.span ℝ (rowv A '' {r | val A r x = c r}) = ⊤
  · exact ⟨Unit, inferInstance, fun _ => 1, fun _ => x, fun _ => zero_le_one, by simp,
      fun _ => ⟨hx, isRat_of_span hspan⟩, by simp⟩
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
  set z : Fin m → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
  have hφz : ∀ y, φ y = ∑ i, y i * z i := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [z, smul_eq_mul]
  have hval : ∀ r, val A r z = φ (rowv A r) := fun r => by
    rw [hφz]; simp [val, rowv]
  have hz : z ≠ 0 := by
    intro h0; apply hφ
    refine LinearMap.ext fun y => ?_
    rw [hφz, LinearMap.zero_apply]; simp [h0]
  have htight : ∀ r, val A r x = c r → val A r z = 0 := fun r hr => by
    rw [hval]; exact LinearMap.mem_ker.1 (hker (Submodule.subset_span ⟨r, hr, rfl⟩))
  have htight' : ∀ r, val A r x = c r → val A r (-z) = 0 := fun r hr => by
    have : val A r (-z) = -val A r z := by simp [val, Finset.sum_neg_distrib]
    rw [this, htight r hr, neg_zero]
  obtain ⟨t₁, ht₁, hm₁, hc₁⟩ := ratio hbox hx hz htight
  obtain ⟨t₂, ht₂, hm₂, hc₂⟩ := ratio hbox hx (neg_ne_zero.2 hz) htight'
  obtain ⟨ι₁, f₁, θ₁, y₁, hθ₁, hs₁, hy₁, he₁⟩ := ih _ (hn ▸ hc₁) _ hm₁ rfl
  obtain ⟨ι₂, f₂, θ₂, y₂, hθ₂, hs₂, hy₂, he₂⟩ := ih _ (hn ▸ hc₂) _ hm₂ rfl
  have hT : 0 < t₁ + t₂ := by linarith
  let a₁ := t₂ / (t₁ + t₂)
  let a₂ := t₁ / (t₁ + t₂)
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim (fun k => a₁ * θ₁ k) (fun k => a₂ * θ₂ k),
    Sum.elim y₁ y₂, ?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact mul_nonneg (div_nonneg ht₂.le hT.le) (hθ₁ k)
    · exact mul_nonneg (div_nonneg ht₁.le hT.le) (hθ₂ k)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂, mul_one, mul_one, ← add_div,
      div_eq_one_iff_eq hT.ne']
    ring
  · rintro (k | k)
    · exact hy₁ k
    · exact hy₂ k
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_smul, ← Finset.smul_sum, ← he₁, ← he₂]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, a₁, a₂]
    field_simp
    ring

/-! ### Clearing denominators of rational points -/

variable (A c)

omit [Fintype R] [DecidableEq R] in
/-- A rational point in the unit cube has an integral representative at
some positive scale, preserving every defining inequality. -/
lemma int_point {y : Fin m → ℝ} (hy : Poly.Mem A c y) (hr : Poly.IsRat y)
    (hbox : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ z : Fin m → ℕ, (∀ i, (z i : ℝ) = y i * s) ∧ (∀ i, z i ≤ s) ∧
      ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s := by
  classical
  obtain ⟨q, hq⟩ := hr
  let s : ℕ := ∏ i, (q i).den
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (q i).den_nz)
  have hint : ∀ i, ∃ n : ℤ, (n : ℝ) = y i * s := by
    intro i
    refine ⟨(q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ), ?_⟩
    rw [hq i]
    have : (s : ℝ) = (q i).den * ∏ j ∈ univ.erase i, ((q j).den : ℝ) := by
      simp only [s]; push_cast
      exact (Finset.mul_prod_erase _ (fun j => ((q j).den : ℝ)) (Finset.mem_univ i)).symm
    rw [this]
    have h1 : (q i : ℝ) * (q i).den = (q i).num := by exact_mod_cast Rat.mul_den_eq_num (q i)
    rw [← mul_assoc, h1]; push_cast; ring
  choose n hn using hint
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : ∀ i, 0 ≤ n i := fun i => by
    have : (0 : ℝ) ≤ n i := by rw [hn i]; exact mul_nonneg (hbox i).1 hsR.le
    exact_mod_cast this
  refine ⟨s, hs, fun i => (n i).toNat, fun i => ?_, fun i => ?_, fun r => ?_⟩
  · rw [← hn i]; exact_mod_cast Int.toNat_of_nonneg (hn0 i)
  · have : (n i : ℝ) ≤ s := by rw [hn i]; nlinarith [(hbox i).2]
    have : n i ≤ s := by exact_mod_cast this
    show (n i).toNat ≤ s
    omega
  · have h1 := hy r
    have : ((∑ i, A r i * ((n i).toNat : ℤ) : ℤ) : ℝ) ≤ ((c r * s : ℤ) : ℝ) := by
      push_cast
      have e : ∀ i, (((n i).toNat : ℕ) : ℝ) = y i * s := fun i => by
        rw [← hn i]; exact_mod_cast Int.toNat_of_nonneg (hn0 i)
      simp_rw [e]
      have : ∑ i, (A r i : ℝ) * (y i * s) = (∑ i, (A r i : ℝ) * y i) * s := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 hsR.le
    exact_mod_cast this

end FracDenom.Poly
