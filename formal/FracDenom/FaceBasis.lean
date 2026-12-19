/-
Supported rational representatives of a nonnegative affine slice. The
bound uses only the number of rows, independently of the right-hand side.
-/
import FracDenom.Peel

open Finset
namespace FracDenom.LPBasis
noncomputable section
open Classical
variable {R C : Type} [Fintype R] [Fintype C] {M : R → C → ℤ} {b : R → ℤ}
    {x y : C → ℝ} {c : C → ℤ} {n : ℕ}

def Clears (q : ℕ) (y : C → ℝ) := ∀ j, ∃ a : ℕ, (q : ℝ)*y j = a

/-- Small support, small common denominator and no new nonzero entries. -/
theorem supported (hM : ∀ i j, M i j ^ 2 ≤ 1) (hn : 0 < n) (hr : Fintype.card R ≤ n)
    (hx : Feas M b x) :
    ∃ y, Feas M b y ∧ (∀ j, x j = 0 → y j = 0) ∧ (supp y).card ≤ n ∧
      ∃ q, 0 < q ∧ q ≤ rayBound n ∧ Clears q y := by
  obtain ⟨z,hz,hz'⟩ := Loads.sparsify (fun i j => (M i j : ℝ)) x hx.1
  let w (j : C) : ℤ := if z j = 0 then 1 else 0
  have hw (j) : 0 ≤ (w j : ℝ) := by unfold w; split <;> simp
  have hzero : obj w z = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases h : z j = 0 <;> simp [w,h]
  have hop : Opt M b w z := by
    refine ⟨⟨hz.nonneg,fun i => (hz.same i).trans (hx.2 i)⟩,fun y hy => ?_⟩
    rw [hzero]
    exact sum_nonneg fun j _ => mul_nonneg (hw j) (hy.1 j)
  obtain ⟨y,hy,hmin⟩ := exists_basic hop
  have h0 := le_antisymm ((hy.2 _ hop.1).trans_eq hzero) (hzero ▸ hop.2 _ hy.1)
  have hs (j) (hj : x j = 0) : y j = 0 := by
    have he := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => mul_nonneg (hw j) (hy.1.1 j))).mp h0 j (mem_univ j)
    simpa [w,hz.sub j hj] using he
  have hcard : (supp y).card ≤ n := (hmin _ hop).trans (hz'.trans hr)
  have hbound (i) : ∑ j ∈ supp y, M i j ^ 2 ≤ (n : ℤ) := by
    calc
      _ ≤ ∑ _ ∈ supp y, (1 : ℤ) := sum_le_sum fun j _ => hM i j
      _ ≤ _ := by simpa using (show ((supp y).card : ℤ) ≤ n by exact_mod_cast hcard)
  obtain ⟨q,hq,hb,hm⟩ := basic_denominator hy hmin hbound
  refine ⟨y,hy.1,hs,hcard,q,hq,Nat.le_sqrt.mpr ?_,fun j => ?_⟩
  · simpa [sq] using hb.trans (Nat.pow_le_pow_right hn hcard)
  · obtain ⟨a,ha⟩ := hm j
    have h : (0 : ℝ) ≤ a := ha ▸ mul_nonneg (Nat.cast_nonneg q) (hy.1.1 j)
    refine ⟨a.toNat,ha.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ a by exact_mod_cast h)).symm

omit [Fintype R] in
theorem parallel (hx : Feas M b x) (hy : Feas M b y) :
    Balanced M (fun j => x j - y j) := by
  intro i
  simp only [mul_sub,sum_sub_distrib,hx.2,hy.2,sub_self]

omit [Fintype R] in
theorem Opt.on_face (hx : Opt M b c x) (hy : Feas M b y) (hs : ∀ j, x j = 0 → y j = 0) :
    Opt M b c y := by
  let d j := x j - y j
  have sub (j) (hj : x j = 0) : d j = 0 := by simp [d,hs j hj,hj]
  have ht : ∃ t : ℝ, 0 < t ∧ ∀ j, 0 ≤ x j + t*d j := by
    by_cases h : ∃ j, d j < 0
    · obtain ⟨t,hp,hn,-⟩ := ratio_test x d hx.1.1 sub h
      exact ⟨t,hp,hn⟩
    push Not at h
    exact ⟨1,one_pos,fun j => add_nonneg (hx.1.1 j) (mul_nonneg zero_le_one (h j))⟩
  obtain ⟨t,hp,hn⟩ := ht
  have hz := hx.2 _ (feas_add hx.1 (parallel hx.1 hy) hn)
  have hd : obj c d = obj c x - obj c y := by simp only [obj,d,mul_sub,sum_sub_distrib]
  rw [obj_add,hd] at hz
  have hw : obj c y ≤ obj c x := by nlinarith
  exact ⟨hy,fun z h => hw.trans (hx.2 z h)⟩


/-- The optimal face is bounded exactly when it has no distinct
coordinatewise comparable points. Only this implication is used. -/
def Antichain (M : R → C → ℤ) (b : R → ℤ) (c : C → ℤ) : Prop :=
  ∀ ⦃x y⦄, Opt M b c x → Opt M b c y → (∀ j, y j ≤ x j) → x = y

def Mixtures (P : (C → ℝ) → Prop) : Prop :=
  ∀ x y, P x → P y → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v = 1 →
    P (fun j => u*x j + v*y j)

/-- Test a convex property on all optimal points by testing normalized
bounded integral ones. All original zeros persist through the induction. -/
theorem Opt.induction_on_face (hM : ∀ i j, M i j ^ 2 ≤ 1) (hn : 0 < n)
    (hr : Fintype.card R ≤ n) (ha : Antichain M b c) (hx : Opt M b c x)
    (P : (C → ℝ) → Prop) (hp : Mixtures P)
    (base : ∀ y, Opt M b c y → (∀ j, x j = 0 → y j = 0) → (supp y).card ≤ n →
      ∀ q, 0 < q → q ≤ rayBound n → Clears q y → P y) : P x := by
  suffices aux : ∀ z, Opt M b c z → (∀ j, x j = 0 → z j = 0) → P z from
    aux x hx fun _ e => e
  intro z hz hs
  generalize he : (supp z).card = N
  induction N using Nat.strong_induction_on generalizing z with
  | ind N ih =>
    obtain ⟨y,hy,sub,hl,q,hq,hb,hw⟩ := supported hM hn hr hz.1
    have ho := hz.on_face hy sub
    have py := base y ho (fun j e => sub j (hs j e)) hl q hq hb hw
    by_cases eq : z = y
    · rwa [eq]
    let d j := z j - y j
    have sub' (j) (hj : z j = 0) : d j = 0 := by simp [d,sub j hj,hj]
    have neg : ∃ j, d j < 0 := by
      by_contra! h
      exact eq (ha hz ho fun j => sub_nonneg.mp (h j))
    obtain ⟨t,ht,hpos,hlt⟩ := ratio_test z d hz.1.1 sub' neg
    let a j := z j + t*d j
    have small : (supp a).card < N := by
      rw [← he]
      simpa [a,supp,loose] using hlt
    have he' (j) (hj : z j = 0) : a j = 0 := by simp [a,sub' j hj,hj]
    have ha' : Opt M b c a := hz.on_face (feas_add hz.1 (parallel hz.1 hy) hpos) he'
    have pa := ih _ small a ha' (fun j e => he' j (hs j e)) rfl
    have hd : 0 < 1+t := by positivity
    have hz' : z = fun j => 1/(1+t)*a j + (t/(1+t))*y j := by
      funext j
      unfold a d
      field_simp
      ring
    rw [hz']
    exact hp _ _ pa py _ _ (by positivity) (by positivity) (by rw [← add_div,div_self hd.ne'])

end
end FracDenom.LPBasis
