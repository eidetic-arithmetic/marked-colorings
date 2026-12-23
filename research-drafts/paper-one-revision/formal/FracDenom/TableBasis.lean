/-
A convex test on optimal points with a bound given by the product
of the squared row norms. The auxiliary objective is zero precisely
on points that use no new columns.
-/
import FracDenom.TreeOptimal

open Finset
namespace FracDenom.LPBasis

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] {M : R → C → ℤ}
    {b : R → ℤ} {x : C → ℝ} {c : C → ℤ} {K : R → ℕ}

theorem supported_prod (h₁ : ∀ i, 1 ≤ K i) (hK : ∀ i, ∑ j, M i j ^ 2 ≤ (K i : ℤ))
    (hx : Feas M b x) :
    ∃ y, Feas M b y ∧ (∀ j, x j = 0 → y j = 0) ∧
      ∃ q, 0 < q ∧ q^2 ≤ ∏ i, K i ∧ Clears q y := by
  classical
  let w (j : C) : ℤ := if x j = 0 then 1 else 0
  have hw (j) : 0 ≤ (w j : ℝ) := by unfold w; split <;> simp
  have hzero : obj w x = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases h : x j = 0 <;> simp [w,h]
  have hop : Opt M b w x := by
    refine ⟨hx,fun y hy => ?_⟩
    rw [hzero]
    exact sum_nonneg fun j _ => mul_nonneg (hw j) (hy.1 j)
  obtain ⟨y,q,hy,hq,hb,hm⟩ := optimal_denominator_prod h₁ hK hop
  have h0 := le_antisymm ((hy.2 _ hop.1).trans_eq hzero) (hzero ▸ hop.2 _ hy.1)
  have hs (j) (hj : x j = 0) : y j = 0 := by
    have he := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => mul_nonneg (hw j) (hy.1.1 j))).mp h0 j (mem_univ j)
    simpa [w,hj] using he
  refine ⟨y,hy.1,hs,q,hq,hb,fun j => ?_⟩
  obtain ⟨a,ha⟩ := hm j
  have h : (0 : ℝ) ≤ a := ha ▸ mul_nonneg (Nat.cast_nonneg q) (hy.1.1 j)
  refine ⟨a.toNat,ha.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ a by exact_mod_cast h)).symm

theorem Opt.induction_prod (h₁ : ∀ i, 1 ≤ K i) (hK : ∀ i, ∑ j, M i j ^ 2 ≤ (K i : ℤ))
    (ha : Antichain M b c) (hx : Opt M b c x)
    (P : (C → ℝ) → Prop) (hp : Mixtures P)
    (base : ∀ y, Opt M b c y → (∀ j, x j = 0 → y j = 0) →
      ∀ q, 0 < q → q^2 ≤ ∏ i, K i → Clears q y → P y) : P x := by
  suffices aux : ∀ z, Opt M b c z → (∀ j, x j = 0 → z j = 0) → P z from
    aux x hx fun _ e => e
  intro z hz hs
  generalize he : (supp z).card = N
  induction N using Nat.strong_induction_on generalizing z with
  | ind N ih =>
    obtain ⟨y,hy,sub,q,hq,hb,hw⟩ := supported_prod h₁ hK hz.1
    have ho := hz.on_face hy sub
    have py := base y ho (fun j e => sub j (hs j e)) q hq hb hw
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

end FracDenom.LPBasis
