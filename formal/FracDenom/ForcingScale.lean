/- Elementary inversion of the digit radix and determinant estimates
in the sharp exact-forcing theorem. -/
import FracDenom.UniformForcing

open Finset
set_option maxHeartbeats 2000000
namespace FracDenom.Base3

noncomputable def forcingSize (q : ℕ) : ℝ :=
  1 + Real.log ((q : ℝ)+1) / Real.log (2 + Real.log ((q : ℝ)+1))

lemma forcingSize_ge_one (q : ℕ) : 1 ≤ forcingSize q := by
  have hq : (0 : ℝ) ≤ q := by positivity
  have h : 0 ≤ Real.log ((q : ℝ)+1) := Real.log_nonneg (by linarith)
  have h' : 0 ≤ Real.log (2 + Real.log ((q : ℝ)+1)) := Real.log_nonneg (by linarith)
  unfold forcingSize
  linarith [div_nonneg h h']

/-- The least power-of-two radix whose r-digit expansion fits q. -/
theorem exists_radix (q : ℕ) (hq : 4 ≤ q) :
    ∃ h : ℕ, 4 ≤ 2 ^ h ∧ 2 ^ h ≤ q ∧ q < (2 ^ h) ^ (2 ^ h) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 12 * forcingSize q := by
  have hex : ∃ h : ℕ, q < (2 ^ h) ^ (2 ^ h) := by
    obtain ⟨h,hh⟩ := exists_scale q
    exact ⟨h,by omega⟩
  let h := Nat.find hex
  have hsmall : q < (2 ^ h) ^ (2 ^ h) := Nat.find_spec hex
  have hh : 2 ≤ h := by
    by_contra hn
    have : h = 0 ∨ h = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hsmall; norm_num at hsmall; omega
    · rw [h1] at hsmall; norm_num at hsmall; omega
  let m := 2 ^ (h-1)
  let r := 2 ^ h
  have hm : 2 ≤ m := by
    change 2^1 ≤ 2^(h-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : r = 2 * m := by
    unfold r m
    rw [← pow_succ']; congr 1; omega
  have hprev : m ^ m ≤ q := by
    have hmin := Nat.find_min hex (show h-1 < Nat.find hex by change h-1 < h; omega)
    exact Nat.le_of_not_gt hmin
  have hrq : r ≤ q := by
    have h2 : m^2 ≤ m^m := Nat.pow_le_pow_right (by omega) hm
    have h3 : 2*m ≤ m^2 := by nlinarith
    omega
  have hr : 4 ≤ r := by omega
  refine ⟨h,hr,hrq,hsmall,?_⟩
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have heR : (r : ℝ) = 2 * m := by exact_mod_cast he
  have hrpos : (0 : ℝ) < r := by linarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlogm2 : Real.log (r : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have hmono := Real.log_le_log hrpos
      (show (r : ℝ) ≤ (m : ℝ)^2 by rw [heR]; nlinarith)
    rwa [Real.log_pow] at hmono
  have hlow : (m : ℝ) * Real.log m ≤ Real.log ((q : ℝ)+1) := by
    have hle : ((m : ℝ)^m) ≤ (q : ℝ)+1 := by exact_mod_cast (show m^m ≤ q+1 by omega)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ)^m) hle
    rwa [Real.log_pow] at hl
  have hhigh : Real.log ((q : ℝ)+1) ≤ (r : ℝ)*Real.log r := by
    change q < r^r at hsmall
    have hle : (q : ℝ)+1 ≤ (r : ℝ)^r := by exact_mod_cast (show q+1 ≤ r^r by omega)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (q : ℝ)+1) hle
    rwa [Real.log_pow] at hl
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hlogq : 0 ≤ Real.log ((q : ℝ)+1) := Real.log_nonneg (by linarith)
  have hdenpos : 0 < Real.log (2+Real.log ((q : ℝ)+1)) := Real.log_pos (by linarith)
  have hden : Real.log (2+Real.log ((q : ℝ)+1)) ≤ 3*Real.log (r : ℝ) := by
    have hlogle : Real.log (r : ℝ) ≤ r := Real.log_le_sub_one_of_pos hrpos |>.trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlogle hrpos.le
    have hle : 2+Real.log ((q : ℝ)+1) ≤ (r : ℝ)^3 := by
      nlinarith [mul_nonneg (show 0 ≤ (r : ℝ)-4 by linarith) (sq_nonneg (r : ℝ))]
    have hh := Real.log_le_log (by linarith : (0 : ℝ) < 2+Real.log ((q : ℝ)+1)) hle
    rwa [Real.log_pow] at hh
  have hlow' : (r : ℝ)*Real.log r ≤ 4*Real.log ((q : ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_left hlogm2 hmpos.le
    calc
      (r : ℝ)*Real.log r = (2 * (m : ℝ))*Real.log r := congrArg (fun x : ℝ => x * Real.log r) heR
      _ ≤ _ := by linarith
  have hratio : (r : ℝ) ≤ 12 * (Real.log ((q : ℝ)+1) /
      Real.log (2+Real.log ((q : ℝ)+1))) := by
    rw [← mul_div_assoc,le_div_iff₀ hdenpos]
    have hh := mul_le_mul_of_nonneg_left hden hrpos.le
    linarith
  unfold forcingSize
  change (r : ℝ) ≤ _
  linarith

/-- Invert the determinant lower bound in the normalization of the upper bound. -/
theorem forcingSize_lower {N q : ℕ} (hN : 2 ≤ N) (hq : 0 < q)
    (hdet : q^2 ≤ N^N) : forcingSize q ≤ 4 * N := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNP : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hdetR : ((q : ℝ))^2 ≤ (N : ℝ)^N := by exact_mod_cast hdet
  have hdetlog := Real.log_le_log (by positivity : (0 : ℝ) < ((q : ℝ))^2) hdetR
  rw [Real.log_pow,Real.log_pow] at hdetlog
  norm_num at hdetlog
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : Real.log ((q : ℝ)+1) ≤ Real.log 2 + Real.log (q : ℝ) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < (q : ℝ)+1) (show (q : ℝ)+1 ≤ 2*q by linarith)
    rwa [Real.log_mul (by norm_num) hqR.ne'] at hh
  have ht : 0 ≤ Real.log ((q : ℝ)+1) := Real.log_nonneg (by linarith)
  have hlog2 : (1/2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hdpos : 0 < Real.log (2 + Real.log ((q : ℝ)+1)) := Real.log_pos (by linarith)
  have hd₂ : (1/2 : ℝ) ≤ Real.log (2+Real.log ((q : ℝ)+1)) :=
    hlog2.le.trans (Real.log_le_log (by norm_num) (by linarith))
  have hratio : Real.log ((q : ℝ)+1) / Real.log (2+Real.log ((q : ℝ)+1)) ≤ 3*(N : ℝ) := by
    rw [div_le_iff₀ hdpos]
    by_cases hsmall : Real.log ((q : ℝ)+1) ≤ N
    · have hh := mul_le_mul_of_nonneg_left hd₂ (show 0 ≤ 3*(N : ℝ) by positivity)
      linarith
    · have hdN : Real.log (N : ℝ) ≤ Real.log (2+Real.log ((q : ℝ)+1)) :=
        Real.log_le_log hNP (by linarith)
      have hl2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hNR
      have hh := mul_le_mul_of_nonneg_left hdN (show 0 ≤ 3*(N : ℝ) by positivity)
      have hnlog : Real.log (N : ℝ) ≤ (N : ℝ) * Real.log N := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith) hlogN.le
        simpa using this
      linarith
  unfold forcingSize
  linarith

end FracDenom.Base3

namespace FracDenom.Base3
open Finset SimpleGraph WalshCircuit.DigitBank

noncomputable def binaryCost (p q : ℕ) : ℕ :=
  33 * (12 + 6 * 1 + 20151 *
    ∑ r, (supportSize (forceA q) r + 1) * rowLength (forceA q) (forceC p) r)

noncomputable def uniformConstant : ℕ :=
  25200000 + ∑ p : Fin 4, ∑ q : Fin 4, binaryCost p q

private lemma finiteCost_le (f : ℕ → ℕ → ℕ) {p q : ℕ} (hp : p < 4) (hq : q < 4) :
    f p q ≤ ∑ i : Fin 4, ∑ j : Fin 4, f i j := by
  let i : Fin 4 := ⟨p,hp⟩
  let j : Fin 4 := ⟨q,hq⟩
  have h1 : f i j ≤ ∑ j : Fin 4, f i j :=
    Finset.single_le_sum (f := fun j : Fin 4 => f i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : (∑ j : Fin 4, f i j) ≤ ∑ i : Fin 4, ∑ j : Fin 4, f i j :=
    Finset.single_le_sum (f := fun i : Fin 4 => ∑ j : Fin 4, f i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact h1.trans h2

lemma binaryCost_small {p q : ℕ} (hp : p < 4) (hq : q < 4) :
    binaryCost p q ≤ uniformConstant :=
  (finiteCost_le binaryCost hp hq).trans (Nat.le_add_left _ _)

/-- The uniform sharp upper bound of Theorem A′ with integral realization at scale q. -/
theorem exact_mass3 (p q : ℕ) (hq : 0 < q) (hp : p ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      DegLE (joinAB G A B) 4 ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w A B = (p : ℝ) / q) ∧
      (∃ lam : IntColoring G 3 q, intEvent lam.w A B = p) ∧
      (Fintype.card V : ℝ) ≤ uniformConstant * forcingSize q := by
  by_cases hlarge : 4 ≤ q
  · obtain ⟨h,hr,hrq,hsmall,hlog⟩ := exists_radix q hlarge
    obtain ⟨V,i1,i2,G,A,B,hχ,hd,ha,hb,hab,hjoin,hforce,hlam,hN⟩ :=
      uniform_radix h p q hr hrq hp hsmall
    refine ⟨V,i1,i2,G,A,B,hχ,hd,ha,hb,hab,hjoin,hforce,hlam,?_⟩
    have hNr : (Fintype.card V : ℝ) ≤ 2100000 * ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hN
    have hC : (25200000 : ℝ) ≤ uniformConstant := by
      exact_mod_cast (show 25200000 ≤ uniformConstant from Nat.le_add_right 25200000 _)
    have hh := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2100000)
    have hh' := mul_le_mul_of_nonneg_right hC (show 0 ≤ forcingSize q from (by have := forcingSize_ge_one q; linarith))
    linarith
  · obtain ⟨V,i1,i2,G,A,B,hχ,hd,ha,hb,hab,hjoin,hforce,hlam,hN⟩ := exact_mass3_binary p q hq hp
    refine ⟨V,i1,i2,G,A,B,hχ,hd,ha,hb,hab,hjoin,hforce,hlam,?_⟩
    have hN' : Fintype.card V ≤ uniformConstant :=
      hN.trans (binaryCost_small (by omega) (by omega))
    have hNr : (Fintype.card V : ℝ) ≤ uniformConstant := by exact_mod_cast hN'
    exact hNr.trans (by nlinarith [forcingSize_ge_one q,show (0 : ℝ) ≤ uniformConstant by positivity])

/-- Sharp lower bound independent of palette, degree and construction. -/
theorem exact_mass3_lower {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) {p q : ℕ} (hq : 0 < q) (hcop : p.Coprime q)
    (hN : 2 ≤ Fintype.card V)
    (hforced : ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
      eventMass f.w A B = (p : ℝ) / q) :
    forcingSize q ≤ 4 * (Fintype.card V : ℝ) :=
  forcingSize_lower hN hq (forced_mass_denominator G A B hq hcop hforced)

/-- The complete sharp exact forcing theorem, including the one-edge consequence
for numerator one, with the same size estimate. -/
theorem theorem_Aprime3 (p q : ℕ) (hq : 0 < q) (hp : p ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      DegLE (joinAB G A B) 4 ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w A B = (p : ℝ) / q) ∧
      (Fintype.card V : ℝ) ≤ uniformConstant * forcingSize q ∧
      (p = 1 → ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ DegLE (G ⊔ edge x y) 4 ∧
        3 < fracChromaticNumber (G ⊔ edge x y) ∧
        fracChromaticNumber (G ⊔ edge x y) ≤ 3 + 1 / q ∧
        ∀ a : ℤ, ∀ b : ℕ, 0 < b → fracChromaticNumber (G ⊔ edge x y) = a / b → q ≤ b) := by
  obtain ⟨V,i1,i2,G,A,B,hχ,hd,ha,hb,hab,hjoin,hforce,_,hN⟩ := exact_mass3 p q hq hp
  by_cases h : p = 1
  · subst p
    have hlt := lt_fracChromaticNumber_joinAB hab (fun f h => by rw [hforce f (h.trans hχ)]; positivity)
    obtain ⟨f,hf⟩ := exists_optimal G
    have hup := fracChromaticNumber_joinAB_le f hab
    rw [hforce f (hf.trans hχ),hf,hχ] at hup
    have hlt' : 3 < fracChromaticNumber (joinAB G A B) := hχ ▸ hlt
    obtain ⟨H,x,y,hxy,hn,hGH,hHJ,hH,hcross⟩ := exists_one_edge (le_joinAB A B) (le_of_eq hχ) hlt'
    have hHχ : fracChromaticNumber H = 3 :=
      le_antisymm hH (hχ ▸ fracChromaticNumber_mono hGH)
    have hde := hjoin.mono hHJ
    have hHjoin : joinAB H A B ≤ joinAB G A B := by
      intro a b hh
      rw [joinAB_adj] at hh
      rcases hh with hh | hh
      · exact hHJ ((show H ≤ H ⊔ edge x y from le_sup_left) hh)
      · exact joinAB_adj.2 (Or.inr hh)
    have hup' := (fracChromaticNumber_mono hHJ).trans hup
    refine ⟨V,i1,i2,H,A,B,hHχ,hde.mono le_sup_left,ha,hb,hab,hjoin.mono hHjoin,
      fun f hw => hforce (f.ofLE hGH) hw,hN,fun _ => ⟨x,y,hxy,hn,hde,hcross,hup',?_⟩⟩
    intro a b hb he
    have hden := denom_ge (b := 3) (ε := 1 / (q : ℝ))
      (by exact_mod_cast hcross) (by exact_mod_cast hup') hb he
    rw [one_div_mul_eq_div,one_le_div (by exact_mod_cast hq : (0 : ℝ) < q)] at hden
    exact_mod_cast hden
  · exact ⟨V,i1,i2,G,A,B,hχ,hd,ha,hb,hab,hjoin,hforce,hN,fun hh => (h hh).elim⟩

end FracDenom.Base3
