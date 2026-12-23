/- Theorem A at base three and maximum degree four, using the Walsh subsequence
and padding by isolated vertices. -/
import FracDenom.Forcing3
import FracDenom.OneEdge

open Finset SimpleGraph
namespace FracDenom

theorem one_edge4 (N : ℕ) (hN : 1000000 ≤ N) :
    ∃ h : ℕ, 1000000 * 2 ^ h ≤ N ∧ N < 2000000 * 2 ^ h ∧
      ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
        fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ DegLE (G ⊔ edge u v) 4 ∧
        3 < fracChromaticNumber (G ⊔ edge u v) ∧
        fracChromaticNumber (G ⊔ edge u v) ≤ 3 + 1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge u v) = p / q →
          8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) ≤ q := by
  obtain ⟨h,hl,hu⟩ := scale_aff 1000000 0 N (by decide) (by simpa using hN)
  simp only [add_zero] at hl hu
  obtain ⟨V,_,_,G,x,y,hcard,hchi,hd,hxy,hn,hdeg,hlo,hup⟩ := WalshCircuit.one_edge3 h
  let e : V ↪ Fin N := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb (hcard.trans hl))
  have hG : fracChromaticNumber (G.map e) = 3 := by
    rw [fracChromaticNumber_map G e (by rw [hchi]; norm_num),hchi]
  have hG' := fracChromaticNumber_map (G ⊔ edge x y) e (by linarith)
  obtain ⟨H,u,v,huv,hnadj,hGH,hHG',hH,hcross⟩ :=
    exists_one_edge (map_monotone e (le_sup_left : G ≤ G ⊔ edge x y)) (le_of_eq hG) (hG'.symm ▸ hlo)
  have hup' := (fracChromaticNumber_mono hHG').trans (hG'.symm ▸ hup)
  have hHchi : fracChromaticNumber H = 3 :=
    le_antisymm hH (hG ▸ fracChromaticNumber_mono hGH)
  have hd' := (hdeg.map e).mono hHG'
  refine ⟨h,hl,by omega,H,u,v,huv,hnadj,hHchi,hd'.mono le_sup_left,hd',hcross,hup',?_⟩
  intro p q hq hpq
  have he := denom_ge (b := 3) (ε := 1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)))
    (by exact_mod_cast hcross) (by exact_mod_cast hup') hq hpq
  rwa [one_div_mul_eq_div,one_le_div (by positivity)] at he

/-- Numerical bound shared by the asymptotic denominator and rise estimates. -/
lemma log_scale3 {N r : ℕ} (hN : 4000000000000 ≤ N) (hmax : N < 2000000 * r) :
    (N : ℝ) * Real.log N / 4000000 ≤ Real.log ((8 * r ^ r : ℕ) : ℝ) := by
  have h1 : N ≤ 2000000 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr : (N : ℝ) / 2000000 ≤ r := by
    rw [div_le_iff₀ (by norm_num)]
    have : (N : ℝ) ≤ 2000000 * r := by exact_mod_cast h1
    linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hsq : ((2000000 : ℝ)) ^ 2 ≤ N := by
    have : 2000000 ^ 2 ≤ N := by norm_num; omega
    exact_mod_cast this
  have hlogr : Real.log N / 2 ≤ Real.log r := by
    have hdiv : Real.log ((N : ℝ) / 2000000) ≤ Real.log r := Real.log_le_log (by positivity) hr
    rw [Real.log_div hNpos.ne' (by norm_num)] at hdiv
    have h2 : 2 * Real.log 2000000 ≤ Real.log N := by
      have := Real.log_le_log (by positivity) hsq
      rwa [Real.log_pow] at this
    linarith
  have hmain : (N : ℝ) * Real.log N / 4000000 ≤ r * Real.log r := by
    have e : (N : ℝ) * Real.log N / 4000000 = ((N : ℝ) / 2000000) * (Real.log N / 2) := by ring
    rw [e]
    exact mul_le_mul hr hlogr (by positivity) hrpos.le
  have hcast : ((8 * r ^ r : ℕ) : ℝ) = 8 * (r : ℝ) ^ r := by push_cast; ring
  rw [hcast, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  linarith

/-- Simultaneous sharp asymptotic denominator and one-edge increase witnesses,
with a base-three starting graph and degree at most four. -/
theorem theorem_A3 (N : ℕ) (hN : 4000000000000 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (u v : Fin N), u ≠ v ∧ ¬ G.Adj u v ∧
      fracChromaticNumber G = 3 ∧ DegLE (G ⊔ edge u v) 4 ∧
      0 < fracChromaticNumber (G ⊔ edge u v) - 3 ∧
      fracChromaticNumber (G ⊔ edge u v) - 3 ≤ Real.exp (-((N : ℝ) * Real.log N / 4000000)) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge u v) = p / q →
        (N : ℝ) * Real.log N / 4000000 ≤ Real.log q := by
  obtain ⟨h,_,hmax,G,u,v,huv,hn,hchi,_,hd,hlo,hup,hden⟩ := one_edge4 N (by omega)
  have hs := log_scale3 hN hmax
  set R : ℝ := ((8 * (2 ^ h) ^ (2 ^ h) : ℕ) : ℝ) with hR
  have hRpos : 0 < R := by rw [hR]; positivity
  have hcast : 8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) = R := by rw [hR]; push_cast; ring
  rw [hcast] at hup
  have hexp := (Real.le_log_iff_exp_le hRpos).1 hs
  refine ⟨G,u,v,huv,hn,hchi,hd,by linarith,?_,fun p q hq hpq => ?_⟩
  · rw [Real.exp_neg]
    have h := inv_anti₀ (Real.exp_pos _) hexp
    rw [one_div] at hup
    linarith
  · have hle := hden p q hq hpq
    rw [hcast] at hle
    exact hs.trans (Real.log_le_log hRpos hle)

end FracDenom
