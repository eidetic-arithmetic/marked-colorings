/-
The asymptotic forms of Theorem A, stated without auxiliary definitions.

* `log_sd_theta`: `log sd(N) = Θ(N log N)`.  For every `N` there is, for every graph on `N`
  vertices, a denominator `q` of `χ_f` with `log q ≤ ½ N log N`; and for `N ≥ 40608²` some
  graph on `N` vertices (with maximum degree at most `17`) has every denominator `q` of its
  `χ_f` satisfying `log q ≥ N log N / 81216`.  Since the reduced denominator divides every
  denominator, these two statements say `N log N / 81216 ≤ log sd(N) ≤ ½ N log N`.
* `smallest_increase`: the smallest positive change of `χ_f` caused by adding one edge to a graph
  on `N` vertices is `exp(-Θ(N log N))`: every positive change between two graphs on `N` vertices
  is at least `exp(-N log N)`, and for `N ≥ 40608²` some one-edge change is positive and at most
  `exp(-N log N / 81216)`.

Both follow from `one_edge17`, `upper_bound_half` and `increase_ge'`, through `log_scale`.
-/
import FracDenom.OneEdge

open Finset SimpleGraph

namespace FracDenom

/-- The scale arithmetic: if `N ≥ 40608²` and `N < 20304 r + 5838`, then
`log(4 r^r) ≥ N log N / 81216`. -/
lemma log_scale {N r : ℕ} (hN : 1649009664 ≤ N) (hmax : N < 20304 * r + 5838) :
    (N : ℝ) * Real.log N / 81216 ≤ Real.log ((4 * r ^ r : ℕ) : ℝ) := by
  have h1 : N ≤ 40608 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr : (N : ℝ) / 40608 ≤ r := by
    rw [div_le_iff₀ (by norm_num)]
    have : (N : ℝ) ≤ 40608 * r := by exact_mod_cast h1
    linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr1)
  have hsq : ((40608 : ℝ)) ^ 2 ≤ N := by
    have : 40608 ^ 2 ≤ N := by norm_num; omega
    exact_mod_cast this
  -- `log r ≥ log N - log 40608 ≥ log N / 2`
  have hlogr : Real.log N / 2 ≤ Real.log r := by
    have hdiv : Real.log ((N : ℝ) / 40608) ≤ Real.log r :=
      Real.log_le_log (by positivity) hr
    rw [Real.log_div hNpos.ne' (by norm_num)] at hdiv
    have h2 : 2 * Real.log 40608 ≤ Real.log N := by
      have := Real.log_le_log (by positivity) hsq
      rwa [Real.log_pow] at this
    linarith
  have hmain : (N : ℝ) * Real.log N / 81216 ≤ r * Real.log r := by
    have e : (N : ℝ) * Real.log N / 81216 = ((N : ℝ) / 40608) * (Real.log N / 2) := by ring
    rw [e]
    exact mul_le_mul hr hlogr (by positivity) hrpos.le
  have hcast : ((4 * r ^ r : ℕ) : ℝ) = 4 * (r : ℝ) ^ r := by push_cast; ring
  rw [hcast, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  linarith

/-- **`log sd(N) = Θ(N log N)`**, with explicit constants and without a definition of `sd`:
every graph on `N` vertices has a denominator `q` of `χ_f` with `log q ≤ ½ N log N`, and for
`N ≥ 40608²` some graph on `N` vertices, of maximum degree at most `17`, has every denominator
of `χ_f` at least `exp(N log N / 81216)`. -/
theorem log_sd_theta (N : ℕ) :
    (∀ G : SimpleGraph (Fin N), ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ fracChromaticNumber G = p / q ∧
      Real.log q ≤ (N : ℝ) * Real.log N / 2) ∧
    (1649009664 ≤ N → ∃ G : SimpleGraph (Fin N), DegLE G 17 ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber G = p / q →
        (N : ℝ) * Real.log N / 81216 ≤ Real.log q) := by
  refine ⟨fun G => ?_, fun hN => ?_⟩
  · obtain ⟨p, q, hq, hqs, hpq⟩ := upper_bound_half G
    rw [Fintype.card_fin] at hqs
    refine ⟨p, q, hq, hpq, ?_⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hqs' : ((q : ℝ)) ^ 2 ≤ (N : ℝ) ^ N := by exact_mod_cast hqs
    have hlog := Real.log_le_log (by positivity) hqs'
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · obtain ⟨h, -, hmax, G, u, v, -, -, -, -, -, hdeg, hden⟩ := one_edge17 N (by omega)
    refine ⟨G ⊔ edge u v, hdeg, fun p q hq hpq => ?_⟩
    have hle := hden p q hq hpq
    have hsc := log_scale hN hmax
    have hpos : (0 : ℝ) < ((4 * (2 ^ h) ^ (2 ^ h) : ℕ) : ℝ) := by positivity
    have hle' : ((4 * (2 ^ h) ^ (2 ^ h) : ℕ) : ℝ) ≤ q := by exact_mod_cast hle
    have hmono := Real.log_le_log hpos hle'
    linarith

/-- **The smallest positive one-edge change of `χ_f` on `N` vertices is `exp(-Θ(N log N))`**:
every positive change of `χ_f` between two graphs on `N` vertices is at least `exp(-N log N)`, and
for `N ≥ 40608²` adding one edge to some graph on `N` vertices with `χ_f = 6`, keeping the maximum
degree at most `17`, changes `χ_f` by a positive amount at most `exp(-N log N / 81216)`. -/
theorem smallest_increase (N : ℕ) :
    (∀ G G' : SimpleGraph (Fin N), fracChromaticNumber G < fracChromaticNumber G' →
      Real.exp (-((N : ℝ) * Real.log N)) ≤ fracChromaticNumber G' - fracChromaticNumber G) ∧
    (1649009664 ≤ N → ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
      fracChromaticNumber G = 6 ∧ DegLE (G ⊔ edge u v) 17 ∧
      0 < fracChromaticNumber (G ⊔ edge u v) - fracChromaticNumber G ∧
      fracChromaticNumber (G ⊔ edge u v) - fracChromaticNumber G ≤
        Real.exp (-((N : ℝ) * Real.log N / 81216))) := by
  refine ⟨fun G G' hlt => ?_, fun hN => ?_⟩
  · have h := increase_ge' hlt
    rw [Fintype.card_fin] at h
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at h ⊢; linarith
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast h0
      have e : Real.exp (-((N : ℝ) * Real.log N)) = 1 / (N : ℝ) ^ N := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hNpos, one_div]
      rw [e]; exact h
  · obtain ⟨h, -, hmax, G, u, v, huv, hnadj, hG, hlow, hup, hdeg, -⟩ := one_edge17 N (by omega)
    refine ⟨G, u, v, huv, hnadj, hG, hdeg, by rw [hG]; linarith, ?_⟩
    have hsc := log_scale hN hmax
    set R : ℝ := ((4 * (2 ^ h) ^ (2 ^ h) : ℕ) : ℝ) with hR
    have hRpos : 0 < R := by rw [hR]; positivity
    have hcast : 4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) = R := by rw [hR]; push_cast; ring
    rw [hcast] at hup
    have hexp : Real.exp ((N : ℝ) * Real.log N / 81216) ≤ R :=
      (Real.le_log_iff_exp_le hRpos).1 hsc
    rw [hG, Real.exp_neg]
    have : 1 / R ≤ (Real.exp ((N : ℝ) * Real.log N / 81216))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos _) hexp
    linarith

end FracDenom
