/-
The one-edge form of Theorem A and its corollaries.

* `fracChromaticNumber_mono`: adding edges does not decrease `χ_f`.
* `exists_one_edge`: if `G ≤ G'` and `χ_f(G) ≤ c < χ_f(G')`, adding the missing edges one
  at a time reaches a graph `H` and an edge `e` with `χ_f(H) ≤ c < χ_f(H + e)`.
* `increase_ge'`: a positive increase of `χ_f` between two graphs on `N` vertices is at least
  `N^{-N}` (Hadamard).
* `exact_mass6`: Theorem A′, the exact forced event mass `1/(4 r^r)` on the whole optimal face.
* `one_edge_free`, `one_edge17`: Theorem A with its explicit constants, through the affine
  vertex counts of `keyCard6` and `keyCard17` (`scale_aff`, `one_edge_of_key`).
* `nRise6_theta`: the least number of vertices of a one-edge rise from `6` into
  `(6, 6 + 1/k]` with `Δ ≤ 17` is `Θ(log k / log log k)`, upper constant `345600`.
-/
import FracDenom.Main
import FracDenom.Key6

open Finset SimpleGraph

namespace FracDenom

/-! ### Monotonicity and the one-edge step -/

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding edges does not decrease the fractional chromatic number. -/
lemma fracChromaticNumber_mono {G G' : SimpleGraph V} (h : G ≤ G') :
    fracChromaticNumber G ≤ fracChromaticNumber G' := by
  obtain ⟨f, hf⟩ := exists_optimal G'
  rw [← hf]
  exact fracChromaticNumber_le (FracColoring.ofLE h f)

/-- **One edge at a time.**  Between `G ≤ G'` with `χ_f(G) ≤ c < χ_f(G')` there is a graph
`H` and a single missing edge whose addition crosses `c`. -/
theorem exists_one_edge {G G' : SimpleGraph V} (hle : G ≤ G') {c : ℝ}
    (hG : fracChromaticNumber G ≤ c) (hG' : c < fracChromaticNumber G') :
    ∃ H : SimpleGraph V, ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧ G ≤ H ∧ H ⊔ edge u v ≤ G' ∧
      fracChromaticNumber H ≤ c ∧ c < fracChromaticNumber (H ⊔ edge u v) := by
  classical
  let miss : SimpleGraph V → ℕ := fun H =>
    (univ.filter fun p : V × V => G'.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2).card
  suffices key : ∀ n, ∀ H : SimpleGraph V, G ≤ H → H ≤ G' → miss H = n →
      fracChromaticNumber H ≤ c →
      ∃ H' : SimpleGraph V, ∃ u v : V, u ≠ v ∧ ¬ H'.Adj u v ∧ H ≤ H' ∧ H' ⊔ edge u v ≤ G' ∧
        fracChromaticNumber H' ≤ c ∧ c < fracChromaticNumber (H' ⊔ edge u v) by
    obtain ⟨H', u, v, h1, h2, h3, h4, h5, h6⟩ := key _ G le_rfl hle rfl hG
    exact ⟨H', u, v, h1, h2, h3, h4, h5, h6⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hGH hHG' hn hH
    by_cases hfull : ∀ x y, G'.Adj x y → H.Adj x y
    · exact absurd ((fracChromaticNumber_mono hfull).trans hH) (not_le.2 hG')
    push Not at hfull
    obtain ⟨u, v, huv', huv⟩ := hfull
    have hne : u ≠ v := G'.ne_of_adj huv'
    have hle1 : H ⊔ edge u v ≤ G' := sup_le hHG' ((edge_le_iff G').2 (Or.inr huv'))
    by_cases hcross : c < fracChromaticNumber (H ⊔ edge u v)
    · exact ⟨H, u, v, hne, huv, le_rfl, hle1, hH, hcross⟩
    · push Not at hcross
      have hlt : miss (H ⊔ edge u v) < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sup_adj, not_or] at hp ⊢
          exact ⟨hp.1, hp.2.1⟩
        · have hmem : (u, v) ∈ univ.filter fun p : V × V => G'.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2 := by
            simp [huv', huv]
          rw [← heq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sup_adj, not_or] at hmem
          exact hmem.2.2 ((edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
      obtain ⟨H', u', v', h1, h2, h3, h4, h5, h6⟩ :=
        ih _ hlt (H ⊔ edge u v) (hGH.trans le_sup_left) hle1 rfl hcross
      exact ⟨H', u', v', h1, h2, le_sup_left.trans h3, h4, h5, h6⟩

/-- **Hadamard's form**: a positive difference of two fractional chromatic numbers on `N`
vertices is at least `N^{-N}`. -/
theorem increase_ge' {G G' : SimpleGraph V}
    (hlt : fracChromaticNumber G < fracChromaticNumber G') :
    1 / ((Fintype.card V : ℝ) ^ Fintype.card V) ≤
      fracChromaticNumber G' - fracChromaticNumber G := by
  obtain ⟨p, q, hq, -, hqs, hpq⟩ := fracChromaticNumber_eq_div' G
  obtain ⟨p', q', hq', -, hqs', hpq'⟩ := fracChromaticNumber_eq_div' G'
  set F : ℝ := (Fintype.card V : ℝ) ^ Fintype.card V
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqs1 : (q : ℝ) ^ 2 ≤ F := by simp only [F]; exact_mod_cast hqs
  have hqs2 : (q' : ℝ) ^ 2 ≤ F := by simp only [F]; exact_mod_cast hqs'
  rw [hpq, hpq'] at hlt ⊢
  have hnum : (p : ℝ) * q' < p' * q := by
    rw [div_lt_div_iff₀ hqR hqR'] at hlt; linarith
  have hnumZ : p * (q' : ℤ) < p' * q := by exact_mod_cast hnum
  have hone : (p : ℝ) * q' + 1 ≤ p' * q := by exact_mod_cast hnumZ
  have hdiff : (p' : ℝ) / q' - p / q = (p' * q - p * q') / (q * q') := by
    field_simp
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hqs1
  have hqq : (q : ℝ) * q' ≤ F := by
    have h2 : ((q : ℝ) * q') ^ 2 ≤ F ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg ((q : ℝ)), sq_nonneg ((q' : ℝ))]
    exact (pow_le_pow_iff_left₀ (by positivity) hF0.le (by norm_num)).1 h2
  rw [hdiff, div_le_div_iff₀ hF0 (by positivity)]
  nlinarith

end General

lemma exists_scale (k : ℕ) : ∃ h : ℕ, 24 * k ≤ (2 ^ h) ^ (2 ^ h) := by
  refine ⟨24 * k, ?_⟩
  have h1 : 24 * k < 2 ^ (24 * k) := Nat.lt_two_pow_self
  exact h1.le.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)


lemma one_lt_log_log {x : ℝ} (hx : 16 ≤ x) : 1 < Real.log (Real.log x) := by
  have h2 := Real.log_two_gt_d9
  have he := Real.exp_one_lt_d9
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hL : Real.exp 1 < Real.log x := by
    have : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])]
  exact hL

/-! ### Six-entry tables: `χ_f(G) = 6` and `Δ ≤ 17` -/

open TableSystem in
/-- **The compulsory event of Theorem A′.**  For every `h`, with `r = 2^h`, a graph on at most
`10152 r + 5838` vertices with `χ_f = 6` has two disjoint two-vertex sets `A, B` such that every
optimal fractional coloring gives the event "a color class meets both `A` and `B`" mass
exactly `1 / (4 r^r)`; joining `A` to `B` keeps the maximum degree at most `17`. -/
theorem exact_mass6 (h : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      Fintype.card V ≤ 10152 * 2 ^ h + 5838 ∧ Disjoint A B ∧ A.card = 2 ∧ B.card = 2 ∧
      fracChromaticNumber G = 6 ∧
      (∀ f : FracColoring G, f.weight = 6 →
        eventMass f.w A B = 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h))) ∧
      DegLE (joinAB G A B) 17 := by
  obtain ⟨T, _, _, hn, C, tA, tB, EA, EB, hne, hcA, hcB, ⟨μ, hμ⟩, hex, hdeg⟩ := keyCard17 h
  have hb : (0 : ℕ) < 6 := by norm_num
  have : Nonempty T := ⟨tA⟩
  have hχ : fracChromaticNumber C.graph = ((6 : ℕ) : ℝ) := C.fracChromaticNumber_eq hμ hb
  refine ⟨T × Fin 6, inferInstance, inferInstance, C.graph, mark tA EA, mark tB EB, ?_,
    mark_disjoint hne EA EB, by rw [card_mark, hcA], by rw [card_mark, hcB],
    by exact_mod_cast hχ, ?_, hdeg⟩
  · rw [Fintype.card_prod, Fintype.card_fin]; generalize 2 ^ h = r at hn ⊢; omega
  · intro f hf
    have hf' : f.weight = ((6 : ℕ) : ℝ) := by exact_mod_cast hf
    rw [C.eventMass_eq_of_optimal hb f hf', hex _ (C.balanced_of_optimal hb f hf')]
    have : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) := by positivity
    field_simp; norm_num

/-! ### Theorem A with explicit constants

The vertex count is affine, `c r + d`, with the exact circuit count and the reduced CNF
(`Circuit.lit3`, `Circuit.lit2`: per AND/OR-type gate one three-literal and two two-literal
clauses, the latter realized by the two-vertex gadget of `Signal`; none per input).  For
`N ≥ c + d` the scale is the largest power of two `r = 2^h` with `c r + d ≤ N`, so that
`N < 2 c r + d`, and the denominator bound is `4 r^r`.  Without a degree bound (`keyCard6`):
`c = 1908`, `d = 1122`; with maximum degree at most `17` (`keyCard17`): `c = 10152`, `d = 5838`.
Since `r > (N - d) / (2c)`, this gives `log sd(N) ≥ (1/3816 - o(1)) N log N`, and
`≥ (1/20304 - o(1)) N log N` among graphs of maximum degree at most `17`. -/

/-- The scale for an affine vertex count `c r + d`: the largest power of two `r = 2^h` with
`c r + d ≤ N`, characterized by `c r + d ≤ N < 2 c r + d`. -/
lemma scale_aff (c d N : ℕ) (hc : 0 < c) (hN : c + d ≤ N) :
    ∃ h : ℕ, c * 2 ^ h + d ≤ N ∧ N < 2 * c * 2 ^ h + d := by
  set Q := (N - d) / c with hQ
  have hQ1 : 1 ≤ Q := by
    rw [hQ, Nat.le_div_iff_mul_le hc]; omega
  refine ⟨Nat.log 2 Q, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 (by omega)
    have h2 : c * Q ≤ N - d := by rw [hQ, mul_comm]; exact Nat.div_mul_le_self _ _
    have h3 : c * 2 ^ Nat.log 2 Q ≤ c * Q := Nat.mul_le_mul_left _ h1
    omega
  · have h1 : Q < 2 ^ (Nat.log 2 Q + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q
    have h2 : N - d < c * (Q + 1) := by
      rw [hQ]; exact Nat.lt_mul_div_succ (N - d) hc
    have h3 : c * (Q + 1) ≤ c * 2 ^ (Nat.log 2 Q + 1) := Nat.mul_le_mul_left _ h1
    have h4 : c * 2 ^ (Nat.log 2 Q + 1) = 2 * c * 2 ^ Nat.log 2 Q := by ring
    omega

open TableSystem in
/-- From a table system with six-entry tables, a forced marked event of probability
`(1/24)/R`, and at most `N/6` tables, a one-edge rise on exactly `N` vertices from `6` into
`(6, 6 + 1/(4R)]`; a degree bound on the joined system carries over. -/
lemma one_edge_of_key {T : Type} [Fintype T] [DecidableEq T] (C : TableSystem T 6)
    {tA tB : T} {EA EB : Finset (Fin 6)} (hne : tA ≠ tB) (hex : ∃ μ, C.Balanced μ) {R : ℝ}
    (hR : 0 < R) (hev : ∀ μ, C.Balanced μ → eventProb μ tA tB EA EB = (1 / 24) / R)
    (N : ℕ) (hN : Fintype.card T * 6 ≤ N) :
    ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
      fracChromaticNumber G = 6 ∧ 6 < fracChromaticNumber (G ⊔ edge u v) ∧
      fracChromaticNumber (G ⊔ edge u v) ≤ 6 + 1 / (4 * R) ∧
      (∀ D, DegLE (joinAB C.graph (mark tA EA) (mark tB EB)) D → DegLE (G ⊔ edge u v) D) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge u v) = p / q → 4 * R ≤ q := by
  obtain ⟨μ, hμ⟩ := hex
  have : Nonempty T := ⟨tA⟩
  have hb : (0 : ℕ) < 6 := by norm_num
  set G0 := C.graph
  set G0' := joinAB G0 (mark tA EA) (mark tB EB)
  have hdisj := mark_disjoint hne EA EB
  have hχ : fracChromaticNumber G0 = ((6 : ℕ) : ℝ) := C.fracChromaticNumber_eq hμ hb
  have hup : fracChromaticNumber G0' ≤ 6 + 1 / (4 * R) := by
    have := fracChromaticNumber_joinAB_le (C.coloringOf hμ hb) hdisj
    rw [C.coloringOf_weight hμ hb, C.coloringOf_eventMass hμ hb, hev μ hμ] at this
    have e : ((6 : ℕ) : ℝ) * ((1 / 24) / R) = 1 / (4 * R) := by field_simp; norm_num
    rw [e] at this; push_cast at this; exact this
  have hlow : ((6 : ℕ) : ℝ) < fracChromaticNumber G0' := by
    rw [← hχ]
    apply lt_fracChromaticNumber_joinAB hdisj
    intro f hf
    rw [hχ] at hf
    rw [C.eventMass_eq_of_optimal hb f hf]
    have e := hev _ (C.balanced_of_optimal hb f hf)
    rw [e]; positivity
  have hcard : Fintype.card (T × Fin 6) ≤ N := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hN
  let e : T × Fin 6 ↪ Fin N :=
    (Fintype.equivFin (T × Fin 6)).toEmbedding.trans (Fin.castLEEmb hcard)
  have hb1 : (1 : ℝ) ≤ ((6 : ℕ) : ℝ) := by norm_num
  have hG : fracChromaticNumber (G0.map e) = 6 := by
    rw [fracChromaticNumber_map G0 e (hχ ▸ hb1), hχ]; norm_num
  have hG'1 : (6 : ℝ) < fracChromaticNumber (G0'.map e) := by
    rw [fracChromaticNumber_map G0' e (by push_cast at hlow ⊢; linarith)]
    push_cast at hlow; exact hlow
  have hG'2 : fracChromaticNumber (G0'.map e) ≤ 6 + 1 / (4 * R) := by
    rw [fracChromaticNumber_map G0' e (by push_cast at hlow ⊢; linarith)]; exact hup
  obtain ⟨H, u, v, hne', hnadj, hGH, hHG', hH, hcross⟩ :=
    exists_one_edge (map_monotone e (le_joinAB _ _)) (le_of_eq hG) hG'1
  have hup' := (fracChromaticNumber_mono hHG').trans hG'2
  refine ⟨H, u, v, hne', hnadj, le_antisymm hH (hG ▸ fracChromaticNumber_mono hGH), hcross,
    hup', fun D hD => (hD.map e).mono hHG', fun p q hq hpq => ?_⟩
  have hden := denom_ge (b := 6) (ε := 1 / (4 * R)) (by exact_mod_cast hcross)
    (by exact_mod_cast hup') hq hpq
  have h4R : (0 : ℝ) < 4 * R := by positivity
  rw [one_div_mul_eq_div, one_le_div h4R] at hden
  exact hden

/-- **Theorem A, sharp form without a degree bound.**  For every `N ≥ 3030`, with `r = 2^h`
the largest power of two such that `1908 r + 1122 ≤ N` (so `N < 3816 r + 1122`), some graph on
`N` vertices with `χ_f = 6` rises under one edge into `(6, 6 + 1/(4 r^r)]`, and every
denominator of the new value is at least `4 r^r`. -/
theorem one_edge_free (N : ℕ) (hN : 3030 ≤ N) :
    ∃ h : ℕ, 1908 * 2 ^ h + 1122 ≤ N ∧ N < 3816 * 2 ^ h + 1122 ∧
    ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
      fracChromaticNumber G = 6 ∧ 6 < fracChromaticNumber (G ⊔ edge u v) ∧
      fracChromaticNumber (G ⊔ edge u v) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge u v) = p / q →
        4 * (2 ^ h) ^ (2 ^ h) ≤ q := by
  obtain ⟨h, hfit, hmax⟩ := scale_aff 1908 1122 N (by norm_num) (by omega)
  obtain ⟨T, _, _, hn, C, tA, tB, EA, EB, hne, -, -, hex, hev⟩ := keyCard6 h
  have hR : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) := by positivity
  obtain ⟨G, u, v, h1, h2, h3, h4, h5, -, h7⟩ :=
    one_edge_of_key C hne hex hR hev N (by generalize 2 ^ h = r at hn hfit; omega)
  refine ⟨h, hfit, by omega, G, u, v, h1, h2, h3, h4, h5, fun p q hq hpq => ?_⟩
  have := h7 p q hq hpq
  exact_mod_cast this

/-- **Theorem A, sharp form with maximum degree at most `17`.**  For every `N ≥ 15990`, with
`r = 2^h` the largest power of two such that `10152 r + 5838 ≤ N` (so `N < 20304 r + 5838`), the
same holds with `Δ(G + e) ≤ 17`. -/
theorem one_edge17 (N : ℕ) (hN : 15990 ≤ N) :
    ∃ h : ℕ, 10152 * 2 ^ h + 5838 ≤ N ∧ N < 20304 * 2 ^ h + 5838 ∧
    ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
      fracChromaticNumber G = 6 ∧ 6 < fracChromaticNumber (G ⊔ edge u v) ∧
      fracChromaticNumber (G ⊔ edge u v) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
      DegLE (G ⊔ edge u v) 17 ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge u v) = p / q →
        4 * (2 ^ h) ^ (2 ^ h) ≤ q := by
  obtain ⟨h, hfit, hmax⟩ := scale_aff 10152 5838 N (by norm_num) (by omega)
  obtain ⟨T, _, _, hn, C, tA, tB, EA, EB, hne, -, -, hex, hev, hdeg⟩ := keyCard17 h
  have hR : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) := by positivity
  obtain ⟨G, u, v, h1, h2, h3, h4, h5, h6, h7⟩ :=
    one_edge_of_key C hne hex hR hev N (by generalize 2 ^ h = r at hn hfit; omega)
  refine ⟨h, hfit, by omega, G, u, v, h1, h2, h3, h4, h5, h6 17 hdeg, fun p q hq hpq => ?_⟩
  have := h7 p q hq hpq
  exact_mod_cast this

/-! ### Vertex count of a one-edge rise from 6 with `Δ ≤ 17` -/

/-- **Lower bound, Hadamard's form**: `k² ≤ N^N`. -/
theorem rise6_vertex_lower_sq {N k : ℕ} (hk : 0 < k) (G : SimpleGraph (Fin N)) (u v : Fin N)
    (hlow : 6 < fracChromaticNumber (G ⊔ edge u v))
    (hup : fracChromaticNumber (G ⊔ edge u v) ≤ 6 + 1 / (k : ℝ)) : k ^ 2 ≤ N ^ N := by
  obtain ⟨p, q, hq, -, hqs, hpq⟩ := fracChromaticNumber_eq_div' (G ⊔ edge u v)
  rw [Fintype.card_fin] at hqs
  have h := denom_ge (b := 6) (ε := 1 / (k : ℝ)) (by exact_mod_cast hlow)
    (by exact_mod_cast hup) hq hpq
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [one_div, inv_mul_eq_div, one_le_div hkR] at h
  have : k ≤ q := by exact_mod_cast h
  exact (Nat.pow_le_pow_left this 2).trans hqs

/-- A one-edge rise from `6` into `(6, 6 + 1/k]` on `N` vertices, with maximum degree at
most `17`. -/
def RiseOn6 (N k : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
    fracChromaticNumber G = 6 ∧ 6 < fracChromaticNumber (G ⊔ edge u v) ∧
    fracChromaticNumber (G ⊔ edge u v) ≤ 6 + 1 / (k : ℝ) ∧ DegLE (G ⊔ edge u v) 17

lemma riseOn6_of_scale {k : ℕ} (hk0 : 0 < k) (h : ℕ) (hk : 24 * k ≤ (2 ^ h) ^ (2 ^ h)) :
    RiseOn6 (43200 * 2 ^ h) k := by
  obtain ⟨T, _, _, hn, C, tA, tB, EA, EB, hne, -, -, hex, hev, hdeg⟩ := keyCard17 h
  have hR : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) := by positivity
  obtain ⟨G, u, v, h1, h2, h3, h4, h5, h6, -⟩ :=
    one_edge_of_key C hne hex hR hev (43200 * 2 ^ h) (by
      have hr : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      generalize 2 ^ h = r at hn hr ⊢; omega)
  refine ⟨G, u, v, h1, h2, h3, h4, h5.trans ?_, h6 17 hdeg⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) hkR]
  have : ((24 * k : ℕ) : ℝ) ≤ (((2 ^ h) ^ (2 ^ h) : ℕ) : ℝ) := by exact_mod_cast hk
  push_cast at this ⊢; linarith

lemma exists_rise6 {k : ℕ} (hk : 0 < k) : ∃ N, RiseOn6 N k := by
  obtain ⟨h, hh⟩ := exists_scale k
  exact ⟨_, riseOn6_of_scale hk h hh⟩

/-- The minimum number of vertices of a one-edge rise from `6` into `(6, 6 + 1/k]`
(for `k ≥ 1`). -/
noncomputable def nRise6 (k : ℕ) : ℕ := by
  classical exact if hk : 0 < k then Nat.find (exists_rise6 hk) else 0

lemma nRise6_spec {k : ℕ} (hk : 0 < k) : RiseOn6 (nRise6 k) k := by
  classical
  unfold nRise6
  simp only [hk, ↓reduceDIte]
  convert Nat.find_spec (exists_rise6 hk)

lemma nRise6_le {k N : ℕ} (hk : 0 < k) (h : RiseOn6 N k) : nRise6 k ≤ N := by
  classical
  unfold nRise6
  simp only [hk, ↓reduceDIte]
  convert Nat.find_min' (exists_rise6 hk) h

/-- **The minimum vertex count of a one-edge rise from `6` is `Θ(log k / log log k)`**, even
with maximum degree at most `17`: between `log k / log log k` and
`345600 log k / log log k` for `k ≥ 24`. -/
theorem nRise6_theta :
    ∀ k : ℕ, 24 ≤ k →
      Real.log k / Real.log (Real.log k) ≤ nRise6 k ∧
      (nRise6 k : ℝ) ≤ 345600 * (Real.log k / Real.log (Real.log k)) := by
  intro k hk
  have hkR : (24 : ℝ) ≤ k := by exact_mod_cast hk
  set L := Real.log k with hLdef
  have hLL : 1 < Real.log L := one_lt_log_log (by linarith)
  have hLpos : 0 < L := by
    rw [hLdef]; exact Real.log_pos (by linarith)
  have hlogLpos : 0 < Real.log L := by linarith
  constructor
  · -- lower bound: `k² ≤ N^N` (Hadamard)
    obtain ⟨G, u, v, -, -, -, h2, h3, -⟩ := nRise6_spec (k := k) (by omega)
    have hkN' : k ^ 2 ≤ (nRise6 k) ^ (nRise6 k) := rise6_vertex_lower_sq (by omega) G u v h2 h3
    set N := nRise6 k
    have hN1 : 1 ≤ N := by
      by_contra h0; push Not at h0
      have : N = 0 := by omega
      rw [this] at hkN'; simp at hkN'; nlinarith
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hlogk : 2 * L ≤ N * Real.log N := by
      have := Real.log_le_log (x := (k : ℝ) ^ 2) (y := (N : ℝ) ^ N) (by positivity)
        (by exact_mod_cast hkN')
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      rw [hLdef]; linarith
    by_contra hcon
    push Not at hcon
    have hNL : (N : ℝ) ≤ L := by
      have : L / Real.log L ≤ L := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hlogN : Real.log N ≤ Real.log L := Real.log_le_log (by linarith) hNL
    have h1 : (N : ℝ) * Real.log N ≤ N * Real.log L :=
      mul_le_mul_of_nonneg_left hlogN (by linarith)
    have h2 : (N : ℝ) * Real.log L < L := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < Real.log L)).1 hcon
      nlinarith
    linarith
  · -- upper bound: the least dyadic `r` with `r^r ≥ 24 k`
    classical
    let h := Nat.find (exists_scale k)
    have hh : 24 * k ≤ (2 ^ h) ^ (2 ^ h) := Nat.find_spec (exists_scale k)
    have hle := nRise6_le (by omega) (riseOn6_of_scale (by omega) h hh)
    have h0 : h ≠ 0 := by
      intro h0
      have : 24 * k ≤ 1 := by simpa [h0] using hh
      omega
    obtain ⟨g, hg⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
    have hmin : ¬ 24 * k ≤ (2 ^ g) ^ (2 ^ g) := Nat.find_min (exists_scale k) (by omega)
    push Not at hmin
    set sN : ℕ := 2 ^ g
    set s : ℝ := (sN : ℝ)
    have hs1 : (1 : ℝ) ≤ s := by
      have : 1 ≤ sN := Nat.one_le_two_pow
      simp only [s]; exact_mod_cast this
    -- `s log s < 2 L`
    have hslog : s * Real.log s < 2 * L := by
      have hlt : ((sN ^ sN : ℕ) : ℝ) < ((24 * k : ℕ) : ℝ) := by exact_mod_cast hmin
      push_cast at hlt
      have hpos : (0 : ℝ) < s ^ sN := by positivity
      have := Real.log_lt_log hpos hlt
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at this
      have h24 : Real.log 24 ≤ L := Real.log_le_log (by norm_num) hkR
      linarith
    -- `s ≤ 4 L / log L`
    have hsb : s ≤ 4 * (L / Real.log L) := by
      rw [mul_div_assoc', le_div_iff₀ hlogLpos]
      have hsq := Real.sqrt_pos.2 hLpos
      by_cases hcase : Real.sqrt L ≤ s
      · have : Real.log L / 2 ≤ Real.log s := by
          rw [← Real.log_sqrt hLpos.le]; exact Real.log_le_log hsq hcase
        nlinarith
      · push Not at hcase
        have hlogsq : Real.log L ≤ 2 * Real.sqrt L := by
          have := Real.log_le_sub_one_of_pos hsq
          rw [Real.log_sqrt hLpos.le] at this; linarith
        have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
        nlinarith
    have hNle : (nRise6 k : ℝ) ≤ 43200 * (2 * s) := by
      have : ((nRise6 k : ℕ) : ℝ) ≤ ((43200 * 2 ^ h : ℕ) : ℝ) := by exact_mod_cast hle
      rw [hg, pow_succ] at this
      push_cast at this ⊢
      simp only [s, sN]; push_cast; linarith
    linarith


end FracDenom
