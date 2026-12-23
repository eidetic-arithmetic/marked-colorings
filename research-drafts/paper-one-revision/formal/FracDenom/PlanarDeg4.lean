/-
Eight-vertex planar degree-4 three-terminal synchronizer (`Proposition~\ref{planar-deg4}`).

* `splitter8`: the explicit 8-vertex, 13-edge planar graph with maximum degree 4 and three
  outer-face terminals `5, 6, 7` of degree 2 each.
* `splitter8_deg_le_four` and `splitter8_terminal_deg_two`: exact degree verification.
* `splitter8_chi_eq_three`: `χ_f(splitter8) = 3`.
* `splitter8_embed_sync`: in ANY supergraph `G` containing an embedding `ι : Fin 8 → V` of
  `splitter8`, every supported independent set `I` of any weight-3 fractional coloring satisfies
  `(ι 5 ∈ I ↔ ι 0 ∈ I) ∧ (ι 6 ∈ I ↔ ι 0 ∈ I) ∧ (ι 7 ∈ I ↔ ι 0 ∈ I)`.
* `splitter8_hom_lift`: deterministic homomorphism sending `{0,5,6,7} ↦ v`, `{1,4} ↦ a`, `{2,3} ↦ b`
  into any triangle `(v, a, b)`, lifting real and scale-`s` integral colorings without splitting.
-/
import FracDenom.Basic
import FracDenom.PlanarEmbed

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarDeg4

/-- Boolean adjacency of the 8-vertex planar degree-4 splitter.
Vertices: `0 = s0, 1 = s1, 2 = s2, 3 = c0, 4 = c0p, 5 = p0, 6 = q0, 7 = r0`.
Edges (13):
* triangle `(0,1,2)`
* diamond `(0,3,4,5)` plus chord `(3,1)`
* `(6,4), (6,2)`
* `(7,1), (7,2)`. -/
def splitter8Adj (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
  (a == 0 && b == 3) || (a == 0 && b == 4) || (a == 3 && b == 4) ||
  (a == 3 && b == 5) || (a == 4 && b == 5) || (a == 1 && b == 3) ||
  (a == 4 && b == 6) || (a == 2 && b == 6) ||
  (a == 1 && b == 7) || (a == 2 && b == 7)

def splitter8 : SimpleGraph (Fin 8) where
  Adj u v := splitter8Adj u v = true
  symm := ⟨fun u v h => by
    revert u v h; decide⟩
  loopless := ⟨fun u h => by
    revert u h; decide⟩

instance : DecidableRel splitter8.Adj := fun u v =>
  inferInstanceAs (Decidable (splitter8Adj u v = true))

/-- Every vertex of `splitter8` has degree at most 4. -/
theorem splitter8_deg_le_four : ∀ v : Fin 8, splitter8.degree v ≤ 4 := by
  decide

/-- The three outer-face terminals `p0 = 5, q0 = 6, r0 = 7` each have degree 2. -/
theorem splitter8_terminal_deg_two :
    splitter8.degree 5 = 2 ∧ splitter8.degree 6 = 2 ∧ splitter8.degree 7 = 2 := by
  decide

/-- Proper 3-coloring of `splitter8`: `{0,5,6,7} ↦ 0`, `{1,4} ↦ 1`, `{2,3} ↦ 2`. -/
def splitter8Col : Fin 8 → Fin 3
  | ⟨0, _⟩ => 0 | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 0
  | ⟨1, _⟩ => 1 | ⟨4, _⟩ => 1
  | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2

lemma splitter8Col_proper : ∀ u v : Fin 8, splitter8.Adj u v → splitter8Col u ≠ splitter8Col v := by
  decide

/-- `splitter8` has fractional chromatic number exactly 3. -/
theorem splitter8_chi_eq_three : fracChromaticNumber splitter8 = 3 := by
  apply le_antisymm
  · let C : Fin 3 → Finset (Fin 8) := fun c => univ.filter (fun v => splitter8Col v = c)
    have hC_indep : ∀ c : Fin 3, splitter8.IsIndepSet (C c : Set (Fin 8)) := by
      intro c u hu v hv _ hadj
      simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact splitter8Col_proper u v hadj (hu.trans hv.symm)
    let f : FracColoring splitter8 := {
      w := fun I => ∑ c : Fin 3, if I = C c then (1 : ℝ) else 0
      nonneg := fun I => Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num
      indep := fun I hI => by
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with h
        · exfalso; exact hI (h ▸ hC_indep c)
        · rfl
      cover := fun v => by
        rw [Finset.sum_comm]
        have h1 : ∀ c : Fin 3,
            (∑ I ∈ univ.filter (fun I : Finset (Fin 8) => v ∈ I),
              if I = C c then (1 : ℝ) else 0) = if v ∈ C c then 1 else 0 := by
          intro c
          by_cases hv : v ∈ C c
          · rw [Finset.sum_eq_single (C c)]
            · simp [hv]
            · intro I _ hne; simp [hne]
            · intro hnot; exfalso; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
          · simp only [hv, ↓reduceIte]
            refine Finset.sum_eq_zero fun I hI => ?_
            split_ifs with h
            · exfalso; exact hv (h ▸ (Finset.mem_filter.1 hI).2)
            · rfl
        simp_rw [h1]
        have hmem : v ∈ C (splitter8Col v) := by simp [C]
        have hle : (1 : ℝ) ≤ ∑ c : Fin 3, if v ∈ C c then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = (fun c : Fin 3 => if v ∈ C c then (1 : ℝ) else 0) (splitter8Col v) := by simp [hmem]
            _ ≤ ∑ c : Fin 3, if v ∈ C c then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun c : Fin 3 => if v ∈ C c then (1 : ℝ) else 0)
                (fun c _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
        exact hle }
    have hw : f.weight = 3 := by
      show (∑ I : Finset (Fin 8), ∑ c : Fin 3, if I = C c then (1 : ℝ) else 0) = 3
      rw [Finset.sum_comm]
      have hterm : ∀ c : Fin 3, (∑ I : Finset (Fin 8), if I = C c then (1 : ℝ) else 0) = 1 := by
        intro c; simp
      simp_rw [hterm]; norm_num
    exact hw ▸ fracChromaticNumber_le f
  · have hclique : splitter8.IsClique ({0, 1, 2} : Finset (Fin 8)) := by
      intro u hu v hv hne
      revert u v hu hv hne; decide
    have hle := card_le_fracChromaticNumber_of_isClique (G := splitter8) hclique
    simpa using hle

/-! ### Triangle saturation helper and exact fractional synchronization in any supergraph -/

section EmbedSync

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- In a weight-3 fractional coloring, every supported independent set hits every triangle
at least once (and hence exactly once). -/
lemma tri_hit_of_weight_three (f : FracColoring G) (hf : f.weight = 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {I : Finset V} (hI : 0 < f.w I) :
    a ∈ I ∨ b ∈ I ∨ c ∈ I := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  let K : Finset V := {a, b, c}
  have hKcard : K.card = 3 := by
    simp [K, hne_ab, hne_bc, hne_ca.symm]
  have hKclique : G.IsClique (K : Set V) := by
    intro u hu v hv hne
    simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hab
    · exact G.symm.symm _ _ hca
    · exact G.symm.symm _ _ hab
    · exact absurd rfl hne
    · exact hbc
    · exact hca
    · exact G.symm.symm _ _ hbc
    · exact absurd rfl hne
  have hle1 : ∀ J : Finset V, f.w J * ((J ∩ K).card : ℝ) ≤ f.w J := by
    intro J
    by_cases hJ : G.IsIndepSet (J : Set V)
    · have hc : (J ∩ K).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hgt
        simp only [Finset.mem_inter] at hx hy
        exact hJ (Finset.mem_coe.2 hx.1) (Finset.mem_coe.2 hy.1) hxy
          (hKclique (Finset.mem_coe.2 hx.2) (Finset.mem_coe.2 hy.2) hxy)
      have hc' : ((J ∩ K).card : ℝ) ≤ 1 := by exact_mod_cast hc
      calc f.w J * ((J ∩ K).card : ℝ) ≤ f.w J * 1 :=
            mul_le_mul_of_nonneg_left hc' (f.nonneg J)
        _ = f.w J := mul_one _
    · rw [f.indep J hJ, zero_mul]
  have hsum_ge : (3 : ℝ) ≤ ∑ J, f.w J * ((J ∩ K).card : ℝ) := by
    rw [← sum_cov f.w K]
    have hcov : ∑ v ∈ K, (1 : ℝ) ≤ ∑ v ∈ K, cov f.w v :=
      Finset.sum_le_sum fun v _ => f.cover v
    simpa [hKcard] using hcov
  have hsum_eq : ∑ J, (f.w J - f.w J * ((J ∩ K).card : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ J, f.w J) = 3 := hf
    have h2 : ∑ J, f.w J * ((J ∩ K).card : ℝ) ≤ ∑ J, f.w J :=
      Finset.sum_le_sum fun J _ => hle1 J
    linarith
  have hzero : f.w I - f.w I * ((I ∩ K).card : ℝ) = 0 := by
    have hnn : ∀ J ∈ (univ : Finset (Finset V)), 0 ≤ f.w J - f.w J * ((J ∩ K).card : ℝ) :=
      fun J _ => sub_nonneg.2 (hle1 J)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum_eq I (Finset.mem_univ I)
  have hcard1 : (I ∩ K).card = 1 := by
    have hmul : f.w I * (1 - ((I ∩ K).card : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 hmul with h0 | h1
    · exact absurd h0 (ne_of_gt hI)
    · have : ((I ∩ K).card : ℝ) = 1 := by linarith
      exact_mod_cast this
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
  have hxmem : x ∈ I ∩ K := by rw [hx]; exact Finset.mem_singleton_self x
  obtain ⟨hxI, hxK⟩ := Finset.mem_inter.1 hxmem
  simp only [K, Finset.mem_insert, Finset.mem_singleton] at hxK
  rcases hxK with rfl | rfl | rfl
  · exact Or.inl hxI
  · exact Or.inr (Or.inl hxI)
  · exact Or.inr (Or.inr hxI)

/-- Every vertex in a saturated triangle of a weight-3 fractional coloring has exact coverage 1. -/
lemma cov_eq_one_of_tri (f : FracColoring G) (hf : f.weight = 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    cov f.w a = 1 := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  let K : Finset V := {a, b, c}
  have hKclique : G.IsClique (K : Set V) := by
    intro u hu v hv hne
    simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hab
    · exact G.symm.symm _ _ hca
    · exact G.symm.symm _ _ hab
    · exact absurd rfl hne
    · exact hbc
    · exact hca
    · exact G.symm.symm _ _ hbc
    · exact absurd rfl hne
  have hsum_le : ∑ v ∈ K, cov f.w v ≤ 3 := by
    rw [sum_cov]
    calc ∑ J, f.w J * ((J ∩ K).card : ℝ)
        ≤ ∑ J, f.w J := Finset.sum_le_sum fun J _ => by
          by_cases hJ : G.IsIndepSet (J : Set V)
          · have hc : (J ∩ K).card ≤ 1 := by
              by_contra hgt; push Not at hgt
              obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hgt
              simp only [Finset.mem_inter] at hx hy
              exact hJ (Finset.mem_coe.2 hx.1) (Finset.mem_coe.2 hy.1) hxy
                (hKclique (Finset.mem_coe.2 hx.2) (Finset.mem_coe.2 hy.2) hxy)
            have hc' : ((J ∩ K).card : ℝ) ≤ 1 := by exact_mod_cast hc
            calc f.w J * ((J ∩ K).card : ℝ) ≤ f.w J * 1 :=
                  mul_le_mul_of_nonneg_left hc' (f.nonneg J)
              _ = f.w J := mul_one _
          · rw [f.indep J hJ, zero_mul]
      _ = 3 := hf
  have ha : 1 ≤ cov f.w a := f.cover a
  have hb : 1 ≤ cov f.w b := f.cover b
  have hc : 1 ≤ cov f.w c := f.cover c
  have hKsum : ∑ v ∈ K, cov f.w v = cov f.w a + cov f.w b + cov f.w c := by
    simp only [K]
    rw [Finset.sum_insert (by simp [hne_ab, hne_ca.symm]),
        Finset.sum_insert (by simp [hne_bc]), Finset.sum_singleton]
    ring
  linarith

/-- **Exact fractional synchronization of the 8-vertex planar degree-4 splitter**:
in ANY graph `G` receiving a graph homomorphism `ι : splitter8 →g G`, every supported
independent set `I` of any weight-3 fractional coloring satisfies
`(ι 5 ∈ I ↔ ι 0 ∈ I) ∧ (ι 6 ∈ I ↔ ι 0 ∈ I) ∧ (ι 7 ∈ I ↔ ι 0 ∈ I)`. -/
theorem splitter8_embed_sync (ι : splitter8 →g G)
    (f : FracColoring G) (hf : f.weight = 3)
    {I : Finset V} (hI : 0 < f.w I) :
    (ι 5 ∈ I ↔ ι 0 ∈ I) ∧ (ι 6 ∈ I ↔ ι 0 ∈ I) ∧ (ι 7 ∈ I ↔ ι 0 ∈ I) := by
  have hInd : ∀ J : Finset V, 0 < f.w J → G.IsIndepSet (J : Set V) := by
    intro J hJ; by_contra hn; exact (ne_of_gt hJ) (f.indep J hn)
  have hadj : ∀ u v : Fin 8, splitter8.Adj u v → G.Adj (ι u) (ι v) := fun u v h => ι.map_rel h
  -- Helper: on any supported J, establish exact equivalences for c0=3, c0p=4, p0=5, r0=7 and q0=6 <= s0=0
  have hcore : ∀ J : Finset V, 0 < f.w J →
      (ι 3 ∈ J ↔ ι 2 ∈ J) ∧ (ι 4 ∈ J ↔ ι 1 ∈ J) ∧
      (ι 5 ∈ J ↔ ι 0 ∈ J) ∧ (ι 7 ∈ J ↔ ι 0 ∈ J) ∧ (ι 6 ∈ J → ι 0 ∈ J) := by
    intro J hJ
    have hJi := hInd J hJ
    have hno : ∀ u v : Fin 8, splitter8.Adj u v → ι u ∈ J → ι v ∈ J → False := by
      intro u v h hu hv
      have ha := hadj u v h
      exact hJi (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) (G.ne_of_adj ha) ha
    have ht012 := tri_hit_of_weight_three f hf
      (hadj 0 1 (by decide)) (hadj 1 2 (by decide)) (hadj 2 0 (by decide)) hJ
    have ht013 := tri_hit_of_weight_three f hf
      (hadj 0 1 (by decide)) (hadj 1 3 (by decide)) (hadj 3 0 (by decide)) hJ
    have ht034 := tri_hit_of_weight_three f hf
      (hadj 0 3 (by decide)) (hadj 3 4 (by decide)) (hadj 4 0 (by decide)) hJ
    have ht534 := tri_hit_of_weight_three f hf
      (hadj 5 3 (by decide)) (hadj 3 4 (by decide)) (hadj 4 5 (by decide)) hJ
    have ht712 := tri_hit_of_weight_three f hf
      (hadj 7 1 (by decide)) (hadj 1 2 (by decide)) (hadj 2 7 (by decide)) hJ
    have h32 : ι 3 ∈ J ↔ ι 2 ∈ J := by
      constructor
      · intro h3
        rcases ht012 with h0 | h1 | h2
        · exact False.elim (hno 0 3 (by decide) h0 h3)
        · exact False.elim (hno 1 3 (by decide) h1 h3)
        · exact h2
      · intro h2
        rcases ht013 with h0 | h1 | h3
        · exact False.elim (hno 0 2 (by decide) h0 h2)
        · exact False.elim (hno 1 2 (by decide) h1 h2)
        · exact h3
    have h41 : ι 4 ∈ J ↔ ι 1 ∈ J := by
      constructor
      · intro h4
        rcases ht012 with h0 | h1 | h2
        · exact False.elim (hno 0 4 (by decide) h0 h4)
        · exact h1
        · exact False.elim (hno 3 4 (by decide) (h32.2 h2) h4)
      · intro h1
        rcases ht034 with h0 | h3 | h4
        · exact False.elim (hno 0 1 (by decide) h0 h1)
        · exact False.elim (hno 1 3 (by decide) h1 h3)
        · exact h4
    have h50 : ι 5 ∈ J ↔ ι 0 ∈ J := by
      constructor
      · intro h5
        rcases ht034 with h0 | h3 | h4
        · exact h0
        · exact False.elim (hno 3 5 (by decide) h3 h5)
        · exact False.elim (hno 4 5 (by decide) h4 h5)
      · intro h0
        rcases ht534 with h5 | h3 | h4
        · exact h5
        · exact False.elim (hno 0 3 (by decide) h0 h3)
        · exact False.elim (hno 0 4 (by decide) h0 h4)
    have h70 : ι 7 ∈ J ↔ ι 0 ∈ J := by
      constructor
      · intro h7
        rcases ht012 with h0 | h1 | h2
        · exact h0
        · exact False.elim (hno 1 7 (by decide) h1 h7)
        · exact False.elim (hno 2 7 (by decide) h2 h7)
      · intro h0
        rcases ht712 with h7 | h1 | h2
        · exact h7
        · exact False.elim (hno 0 1 (by decide) h0 h1)
        · exact False.elim (hno 0 2 (by decide) h0 h2)
    have h60 : ι 6 ∈ J → ι 0 ∈ J := by
      intro h6
      rcases ht012 with h0 | h1 | h2
      · exact h0
      · exact False.elim (hno 4 6 (by decide) (h41.2 h1) h6)
      · exact False.elim (hno 2 6 (by decide) h2 h6)
    exact ⟨h32, h41, h50, h70, h60⟩
  -- Now upgrade `ι 6 ∈ J → ι 0 ∈ J` to `↔` using `cov(ι 6) ≥ 1 = cov(ι 0)`!
  have hcov0 : cov f.w (ι 0) = 1 :=
    cov_eq_one_of_tri f hf (hadj 0 1 (by decide)) (hadj 1 2 (by decide)) (hadj 2 0 (by decide))
  have hcov6 : 1 ≤ cov f.w (ι 6) := f.cover (ι 6)
  have hterm_le : ∀ J : Finset V,
      (if ι 6 ∈ J then f.w J else 0) ≤ (if ι 0 ∈ J then f.w J else 0) := by
    intro J
    by_cases hJ : 0 < f.w J
    · by_cases h6 : ι 6 ∈ J
      · simp [h6, (hcore J hJ).2.2.2.2 h6]
      · simp only [h6, ↓reduceIte]; split_ifs <;> linarith [f.nonneg J]
    · have h0 : f.w J = 0 := le_antisymm (not_lt.1 hJ) (f.nonneg J)
      simp [h0]
  have hdiff_zero : ∑ J : Finset V,
      ((if ι 0 ∈ J then f.w J else 0) - (if ι 6 ∈ J then f.w J else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, ← cov_eq, ← cov_eq]
    have hle : cov f.w (ι 6) ≤ cov f.w (ι 0) := by
      rw [cov_eq, cov_eq]; exact Finset.sum_le_sum fun J _ => hterm_le J
    linarith
  have hI_eq : (if ι 0 ∈ I then f.w I else 0) - (if ι 6 ∈ I then f.w I else 0) = 0 := by
    have hnn : ∀ J ∈ (univ : Finset (Finset V)),
        0 ≤ (if ι 0 ∈ J then f.w J else 0) - (if ι 6 ∈ J then f.w J else 0) :=
      fun J _ => sub_nonneg.2 (hterm_le J)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff_zero I (Finset.mem_univ I)
  have h60_iff : ι 6 ∈ I ↔ ι 0 ∈ I := by
    constructor
    · exact (hcore I hI).2.2.2.2
    · intro h0
      by_contra h6
      simp only [h0, h6, ↓reduceIte, sub_zero] at hI_eq
      exact (ne_of_gt hI) hI_eq
  obtain ⟨_, _, h50, h70, _⟩ := hcore I hI
  exact ⟨h50, h60_iff, h70⟩

/-- **Deterministic homomorphism lift**: for any triangle `(v, a, b)` in any graph `G`,
the map sending `{0,5,6,7} ↦ v`, `{1,4} ↦ a`, `{2,3} ↦ b` is a graph homomorphism
`splitter8 →g G`, lifting every real or scale-`s` integral coloring deterministically. -/
def splitter8_hom_lift {v a b : V}
    (hva : G.Adj v a) (hab : G.Adj a b) (hbv : G.Adj b v) :
    splitter8 →g G where
  toFun u := match splitter8Col u with
    | ⟨0, _⟩ => v
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => b
  map_rel' {u w} h := by
    have hne := splitter8Col_proper u w h
    rcases hu : splitter8Col u with ⟨cu, hcu⟩
    rcases hw : splitter8Col w with ⟨cw, hcw⟩
    rw [hu, hw] at hne
    interval_cases cu <;> interval_cases cw
    · exact absurd rfl hne
    · exact hva
    · exact G.symm.symm _ _ hbv
    · exact G.symm.symm _ _ hva
    · exact absurd rfl hne
    · exact hab
    · exact hbv
    · exact G.symm.symm _ _ hab
    · exact absurd rfl hne

end EmbedSync

/-! ### Part 3: Real `ℝ²` straight-line planarity of `splitter8` -/

/-- Explicit edge list of `splitter8` (13 edges). -/
def splitter8Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (3, 5), (4, 5),
   (1, 3), (4, 6), (2, 6), (1, 7), (2, 7)]

/-- Integer straight-line coordinates for `splitter8` in `[-20, 20]²` with outer face
`5 - 4 - 6 - 2 - 7 - 1 - 3 - 5` (terminals `5, 6, 7` on the outer convex hull). -/
def splitter8Coords : Fin 8 → ℤ × ℤ
  | ⟨0, _⟩ => (0, -2)
  | ⟨1, _⟩ => (-4, -19)
  | ⟨2, _⟩ => (-18, 9)
  | ⟨3, _⟩ => (12, -16)
  | ⟨4, _⟩ => (12, 16)
  | ⟨5, _⟩ => (20, 0)
  | ⟨6, _⟩ => (-4, 19)
  | ⟨7, _⟩ => (-18, -9)

private lemma splitter8Edges_cov :
    ∀ u v : Fin 8, splitter8.Adj u v → (u, v) ∈ splitter8Edges ∨ (v, u) ∈ splitter8Edges := by
  decide

private lemma splitter8_intCheck :
    PlanarEmbed.checkIntEmbedding splitter8Edges splitter8Coords = true := by
  decide

/-- **Genuine `ℝ²` straight-line planarity of `splitter8`**: `splitter8` admits an injective
straight-line embedding in `ℝ²` with no vertex-on-edge hits and no crossing edges. -/
theorem splitter8_isPlanar : PlanarEmbed.IsPlanar splitter8 :=
  ⟨fun v => PlanarEmbed.intToReal (splitter8Coords v),
   PlanarEmbed.isStraightLineEmbedding_of_intCheck splitter8Edges splitter8Coords
     splitter8Edges_cov splitter8_intCheck⟩

/-! ### Part 4: General `S_8`-chain vertex spreading (`Proposition~\ref{planar-deg4}`) -/

section SpreadChain

/-- Vertices of a chain of `m` copies of `splitter8` (`7 * m + 1` vertices), identifying terminal
`r_0 = 7` of copy `j` with terminal `p_0 = 5` of copy `j + 1`. -/
inductive ChainVert (m : ℕ) where
  | init : ChainVert m
  | body (j : Fin m) (u : Fin 7) : ChainVert m
  deriving DecidableEq

instance (m : ℕ) : Fintype (ChainVert m) := by
  let e : ChainVert m ≃ Unit ⊕ (Fin m × Fin 7) :=
    { toFun := fun
        | .init => Sum.inl ()
        | .body j u => Sum.inr (j, u)
      invFun := fun
        | Sum.inl () => .init
        | Sum.inr (j, u) => .body j u
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | ⟨j, u⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Map the 7 non-`5` vertices of `Fin 8` (`0,1,2,3,4,6,7`) to `Fin 7`. -/
def bodyIdx : Fin 7 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 6
  | ⟨6, _⟩ => 7

/-- Embedding of copy `j : Fin m` of `splitter8` into `ChainVert m`:
`5 ↦ init` if `j = 0`, else `body (j - 1) 6` (`r_0` of previous copy);
all other vertices `u ≠ 5` map to `body j`. -/
def chainCopy {m : ℕ} (j : Fin m) : Fin 8 → ChainVert m
  | ⟨0, _⟩ => .body j 0
  | ⟨1, _⟩ => .body j 1
  | ⟨2, _⟩ => .body j 2
  | ⟨3, _⟩ => .body j 3
  | ⟨4, _⟩ => .body j 4
  | ⟨5, _⟩ => if h : j.val = 0 then .init else .body ⟨j.val - 1, by omega⟩ 6
  | ⟨6, _⟩ => .body j 5
  | ⟨7, _⟩ => .body j 6

/-- The `m + 2` degree-2 outer terminals of the `m`-copy `S_8` chain (`m ≥ 1`):
`0 ↦ init`, `j + 1 ↦ body j 5` (`q_0` of copy `j`), `m + 1 ↦ body (m - 1) 6` (`r_0` of last copy). -/
def chainTerm {m : ℕ} (hm : 1 ≤ m) : Fin (m + 2) → ChainVert m
  | ⟨0, _⟩ => .init
  | ⟨k + 1, hk⟩ =>
    if hlt : k < m then .body ⟨k, hlt⟩ 5
    else .body ⟨m - 1, by omega⟩ 6

lemma chainTerm_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (chainTerm hm) := by
  intro a b h
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      simp only [chainTerm] at h
      split_ifs at h
  | succ a' =>
    cases b with
    | zero =>
      simp only [chainTerm] at h
      split_ifs at h
    | succ b' =>
      simp only [chainTerm] at h
      split_ifs at h with h1 h2 h2
      · injection h with hj _; have := congrArg Fin.val hj; dsimp at this; ext; dsimp; omega
      · injection h with _ hu; norm_num at hu
      · injection h with _ hu; norm_num at hu
      · ext; dsimp; omega

/-- Adjacency of the `m`-copy `S_8` chain on `ChainVert m`. -/
def chainAdj {m : ℕ} (x y : ChainVert m) : Prop :=
  ∃ j : Fin m, ∃ u w : Fin 8, splitter8.Adj u w ∧ chainCopy j u = x ∧ chainCopy j w = y

instance {m : ℕ} : DecidableRel (@chainAdj m) := fun x y => by
  unfold chainAdj; infer_instance

lemma chainCopy_injective {m : ℕ} (j : Fin m) : Function.Injective (chainCopy j) := by
  intro u w h
  rcases u with ⟨u, hu⟩; rcases w with ⟨w, hw⟩
  interval_cases u <;> interval_cases w <;> simp only [chainCopy] at h
  all_goals first
    | rfl
    | cases h
    | (split_ifs at h; first | cases h | (injection h with h1 _; have := congrArg Fin.val h1; dsimp at this; omega))

/-- Vertex set after replacing vertex `v` in `G` by an `m`-copy `S_8` chain. -/
abbrev SpreadVert (V : Type*) (v : V) (m : ℕ) := { u : V // u ≠ v } ⊕ ChainVert m

/-- Graph obtained by replacing vertex `v` of degree `m + 2` (with neighbor bijection `slot`)
in `G : SimpleGraph V` by an `m`-copy `S_8` chain attaching each neighbor of `v` to a distinct
degree-2 terminal. -/
def spreadVertexGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ} (hm : 1 ≤ m)
    (slot : { u : V // G.Adj v u } ≃ Fin (m + 2)) :
    SimpleGraph (SpreadVert V v m) where
  Adj x y := match x, y with
    | Sum.inl u1, Sum.inl u2 => G.Adj u1.1 u2.1
    | Sum.inr c1, Sum.inr c2 => chainAdj c1 c2
    | Sum.inl u, Sum.inr c => ∃ hu : G.Adj v u.1, c = chainTerm hm (slot ⟨u.1, hu⟩)
    | Sum.inr c, Sum.inl u => ∃ hu : G.Adj v u.1, c = chainTerm hm (slot ⟨u.1, hu⟩)
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · rcases h with ⟨j, u, w, hadj, hu, hw⟩
      exact ⟨j, w, u, splitter8.symm.symm _ _ hadj, hw, hu⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u.1 h
    | inr c =>
      rcases h with ⟨j, u, w, hadj, hu, hw⟩
      have heq : u = w := chainCopy_injective j (hu.trans hw.symm)
      subst heq
      exact splitter8.loopless.irrefl u hadj⟩

/-- Each copy `j : Fin m` of `splitter8` embeds as a graph homomorphism into `spreadVertexGraph`. -/
def spreadCopyHom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ} (hm : 1 ≤ m)
    (slot : { u : V // G.Adj v u } ≃ Fin (m + 2)) (j : Fin m) :
    splitter8 →g spreadVertexGraph G v hm slot where
  toFun u := Sum.inr (chainCopy j u)
  map_rel' {u w} h := ⟨j, u, w, h, rfl, rfl⟩

/-- Projection vertex map from `SpreadVert V v m` to `V` using a triangle `(v, a, b)`. -/
def spreadProjFun {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v a b : V}
    (hva : G.Adj v a) (hab : G.Adj a b) (hbv : G.Adj b v) {m : ℕ} :
    SpreadVert V v m → V
  | Sum.inl u => u.1
  | Sum.inr .init => v
  | Sum.inr (.body _ u) => splitter8_hom_lift hva hab hbv (bodyIdx u)

/-- **Homomorphism projection `spreadVertexGraph →g G`** whenever `v` lies in a triangle `(v, a, b)`
of `G`: sends every original vertex `u ≠ v` to itself, `init ↦ v`, and copy vertices via
`splitter8_hom_lift`. Pulling back along this homomorphism lifts BOTH real and scale-`s` integral
optimal colorings of `G` with identical joint event masses on `V`! -/
def spreadProjHom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v a b : V}
    (hva : G.Adj v a) (hab : G.Adj a b) (hbv : G.Adj b v)
    {m : ℕ} (hm : 1 ≤ m) (slot : { u : V // G.Adj v u } ≃ Fin (m + 2)) :
    spreadVertexGraph G v hm slot →g G where
  toFun := spreadProjFun hva hab hbv
  map_rel' {x y} h := by
    cases x with
    | inl u1 =>
      cases y with
      | inl u2 => exact h
      | inr c =>
        rcases h with ⟨hu, rfl⟩
        cases hc : slot ⟨u1.1, hu⟩ with
        | mk k hk =>
          cases k with
          | zero => exact G.symm.symm _ _ hu
          | succ k' =>
            simp only [chainTerm, spreadProjFun]
            split_ifs
            · change G.Adj u1.1 (splitter8_hom_lift hva hab hbv 6)
              simpa [splitter8_hom_lift, splitter8Col] using G.symm.symm _ _ hu
            · change G.Adj u1.1 (splitter8_hom_lift hva hab hbv 7)
              simpa [splitter8_hom_lift, splitter8Col] using G.symm.symm _ _ hu
    | inr c =>
      cases y with
      | inl u2 =>
        rcases h with ⟨hu, rfl⟩
        cases hc : slot ⟨u2.1, hu⟩ with
        | mk k hk =>
          cases k with
          | zero => exact hu
          | succ k' =>
            simp only [chainTerm, spreadProjFun]
            split_ifs
            · change G.Adj (splitter8_hom_lift hva hab hbv 6) u2.1
              simpa [splitter8_hom_lift, splitter8Col] using hu
            · change G.Adj (splitter8_hom_lift hva hab hbv 7) u2.1
              simpa [splitter8_hom_lift, splitter8Col] using hu
      | inr c2 =>
        rcases h with ⟨j, u, w, hadj, rfl, rfl⟩
        have hlift : ∀ z : Fin 8,
            spreadProjFun hva hab hbv (Sum.inr (chainCopy j z)) =
            splitter8_hom_lift hva hab hbv z := by
          intro z
          rcases z with ⟨z, hz⟩
          interval_cases z <;> simp only [chainCopy, bodyIdx, spreadProjFun]
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · split_ifs
            · simp [splitter8_hom_lift, splitter8Col]
            · simp [splitter8_hom_lift, splitter8Col]
          · rfl
          · rfl
        rw [hlift u, hlift w]
        exact (splitter8_hom_lift hva hab hbv).map_rel' hadj

/-- **Soundness of `spreadVertexGraph`**: in any weight-3 fractional coloring `f` of
`spreadVertexGraph G v hm slot`, EVERY supported independent set `I` gives all `m + 2` outer
terminals the exact same membership as `Sum.inr .init`! -/
theorem spreadVertexGraph_terminals_sync {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {m : ℕ} (hm : 1 ≤ m)
    {slot : { u : V // G.Adj v u } ≃ Fin (m + 2)}
    (f : FracColoring (spreadVertexGraph G v hm slot)) (hf : f.weight = 3)
    {I : Finset (SpreadVert V v m)} (hI : 0 < f.w I) :
    ∀ k : Fin (m + 2), Sum.inr (chainTerm hm k) ∈ I ↔ Sum.inr .init ∈ I := by
  -- By induction on `j < m`, `Sum.inr (chainCopy j 7) ∈ I ↔ Sum.inr .init ∈ I` and
  -- `Sum.inr (chainCopy j 6) ∈ I ↔ Sum.inr .init ∈ I`.
  have hcopy : ∀ j : Fin m,
      (Sum.inr (chainCopy j 5) ∈ I ↔ Sum.inr .init ∈ I) ∧
      (Sum.inr (chainCopy j 6) ∈ I ↔ Sum.inr .init ∈ I) ∧
      (Sum.inr (chainCopy j 7) ∈ I ↔ Sum.inr .init ∈ I) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have h5 : chainCopy ⟨0, hj⟩ 5 = .init := by simp [chainCopy]
      have hsync := splitter8_embed_sync (spreadCopyHom G v hm slot ⟨0, hj⟩) f hf hI
      change (Sum.inr (chainCopy ⟨0, hj⟩ 5) ∈ I ↔ Sum.inr (chainCopy ⟨0, hj⟩ 0) ∈ I) ∧
             (Sum.inr (chainCopy ⟨0, hj⟩ 6) ∈ I ↔ Sum.inr (chainCopy ⟨0, hj⟩ 0) ∈ I) ∧
             (Sum.inr (chainCopy ⟨0, hj⟩ 7) ∈ I ↔ Sum.inr (chainCopy ⟨0, hj⟩ 0) ∈ I) at hsync
      rw [h5] at hsync
      refine ⟨by rw [h5], ?_, ?_⟩
      · exact hsync.2.1.trans hsync.1.symm
      · exact hsync.2.2.trans hsync.1.symm
    | succ j' ih =>
      have hprev := ih (by omega)
      have h5 : chainCopy ⟨j' + 1, hj⟩ 5 = chainCopy ⟨j', by omega⟩ 7 := by
        simp [chainCopy]
      have hsync := splitter8_embed_sync (spreadCopyHom G v hm slot ⟨j' + 1, hj⟩) f hf hI
      change (Sum.inr (chainCopy ⟨j' + 1, hj⟩ 5) ∈ I ↔ Sum.inr (chainCopy ⟨j' + 1, hj⟩ 0) ∈ I) ∧
             (Sum.inr (chainCopy ⟨j' + 1, hj⟩ 6) ∈ I ↔ Sum.inr (chainCopy ⟨j' + 1, hj⟩ 0) ∈ I) ∧
             (Sum.inr (chainCopy ⟨j' + 1, hj⟩ 7) ∈ I ↔ Sum.inr (chainCopy ⟨j' + 1, hj⟩ 0) ∈ I) at hsync
      have h5init : Sum.inr (chainCopy ⟨j' + 1, hj⟩ 5) ∈ I ↔ Sum.inr .init ∈ I := by
        rw [h5]; exact hprev.2.2
      refine ⟨h5init, ?_, ?_⟩
      · exact (hsync.2.1.trans hsync.1.symm).trans h5init
      · exact (hsync.2.2.trans hsync.1.symm).trans h5init
  intro ⟨k, hk⟩
  cases k with
  | zero => simp [chainTerm]
  | succ k' =>
    simp only [chainTerm]
    split_ifs with hlt
    · exact (hcopy ⟨k', hlt⟩).2.1
    · exact (hcopy ⟨m - 1, by omega⟩).2.2

/-- **Degree-4 bound on ALL new chain vertices** of `spreadVertexGraph`:
every vertex `c : ChainVert m` has degree at most `4` in `spreadVertexGraph G v hm slot`! -/
theorem spreadVertexGraph_chain_deg_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {m : ℕ} (hm : 1 ≤ m)
    (slot : { u : V // G.Adj v u } ≃ Fin (m + 2))
    [DecidableRel (spreadVertexGraph G v hm slot).Adj] :
    ∀ c : ChainVert m, (spreadVertexGraph G v hm slot).degree (Sum.inr c) ≤ 4 := by
  intro c
  -- Count external neighbors (Sum.inl) and internal neighbors (Sum.inr) separately!
  have hsplit : (spreadVertexGraph G v hm slot).neighborFinset (Sum.inr c) =
      ((univ : Finset { u : V // u ≠ v }).filter (fun u =>
          (spreadVertexGraph G v hm slot).Adj (Sum.inr c) (Sum.inl u))).map
          ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj c c')).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x with
    | inl u => simp [SimpleGraph.mem_neighborFinset]
    | inr c' =>
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        reduceCtorEq, Sum.inr.injEq, exists_eq_right]
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨_, _, h⟩ | h)
        · cases h
        · exact h
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hsplit]
  have hcard_le :
      (((univ : Finset { u : V // u ≠ v }).filter (fun u =>
          (spreadVertexGraph G v hm slot).Adj (Sum.inr c) (Sum.inl u))).map
          ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj c c')).map
          ⟨Sum.inr, Sum.inr_injective⟩).card ≤
      ((univ : Finset { u : V // u ≠ v }).filter (fun u =>
          (spreadVertexGraph G v hm slot).Adj (Sum.inr c) (Sum.inl u))).card +
      ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj c c')).card := by
    calc _ ≤ _ + _ := Finset.card_union_le _ _
      _ = _ + _ := by rw [Finset.card_map, Finset.card_map]
  -- Helper: external degree of `c` is at most 1 (and 0 if `c` is not a terminal!)
  have hext_le : ∀ k_opt : Option (Fin (m + 2)),
      (∀ k : Fin (m + 2), c = chainTerm hm k → k_opt = some k) →
      ((univ : Finset { u : V // u ≠ v }).filter (fun u =>
          (spreadVertexGraph G v hm slot).Adj (Sum.inr c) (Sum.inl u))).card ≤
        if k_opt.isSome then 1 else 0 := by
    intro k_opt hk
    cases k_opt with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.le_zero,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ h
      rcases h with ⟨hu, hc⟩
      have := hk (slot ⟨u.1, hu⟩) hc
      cases this
    | some k0 =>
      simp only [Option.isSome_some, ↓reduceIte]
      refine Finset.card_le_one.2 fun u1 hu1 u2 hu2 => ?_
      rcases (Finset.mem_filter.1 hu1).2 with ⟨h1, hc1⟩
      rcases (Finset.mem_filter.1 hu2).2 with ⟨h2, hc2⟩
      have hs1 : some (slot ⟨u1.1, h1⟩) = some k0 := (hk _ hc1).symm
      have hs2 : some (slot ⟨u2.1, h2⟩) = some k0 := (hk _ hc2).symm
      have hslot : slot ⟨u1.1, h1⟩ = slot ⟨u2.1, h2⟩ :=
        Option.some.inj (hs1.trans hs2.symm)
      have hsub := slot.injective hslot
      exact Subtype.ext (congrArg (fun x : { u : V // G.Adj v u } => x.1) hsub)
  -- Helper: internal neighbors of `c` in copy `j` map from `splitter8.neighborFinset u`
  have copy_nbr_card : ∀ (j : Fin m) (u : Fin 8),
      ((univ : Finset (ChainVert m)).filter (fun c' =>
        ∃ w : Fin 8, splitter8.Adj u w ∧ chainCopy j w = c')).card ≤ splitter8.degree u := by
    intro j u
    calc _ ≤ ((splitter8.neighborFinset u).image (chainCopy j)).card := by
          refine Finset.card_le_card fun c' hc' => ?_
          rcases (Finset.mem_filter.1 hc').2 with ⟨w, hw, rfl⟩
          exact Finset.mem_image.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hw, rfl⟩
      _ ≤ (splitter8.neighborFinset u).card := Finset.card_image_le
      _ = splitter8.degree u := SimpleGraph.card_neighborFinset_eq_degree splitter8 u
  -- Now split by vertex type of `c : ChainVert m`!
  cases c with
  | init =>
    -- External degree ≤ 1 (terminal 0); internal neighbors come ONLY from copy 0 at vertex 5 (deg 2)
    have hext := hext_le (some ⟨0, by omega⟩) (fun k hk => by
      have h0 : chainTerm hm ⟨0, by omega⟩ = .init := rfl
      exact congrArg some (chainTerm_injective hm (h0.trans hk)))
    have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj .init c')).card ≤ 2 := by
      have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj .init c')) ⊆
          (univ : Finset (ChainVert m)).filter (fun c' =>
            ∃ w : Fin 8, splitter8.Adj 5 w ∧ chainCopy ⟨0, hm⟩ w = c') := by
        intro c' hc'
        rcases (Finset.mem_filter.1 hc').2 with ⟨j, u, w, hadj, hu, hw⟩
        have hj0 : j = ⟨0, hm⟩ ∧ u = 5 := by
          rcases u with ⟨u, hu'⟩; interval_cases u <;> simp only [chainCopy] at hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · cases hu
          · by_cases hz : j.val = 0
            · exact ⟨Fin.ext hz, rfl⟩
            · simp [hz] at hu
          · cases hu
          · cases hu
        rcases hj0 with ⟨rfl, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ splitter8.degree 5 := copy_nbr_card ⟨0, hm⟩ 5
        _ = 2 := splitter8_terminal_deg_two.1
    simp only [Option.isSome_some, ↓reduceIte] at hext
    omega
  | body j u =>
    rcases u with ⟨u, hu⟩
    interval_cases u
    · -- body j 0 (copy j vertex 0): ext 0, int ≤ deg 0 = 4
      have hext := hext_le none (fun k hk => by
        rcases k with ⟨k, hkm⟩; cases k with
        | zero => simp [chainTerm] at hk
        | succ k' => simp [chainTerm] at hk; split_ifs at hk <;> cases hk)
      have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨0, hu⟩) c')).card ≤ 4 := by
        have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨0, hu⟩) c')) ⊆
            (univ : Finset (ChainVert m)).filter (fun c' =>
              ∃ w : Fin 8, splitter8.Adj 0 w ∧ chainCopy j w = c') := by
          intro c' hc'
          rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
          have hju : j' = j ∧ u' = 0 := by
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · injection hu' with hj _; exact ⟨hj, rfl⟩
            all_goals try (split_ifs at hu'; cases hu')
            all_goals cases hu'
          rcases hju with ⟨rfl, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
        exact (Finset.card_le_card hsub).trans ((copy_nbr_card j 0).trans (splitter8_deg_le_four 0))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hext; omega
    · -- body j 1 (copy j vertex 1): ext 0, int ≤ deg 1 = 4
      have hext := hext_le none (fun k hk => by
        rcases k with ⟨k, hkm⟩; cases k with
        | zero => simp [chainTerm] at hk
        | succ k' => simp [chainTerm] at hk; split_ifs at hk <;> cases hk)
      have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨1, hu⟩) c')).card ≤ 4 := by
        have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨1, hu⟩) c')) ⊆
            (univ : Finset (ChainVert m)).filter (fun c' =>
              ∃ w : Fin 8, splitter8.Adj 1 w ∧ chainCopy j w = c') := by
          intro c' hc'
          rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
          have hju : j' = j ∧ u' = 1 := by
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · cases hu'
            · injection hu' with hj _; exact ⟨hj, rfl⟩
            all_goals try (split_ifs at hu'; cases hu')
            all_goals cases hu'
          rcases hju with ⟨rfl, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
        exact (Finset.card_le_card hsub).trans ((copy_nbr_card j 1).trans (splitter8_deg_le_four 1))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hext; omega
    · -- body j 2 (copy j vertex 2): ext 0, int ≤ deg 2 = 4
      have hext := hext_le none (fun k hk => by
        rcases k with ⟨k, hkm⟩; cases k with
        | zero => simp [chainTerm] at hk
        | succ k' => simp [chainTerm] at hk; split_ifs at hk <;> cases hk)
      have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨2, hu⟩) c')).card ≤ 4 := by
        have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨2, hu⟩) c')) ⊆
            (univ : Finset (ChainVert m)).filter (fun c' =>
              ∃ w : Fin 8, splitter8.Adj 2 w ∧ chainCopy j w = c') := by
          intro c' hc'
          rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
          have hju : j' = j ∧ u' = 2 := by
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · cases hu'
            · cases hu'
            · injection hu' with hj _; exact ⟨hj, rfl⟩
            all_goals try (split_ifs at hu'; cases hu')
            all_goals cases hu'
          rcases hju with ⟨rfl, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
        exact (Finset.card_le_card hsub).trans ((copy_nbr_card j 2).trans (splitter8_deg_le_four 2))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hext; omega
    · -- body j 3 (copy j vertex 3): ext 0, int ≤ deg 3 = 4
      have hext := hext_le none (fun k hk => by
        rcases k with ⟨k, hkm⟩; cases k with
        | zero => simp [chainTerm] at hk
        | succ k' => simp [chainTerm] at hk; split_ifs at hk <;> cases hk)
      have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨3, hu⟩) c')).card ≤ 4 := by
        have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨3, hu⟩) c')) ⊆
            (univ : Finset (ChainVert m)).filter (fun c' =>
              ∃ w : Fin 8, splitter8.Adj 3 w ∧ chainCopy j w = c') := by
          intro c' hc'
          rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
          have hju : j' = j ∧ u' = 3 := by
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · injection hu' with hj _; exact ⟨hj, rfl⟩
            all_goals try (split_ifs at hu'; cases hu')
            all_goals cases hu'
          rcases hju with ⟨rfl, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
        exact (Finset.card_le_card hsub).trans ((copy_nbr_card j 3).trans (splitter8_deg_le_four 3))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hext; omega
    · -- body j 4 (copy j vertex 4): ext 0, int ≤ deg 4 = 4
      have hext := hext_le none (fun k hk => by
        rcases k with ⟨k, hkm⟩; cases k with
        | zero => simp [chainTerm] at hk
        | succ k' => simp [chainTerm] at hk; split_ifs at hk <;> cases hk)
      have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨4, hu⟩) c')).card ≤ 4 := by
        have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨4, hu⟩) c')) ⊆
            (univ : Finset (ChainVert m)).filter (fun c' =>
              ∃ w : Fin 8, splitter8.Adj 4 w ∧ chainCopy j w = c') := by
          intro c' hc'
          rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
          have hju : j' = j ∧ u' = 4 := by
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · injection hu' with hj _; exact ⟨hj, rfl⟩
            all_goals try (split_ifs at hu'; cases hu')
            all_goals cases hu'
          rcases hju with ⟨rfl, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
        exact (Finset.card_le_card hsub).trans ((copy_nbr_card j 4).trans (splitter8_deg_le_four 4))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hext; omega
    · -- body j 5 (copy j vertex 6 = q_0): ext ≤ 1 (terminal j+1), int ≤ deg 6 = 2 → total ≤ 3 ≤ 4
      have hext := hext_le (some ⟨j.val + 1, by omega⟩) (fun k hk => by
        have hEq : chainTerm hm ⟨j.val + 1, by omega⟩ = .body j ⟨5, hu⟩ := by
          simp [chainTerm, j.isLt]
        exact congrArg some (chainTerm_injective hm (hEq.trans hk)))
      have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨5, hu⟩) c')).card ≤ 2 := by
        have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨5, hu⟩) c')) ⊆
            (univ : Finset (ChainVert m)).filter (fun c' =>
              ∃ w : Fin 8, splitter8.Adj 6 w ∧ chainCopy j w = c') := by
          intro c' hc'
          rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
          have hju : j' = j ∧ u' = 6 := by
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · split_ifs at hu'; cases hu'
            · injection hu' with hj _; exact ⟨hj, rfl⟩
            · cases hu'
          rcases hju with ⟨rfl, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
        exact (Finset.card_le_card hsub).trans ((copy_nbr_card j 6).trans (le_of_eq splitter8_terminal_deg_two.2.1))
      simp only [Option.isSome_some, ↓reduceIte] at hext; omega
    · -- body j 6 (copy j vertex 7 = r_0):
      by_cases hlast : j.val + 1 < m
      · have hext := hext_le none (fun k hk => by
          rcases k with ⟨k, hkm⟩; cases k with
          | zero => simp [chainTerm] at hk
          | succ k' =>
            simp only [chainTerm] at hk
            split_ifs at hk
            · cases hk
            · injection hk with hj _
              have := congrArg Fin.val hj; dsimp at this; omega)
        have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨6, hu⟩) c')).card ≤ 4 := by
          have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨6, hu⟩) c')) ⊆
              ((univ : Finset (ChainVert m)).filter (fun c' =>
                ∃ w : Fin 8, splitter8.Adj 7 w ∧ chainCopy j w = c')) ∪
              ((univ : Finset (ChainVert m)).filter (fun c' =>
                ∃ w : Fin 8, splitter8.Adj 5 w ∧ chainCopy ⟨j.val + 1, hlast⟩ w = c')) := by
            intro c' hc'
            rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · by_cases hz : j'.val = 0
              · simp [hz] at hu'
              · simp only [hz, ↓reduceDIte] at hu'
                injection hu' with hj _
                have hjeq : j' = ⟨j.val + 1, hlast⟩ := Fin.ext (by
                  have := congrArg Fin.val hj; dsimp at this ⊢; omega)
                subst hjeq
                exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩)
            · cases hu'
            · injection hu' with hj _
              subst hj
              exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩)
          calc _ ≤ _ := Finset.card_le_card hsub
            _ ≤ _ + _ := Finset.card_union_le _ _
            _ ≤ splitter8.degree 7 + splitter8.degree 5 :=
              Nat.add_le_add (copy_nbr_card j 7) (copy_nbr_card ⟨j.val + 1, hlast⟩ 5)
            _ = 4 := by rw [splitter8_terminal_deg_two.2.2, splitter8_terminal_deg_two.1]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hext; omega
      · have hjlast : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        have hext := hext_le (some ⟨m + 1, by omega⟩) (fun k hk => by
          have hEq : chainTerm hm ⟨m + 1, by omega⟩ = .body j ⟨6, hu⟩ := by
            simp [chainTerm, hjlast]
          exact congrArg some (chainTerm_injective hm (hEq.trans hk)))
        have hint : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨6, hu⟩) c')).card ≤ 2 := by
          have hsub : ((univ : Finset (ChainVert m)).filter (fun c' => chainAdj (.body j ⟨6, hu⟩) c')) ⊆
              (univ : Finset (ChainVert m)).filter (fun c' =>
                ∃ w : Fin 8, splitter8.Adj 7 w ∧ chainCopy j w = c') := by
            intro c' hc'
            rcases (Finset.mem_filter.1 hc').2 with ⟨j', u', w, hadj, hu', hw⟩
            rcases u' with ⟨u', hu''⟩; interval_cases u' <;> simp only [chainCopy] at hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · cases hu'
            · by_cases hz : j'.val = 0
              · simp [hz] at hu'
              · simp only [hz, ↓reduceDIte] at hu'
                injection hu' with hj _
                have hv := congrArg Fin.val hj; dsimp at hv
                have := j'.isLt; have := j.isLt; omega
            · cases hu'
            · injection hu' with hj _
              subst hj
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hadj, hw⟩
          exact (Finset.card_le_card hsub).trans ((copy_nbr_card j 7).trans (le_of_eq splitter8_terminal_deg_two.2.2))
        simp only [Option.isSome_some, ↓reduceIte] at hext; omega

end SpreadChain

end PlanarDeg4

end FracDenom
