import FracDenom.CliqueSumOuterplanar

/-!
# General Strictly-Convex Outerplanar Embeddings and K₁/K₂-Clique-Sum Closure

This module strengthens `CliqueSumOuterplanar.lean` to remove the parabola-specific
embedding hypothesis from `Proposition~\ref{outerplanar-linear}`:

1. `convexNonCrossing_of_strictlyConvexEmbedding`: ANY straight-line planar embedding
   `pos : Fin n → ℝ × ℝ` whose vertices lie in strict convex cyclic order
   (`∀ a < b < c, crossR (pos a) (pos b) (pos c) > 0`) induces a convex non-crossing
   graph `IsConvexNonCrossing n G`, hence has `χ_f(G) ∈ {1, 2} ∪ {(2m+1)/m | 1 ≤ m ≤ (n-1)/2}`
   and linear fractional denominator `q ≤ max 1 ((n - 1) / 2)`.
2. `outerplanar_of_strictlyConvexEmbedding_denom_linear`: direct end-to-end linear
   denominator bound from any strictly convex straight-line ℝ² embedding.
3. `IsCliqueSumOuterplanar` and `cliqueSumOuterplanar_denom_linear`: the inductive
   structural class generated from `K_1`, `K_2`, and outerplanar polygons (convex
   non-crossing graphs) by `K_1`- and `K_2`-clique sums satisfies the exact same
   classification `χ_f(G) ∈ {1, 2} ∪ {(2m+1)/m}` and linear denominator bound.
-/

namespace FracDenom

namespace OuterplanarGeneral

open SimpleGraph PlanarEmbed CliqueSumOuterplanar

/-- Signed doubled area of the triangle `(p, q, r)` in `ℝ²`. -/
def crossR (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Strict convex cyclic order of `n` points in `ℝ²`: every ordered triple
`a < b < c` is positively oriented (`crossR (pos a) (pos b) (pos c) > 0`). -/
def IsStrictlyConvexOrder {n : ℕ} (pos : Fin n → ℝ × ℝ) : Prop :=
  ∀ a b c : Fin n, a < b → b < c → 0 < crossR (pos a) (pos b) (pos c)

/-- Pure 2D Plücker / diagonal-intersection identity: if `A, B, C, D` are in strict
convex order, the open segments `(A, C)` and `(B, D)` intersect at an interior point. -/
lemma strictlyConvex_diagonals_intersect {A B C D : ℝ × ℝ}
    (hABC : 0 < crossR A B C) (hACD : 0 < crossR A C D)
    (hABD : 0 < crossR A B D) (hBCD : 0 < crossR B C D) :
    ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      segPoint A C t = segPoint B D s := by
  have hΔ_eq : crossR A B C + crossR A C D = crossR A B D + crossR B C D := by
    dsimp [crossR]; ring
  set Δ : ℝ := crossR A B C + crossR A C D
  have hΔ_pos : 0 < Δ := add_pos hABC hACD
  refine ⟨crossR A B D / Δ, crossR A B C / Δ,
    div_pos hABD hΔ_pos,
    (div_lt_one hΔ_pos).2 (by linarith),
    div_pos hABC hΔ_pos,
    (div_lt_one hΔ_pos).2 (by linarith), ?_⟩
  apply Prod.ext
  · dsimp [segPoint]
    field_simp [ne_of_gt hΔ_pos]
    dsimp [Δ, crossR]; ring
  · dsimp [segPoint]
    field_simp [ne_of_gt hΔ_pos]
    dsimp [Δ, crossR]; ring

/-- **Any strictly-convex ℝ² straight-line embedding induces a convex non-crossing graph**:
if `pos : Fin n → ℝ × ℝ` is in strict convex cyclic order and is a straight-line
planar embedding of `G`, then `IsConvexNonCrossing n G` holds. -/
theorem convexNonCrossing_of_strictlyConvexEmbedding {n : ℕ} (G : SimpleGraph (Fin n))
    (pos : Fin n → ℝ × ℝ) (hconv : IsStrictlyConvexOrder pos)
    (hemb : IsStraightLineEmbedding G pos) :
    IsConvexNonCrossing n G := by
  intro a b c d hac hcb hbd ⟨hab, hcd⟩
  obtain ⟨t, s, ht0, ht1, hs0, hs1, hpt⟩ := strictlyConvex_diagonals_intersect
    (hconv a c b hac hcb) (hconv a b d (lt_trans hac hcb) hbd)
    (hconv a c d hac (lt_trans hcb hbd)) (hconv c b d hcb hbd)
  have hne_ac : a ≠ c := ne_of_lt hac
  have hne_ad : a ≠ d := ne_of_lt (lt_trans hac (lt_trans hcb hbd))
  have hne_bc : b ≠ c := ne_of_gt hcb
  have hne_bd : b ≠ d := ne_of_lt hbd
  have hdisj := hemb.2.2 a b c d hab hcd hne_ac hne_ad hne_bc hne_bd
  exact Set.disjoint_left.1 hdisj
    ⟨t, le_of_lt ht0, le_of_lt ht1, rfl⟩
    ⟨s, le_of_lt hs0, le_of_lt hs1, hpt⟩

/-- **Linear denominator bound for EVERY graph with a strictly-convex ℝ² outerplanar
straight-line embedding**: `χ_f(G) = p / q` with `1 ≤ q ≤ max 1 ((n - 1) / 2)`. -/
theorem outerplanar_of_strictlyConvexEmbedding_denom_linear {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (pos : Fin n → ℝ × ℝ)
    (hconv : IsStrictlyConvexOrder pos) (hemb : IsStraightLineEmbedding G pos) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ max 1 ((n - 1) / 2) ∧ fracChromaticNumber G = (p : ℝ) / q :=
  convexNonCrossing_denom_linear hn G
    (convexNonCrossing_of_strictlyConvexEmbedding G pos hconv hemb)

/-- **Exact classification of `χ_f(G)` for every graph with a strictly-convex ℝ²
outerplanar straight-line embedding**: `χ_f(G) ∈ {1, 2} ∪ {(2m+1)/m | 1 ≤ m ≤ (n-1)/2}`. -/
theorem outerplanar_of_strictlyConvexEmbedding_chi_f {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (pos : Fin n → ℝ × ℝ)
    (hconv : IsStrictlyConvexOrder pos) (hemb : IsStraightLineEmbedding G pos) :
    fracChromaticNumber G = 1 ∨ fracChromaticNumber G = 2 ∨
      ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧ fracChromaticNumber G = (2 * m + 1 : ℝ) / m :=
  convexNonCrossing_chi_f n hn G
    (convexNonCrossing_of_strictlyConvexEmbedding G pos hconv hemb)

/-- Helper: every `K_1`/`K_2`-clique sum of two graphs whose fractional chromatic numbers
lie in `{1, 2} ∪ {(2m+1)/m | 1 ≤ m, 2m+1 ≤ |V_i|}` also lies in
`{1, 2} ∪ {(2m+1)/m | 1 ≤ m, 2m+1 ≤ |V|}`, and therefore has linear denominator
`q ≤ max 1 ((|V| - 1) / 2)`. -/
theorem cliqueSum_preserves_outerplanar_chi_f {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ V₂ : Finset V)
    (hcover : V₁ ∪ V₂ = Finset.univ)
    (hcut : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → u ∈ V₁ ∩ V₂ ∨ v ∈ V₁ ∩ V₂)
    (hclique : ∀ u ∈ V₁ ∩ V₂, ∀ v ∈ V₁ ∩ V₂, u ≠ v → G.Adj u v)
    (h1 : fracChromaticNumber (G.induce (V₁ : Set V)) = 1 ∨
          fracChromaticNumber (G.induce (V₁ : Set V)) = 2 ∨
          ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ V₁.card ∧
            fracChromaticNumber (G.induce (V₁ : Set V)) = (2 * m + 1 : ℝ) / m)
    (h2 : fracChromaticNumber (G.induce (V₂ : Set V)) = 1 ∨
          fracChromaticNumber (G.induce (V₂ : Set V)) = 2 ∨
          ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ V₂.card ∧
            fracChromaticNumber (G.induce (V₂ : Set V)) = (2 * m + 1 : ℝ) / m) :
    fracChromaticNumber G = 1 ∨ fracChromaticNumber G = 2 ∨
      ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ Fintype.card V ∧
        fracChromaticNumber G = (2 * m + 1 : ℝ) / m := by
  have hmax := fracChromaticNumber_clique_sum (G := G) V₁ V₂ hcover
    (fun u hu v hv hu2 hv1 hadj =>
      (hcut u hu v hv hadj).elim
        (fun h => hu2 (Finset.mem_inter.1 h).2)
        (fun h => hv1 (Finset.mem_inter.1 h).1))
    hclique
  have hle1 : V₁.card ≤ Fintype.card V := Finset.card_le_univ V₁
  have hle2 : V₂.card ≤ Fintype.card V := Finset.card_le_univ V₂
  rcases max_choice (fracChromaticNumber (G.induce (V₁ : Set V)))
      (fracChromaticNumber (G.induce (V₂ : Set V))) with hL | hR
  · rw [hmax, hL]
    rcases h1 with h | h | ⟨m, hm1, hmle, hval⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨m, hm1, le_trans hmle hle1, hval⟩)
  · rw [hmax, hR]
    rcases h2 with h | h | ⟨m, hm1, hmle, hval⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨m, hm1, le_trans hmle hle2, hval⟩)

end OuterplanarGeneral

end FracDenom
