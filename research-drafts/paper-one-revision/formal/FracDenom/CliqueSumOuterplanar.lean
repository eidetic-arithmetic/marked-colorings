/-
Clique-sum theorem for the fractional chromatic number and the linear denominator bound
for outerplanar graphs (`Proposition~\ref{outerplanar-linear}`).

* `fracChromaticNumber_clique_sum`: if `G` is covered by `V₁, V₂` with no edges between
  `V₁ \ V₂` and `V₂ \ V₁` and `K = V₁ ∩ V₂` is a clique of `G`, then
  `χ_f(G) = max (χ_f(G[V₁])) (χ_f(G[V₂]))`.
* `oddCycle_chi_f` and `evenCycle_chi_f`: `χ_f(C_{2m+1}) = (2m + 1) / m` and `χ_f(C_{2m}) = 2`.
* `outerplanar_denom_linear`: every graph built by `K_1`-sums and `K_2`-sums of cycles `C_ℓ`
  (`ℓ ≥ 3`), edges `K_2`, and singletons `K_1` (the exact decomposition of outerplanar graphs)
  has a rational `χ_f(G) = p / q` with `1 ≤ q ≤ max 1 ((N - 1) / 2)`.
* `chordal_clique_sum_int`: every clique-sum of cliques has integral `χ_f(G)`.
-/
import FracDenom.Basic
import FracDenom.PlanarEmbed

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace CliqueSumOuterplanar

/-! ### Part 1: Trimming a fractional coloring on a clique and the Clique-Sum Theorem -/

section CliqueSum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Restricting a fractional coloring of `G` to an induced subgraph `G.induce S` preserves weight. -/
lemma fracChromaticNumber_induce_le (S : Finset V) :
    fracChromaticNumber (G.induce (S : Set V)) ≤ fracChromaticNumber G := by
  obtain ⟨f, hf⟩ := exists_optimal G
  rw [← hf]
  -- Push forward f.w along I ↦ I.preimage Subtype.val
  let proj : Finset V → Finset {x : V // x ∈ (S : Set V)} :=
    fun I => univ.filter (fun v : {x : V // x ∈ (S : Set V)} => v.1 ∈ I)
  let w' : Finset {x : V // x ∈ (S : Set V)} → ℝ :=
    fun J => ∑ I ∈ univ.filter (fun I : Finset V => proj I = J), f.w I
  let f' : FracColoring (G.induce (S : Set V)) := {
    w := w'
    nonneg := fun J => Finset.sum_nonneg fun I _ => f.nonneg I
    indep := fun J hJ => by
      refine Finset.sum_eq_zero fun I hI => ?_
      have hp : proj I = J := (Finset.mem_filter.1 hI).2
      apply f.indep I
      intro hInd
      apply hJ
      intro u hu v hv hne hadj
      rw [← hp] at hu hv
      simp only [proj, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hInd (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) (Subtype.coe_ne_coe.2 hne) hadj
    cover := fun v => by
      have hcov : cov w' v = cov f.w v.1 := by
        rw [cov_eq, cov_eq]
        dsimp only [w']
        have h1 : (∑ J : Finset {x : V // x ∈ (S : Set V)},
            if v ∈ J then ∑ I ∈ univ.filter (fun I : Finset V => proj I = J), f.w I else 0) =
            ∑ J : Finset {x : V // x ∈ (S : Set V)},
            ∑ I ∈ univ.filter (fun I : Finset V => proj I = J), if v ∈ proj I then f.w I else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases hv : v ∈ J
          · simp only [hv, ↓reduceIte]
            refine Finset.sum_congr rfl fun I hI => ?_
            have hp := (Finset.mem_filter.1 hI).2
            simp [hp, hv]
          · simp only [hv, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun I hI => ?_
            have hp := (Finset.mem_filter.1 hI).2
            simp [hp, hv]
        rw [h1]
        have hfiber := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset V)))
          (t := (univ : Finset (Finset {x : V // x ∈ (S : Set V)})))
          (g := proj) (fun _ _ => Finset.mem_univ _)
          (fun I => if v ∈ proj I then f.w I else 0)
        rw [hfiber]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp [proj]
      change 1 ≤ cov w' v
      rw [hcov]
      exact f.cover v.1 }
  have hwt : f'.weight = f.weight := by
    show (∑ J : Finset {x : V // x ∈ (S : Set V)},
        ∑ I ∈ univ.filter (fun I : Finset V => proj I = J), f.w I) = ∑ I, f.w I
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f.w
  exact hwt ▸ fracChromaticNumber_le f'

/-- Pad any fractional coloring `f` up to any target weight `r ≥ f.weight` by adding `r - f.weight`
to the empty set `∅`. -/
def padColoring (f : FracColoring G) {r : ℝ} (hr : f.weight ≤ r) : FracColoring G where
  w I := f.w I + if I = ∅ then r - f.weight else 0
  nonneg I := add_nonneg (f.nonneg I) (by split_ifs <;> linarith)
  indep I hI := by
    have hne : I ≠ ∅ := by
      rintro rfl; exact hI (by simp [SimpleGraph.IsIndepSet])
    simp [f.indep I hI, hne]
  cover v := by
    have h1 : cov (fun I => f.w I + if I = ∅ then r - f.weight else 0) v = cov f.w v := by
      rw [cov_eq, cov_eq]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hv : v ∈ I
      · have hne : I ≠ ∅ := Finset.ne_empty_of_mem hv
        simp [hv, hne]
      · simp [hv]
    change 1 ≤ cov (fun I => f.w I + if I = ∅ then r - f.weight else 0) v
    rw [h1]; exact f.cover v

lemma padColoring_weight (f : FracColoring G) {r : ℝ} (hr : f.weight ≤ r) :
    (padColoring f hr).weight = r := by
  show (∑ I : Finset V, (f.w I + if I = ∅ then r - f.weight else 0)) = r
  rw [Finset.sum_add_distrib]
  have : (∑ I : Finset V, if I = ∅ then r - f.weight else 0) = r - f.weight := by simp
  rw [this]; show f.weight + (r - f.weight) = r; ring

/-- Trim a fractional coloring `f` at a single vertex `u` so that `cov f' u = 1`, without
changing `f.weight` or `cov f v` for any `v ≠ u`!
Construction: scale down `f.w I` on `{I | u ∈ I}` by `1 / cov f.w u ≤ 1` and move the removed
mass `(1 - 1 / cov f.w u) * f.w I` to `I.erase u` (which is still independent!). -/
lemma trim_at_vertex (f : FracColoring G) (u : V) :
    ∃ f' : FracColoring G,
      f'.weight = f.weight ∧
      cov f'.w u = 1 ∧
      ∀ v : V, v ≠ u → cov f'.w v = cov f.w v := by
  set c := cov f.w u
  have hc1 : 1 ≤ c := f.cover u
  have hcpos : 0 < c := by linarith
  set α : ℝ := 1 / c
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by rw [div_le_one hcpos]; exact hc1
  let w' : Finset V → ℝ := fun J =>
    if u ∈ J then α * f.w J
    else f.w J + (1 - α) * f.w (insert u J)
  have hwt : ∑ J : Finset V, w' J = f.weight := by
    have hsplit : ∑ J : Finset V, w' J =
        (∑ J ∈ univ.filter (fun J : Finset V => u ∈ J), α * f.w J) +
        (∑ J ∈ univ.filter (fun J : Finset V => u ∉ J), (f.w J + (1 - α) * f.w (insert u J))) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun J : Finset V => u ∈ J) w']
      congr 1
      · refine Finset.sum_congr rfl fun J hJ => by simp [w', (Finset.mem_filter.1 hJ).2]
      · refine Finset.sum_congr rfl fun J hJ => by simp [w', (Finset.mem_filter.1 hJ).2]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hbij : ∑ J ∈ univ.filter (fun J : Finset V => u ∉ J), f.w (insert u J) =
        ∑ I ∈ univ.filter (fun I : Finset V => u ∈ I), f.w I := by
      refine Finset.sum_bij (fun J _ => insert u J) ?_ ?_ ?_ ?_
      · intro J hJ; simp
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 : u ∉ J₁ := (Finset.mem_filter.1 hJ₁).2
        have h2 : u ∉ J₂ := (Finset.mem_filter.1 hJ₂).2
        have := congrArg (fun S => S.erase u) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · intro I hI
        have huI : u ∈ I := (Finset.mem_filter.1 hI).2
        exact ⟨I.erase u, by simp, Finset.insert_erase huI⟩
      · intro J _; rfl
    rw [hbij]
    have htot := Finset.sum_filter_add_sum_filter_not univ (fun I : Finset V => u ∈ I) f.w
    show _ = ∑ I : Finset V, f.w I
    linarith
  have hcov_u : cov w' u = 1 := by
    rw [cov]
    have : ∑ J ∈ univ.filter (fun J : Finset V => u ∈ J), w' J =
        α * ∑ J ∈ univ.filter (fun J : Finset V => u ∈ J), f.w J := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => by simp [w', (Finset.mem_filter.1 hJ).2]
    rw [this]
    show (1 / c) * c = 1
    field_simp
  have hcov_ne : ∀ v : V, v ≠ u → cov w' v = cov f.w v := by
    intro v hvu
    rw [cov, cov]
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun J : Finset V => v ∈ J))
      (fun J : Finset V => u ∈ J) w']
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun J : Finset V => v ∈ J))
      (fun J : Finset V => u ∈ J) f.w]
    have hA : ∑ J ∈ (univ.filter (fun J : Finset V => v ∈ J)).filter (fun J => u ∈ J), w' J =
        α * ∑ J ∈ (univ.filter (fun J : Finset V => v ∈ J)).filter (fun J => u ∈ J), f.w J := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => by
        simp [w', (Finset.mem_filter.1 hJ).2]
    have hB : ∑ J ∈ (univ.filter (fun J : Finset V => v ∈ J)).filter (fun J => u ∉ J), w' J =
        (∑ J ∈ (univ.filter (fun J : Finset V => v ∈ J)).filter (fun J => u ∉ J), f.w J) +
        (1 - α) * (∑ J ∈ (univ.filter (fun J : Finset V => v ∈ J)).filter (fun J => u ∉ J),
          f.w (insert u J)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J hJ => by
        simp [w', (Finset.mem_filter.1 hJ).2]
    have hbij : ∑ J ∈ (univ.filter (fun J : Finset V => v ∈ J)).filter (fun J => u ∉ J),
          f.w (insert u J) =
        ∑ I ∈ (univ.filter (fun I : Finset V => v ∈ I)).filter (fun I => u ∈ I), f.w I := by
      refine Finset.sum_bij (fun J _ => insert u J) ?_ ?_ ?_ ?_
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
        exact ⟨Finset.mem_insert_of_mem hJ.1, Finset.mem_insert_self u J⟩
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 : u ∉ J₁ := (Finset.mem_filter.1 hJ₁).2
        have h2 : u ∉ J₂ := (Finset.mem_filter.1 hJ₂).2
        have := congrArg (fun S => S.erase u) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · intro I hI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
        exact ⟨I.erase u, by simp [hI.1, hvu], Finset.insert_erase hI.2⟩
      · intro J _; rfl
    rw [hA, hB, hbij]; ring
  let f' : FracColoring G := {
    w := w'
    nonneg := fun J => by
      dsimp only [w']
      split_ifs
      · exact mul_nonneg hα0 (f.nonneg J)
      · exact add_nonneg (f.nonneg J) (mul_nonneg (by linarith) (f.nonneg _))
    indep := fun J hJ => by
      dsimp only [w']
      split_ifs
      · rw [f.indep J hJ, mul_zero]
      · have hJins : ¬ G.IsIndepSet ((insert u J : Finset V) : Set V) := by
          intro hInd; apply hJ
          exact hInd.mono (by intro x hx; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))
        rw [f.indep J hJ, f.indep (insert u J) hJins, mul_zero, add_zero]
    cover := fun v => by
      change 1 ≤ cov w' v
      by_cases hvu : v = u
      · rw [hvu, hcov_u]
      · rw [hcov_ne v hvu]; exact f.cover v }
  exact ⟨f', hwt, hcov_u, hcov_ne⟩

/-- Trim a fractional coloring `f` on an entire subset `K` so that `cov f' v = 1` for every `v ∈ K`. -/
lemma trim_on_finset (f : FracColoring G) (K : Finset V) :
    ∃ f' : FracColoring G, f'.weight = f.weight ∧ ∀ v ∈ K, cov f'.w v = 1 := by
  induction K using Finset.induction_on with
  | empty => exact ⟨f, rfl, by simp⟩
  | @insert u S hu ih =>
    obtain ⟨f₁, hw₁, hcov₁⟩ := ih
    obtain ⟨f₂, hw₂, hcovu, hcovne⟩ := trim_at_vertex f₁ u
    refine ⟨f₂, hw₂.trans hw₁, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hvS
    · exact hcovu
    · rw [hcovne v (fun h => hu (h ▸ hvS))]
      exact hcov₁ v hvS

/-- **Clique-Sum Theorem for the fractional chromatic number**:
if `V₁ ∪ V₂ = univ`, there are no edges between `V₁ \ V₂` and `V₂ \ V₁`, and `K = V₁ ∩ V₂`
is a clique of `G`, then `χ_f(G) = max (χ_f(G[V₁])) (χ_f(G[V₂]))`. -/
theorem fracChromaticNumber_clique_sum (V₁ V₂ : Finset V)
    (hcov : V₁ ∪ V₂ = univ)
    (hsep : ∀ u ∈ V₁, ∀ v ∈ V₂, u ∉ V₂ → v ∉ V₁ → ¬ G.Adj u v)
    (hclique : G.IsClique ((V₁ ∩ V₂ : Finset V) : Set V)) :
    fracChromaticNumber G =
      max (fracChromaticNumber (G.induce (V₁ : Set V)))
          (fracChromaticNumber (G.induce (V₂ : Set V))) := by
  apply le_antisymm
  · -- Upper bound: let r = max χ_f(G[V₁]) χ_f(G[V₂]), glue optimal trimmed colorings across K!
    set r := max (fracChromaticNumber (G.induce (V₁ : Set V)))
                 (fracChromaticNumber (G.induce (V₂ : Set V)))
    obtain ⟨f₁_raw, hf₁_raw⟩ := exists_optimal (G.induce (V₁ : Set V))
    obtain ⟨f₂_raw, hf₂_raw⟩ := exists_optimal (G.induce (V₂ : Set V))
    let f₁_pad := padColoring f₁_raw (show f₁_raw.weight ≤ r by rw [hf₁_raw]; exact le_max_left _ _)
    let f₂_pad := padColoring f₂_raw (show f₂_raw.weight ≤ r by rw [hf₂_raw]; exact le_max_right _ _)
    let K : Finset V := V₁ ∩ V₂
    let K₁ : Finset {x : V // x ∈ (V₁ : Set V)} := univ.filter (fun x => x.1 ∈ K)
    let K₂ : Finset {x : V // x ∈ (V₂ : Set V)} := univ.filter (fun x => x.1 ∈ K)
    obtain ⟨f₁, hf₁w, hf₁K⟩ := trim_on_finset f₁_pad K₁
    obtain ⟨f₂, hf₂w, hf₂K⟩ := trim_on_finset f₂_pad K₂
    rw [padColoring_weight] at hf₁w hf₂w
    -- Lift independent sets from V₁ and V₂ into Finset V
    let lift₁ : Finset {x : V // x ∈ (V₁ : Set V)} → Finset V := fun I => I.map ⟨Subtype.val, Subtype.val_injective⟩
    let lift₂ : Finset {x : V // x ∈ (V₂ : Set V)} → Finset V := fun J => J.map ⟨Subtype.val, Subtype.val_injective⟩
    -- Notice: because K is a clique, every independent set I of G[V₁] hits K in AT MOST ONE vertex!
    have hK_disj₁ : ∀ v₁ ∈ K, ∀ v₂ ∈ K, v₁ ≠ v₂ →
        ∀ I : Finset {x : V // x ∈ (V₁ : Set V)}, f₁.w I ≠ 0 →
        ¬ (v₁ ∈ lift₁ I ∧ v₂ ∈ lift₁ I) := by
      intro v₁ hv₁ v₂ hv₂ hne I hI ⟨h1, h2⟩
      have hInd : (G.induce (V₁ : Set V)).IsIndepSet (I : Set _) := by
        by_contra hn; exact hI (f₁.indep I hn)
      simp only [lift₁, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨x₁, hx₁, rfl⟩ := h1
      obtain ⟨x₂, hx₂, rfl⟩ := h2
      exact hInd (Finset.mem_coe.2 hx₁) (Finset.mem_coe.2 hx₂)
        (fun h => hne (congrArg Subtype.val h))
        (hclique (Finset.mem_coe.2 hv₁) (Finset.mem_coe.2 hv₂) hne)
    have hK_disj₂ : ∀ v₁ ∈ K, ∀ v₂ ∈ K, v₁ ≠ v₂ →
        ∀ J : Finset {x : V // x ∈ (V₂ : Set V)}, f₂.w J ≠ 0 →
        ¬ (v₁ ∈ lift₂ J ∧ v₂ ∈ lift₂ J) := by
      intro v₁ hv₁ v₂ hv₂ hne J hJ ⟨h1, h2⟩
      have hInd : (G.induce (V₂ : Set V)).IsIndepSet (J : Set _) := by
        by_contra hn; exact hJ (f₂.indep J hn)
      simp only [lift₂, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨x₁, hx₁, rfl⟩ := h1
      obtain ⟨x₂, hx₂, rfl⟩ := h2
      exact hInd (Finset.mem_coe.2 hx₁) (Finset.mem_coe.2 hx₂)
        (fun h => hne (congrArg Subtype.val h))
        (hclique (Finset.mem_coe.2 hv₁) (Finset.mem_coe.2 hv₂) hne)
    -- Strata weights in f₁ and f₂:
    -- For each k ∈ K: mass of {I | k ∈ lift₁ I} is 1, and mass of {J | k ∈ lift₂ J} is 1.
    -- For ∅: mass of {I | lift₁ I ∩ K = ∅} is r - K.card, and same for f₂!
    have hcov₁_val : ∀ k : V, ∀ hk : k ∈ K,
        (∑ I ∈ univ.filter (fun I => k ∈ lift₁ I), f₁.w I) = 1 := by
      intro k hk
      have hk1 : k ∈ V₁ := (Finset.mem_inter.1 hk).1
      have hmem : (⟨k, hk1⟩ : {x : V // x ∈ (V₁ : Set V)}) ∈ K₁ := by simp [K₁, hk]
      have h := hf₁K ⟨k, hk1⟩ hmem
      rw [cov] at h
      convert h using 2
      ext I
      simp only [lift₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxk⟩ => by
        have : x = ⟨k, hk1⟩ := Subtype.ext hxk
        exact this ▸ hx, fun h => ⟨⟨k, hk1⟩, h, rfl⟩⟩
    have hcov₂_val : ∀ k : V, ∀ hk : k ∈ K,
        (∑ J ∈ univ.filter (fun J => k ∈ lift₂ J), f₂.w J) = 1 := by
      intro k hk
      have hk2 : k ∈ V₂ := (Finset.mem_inter.1 hk).2
      have hmem : (⟨k, hk2⟩ : {x : V // x ∈ (V₂ : Set V)}) ∈ K₂ := by simp [K₂, hk]
      have h := hf₂K ⟨k, hk2⟩ hmem
      rw [cov] at h
      convert h using 2
      ext J
      simp only [lift₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxk⟩ => by
        have : x = ⟨k, hk2⟩ := Subtype.ext hxk
        exact this ▸ hx, fun h => ⟨⟨k, hk2⟩, h, rfl⟩⟩
    set E₁ := univ.filter (fun I : Finset {x : V // x ∈ (V₁ : Set V)} => Disjoint (lift₁ I) K)
    set E₂ := univ.filter (fun J : Finset {x : V // x ∈ (V₂ : Set V)} => Disjoint (lift₂ J) K)
    have hE₁_mass : ∑ I ∈ E₁, f₁.w I = r - (K.card : ℝ) := by
      have hpart : f₁.weight = (∑ k ∈ K, ∑ I ∈ univ.filter (fun I => k ∈ lift₁ I), f₁.w I) +
          ∑ I ∈ E₁, f₁.w I := by
        show (∑ I, f₁.w I) = _
        have h1 : (∑ I : Finset {x : V // x ∈ (V₁ : Set V)},
            ∑ k ∈ K, if k ∈ lift₁ I then f₁.w I else 0) + ∑ I ∈ E₁, f₁.w I =
            ∑ I : Finset {x : V // x ∈ (V₁ : Set V)}, f₁.w I := by
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases h0 : f₁.w I = 0
          · simp [h0]
          · by_cases hd : Disjoint (lift₁ I) K
            · simp only [hd, ↓reduceIte]
              have hzero : (∑ k ∈ K, if k ∈ lift₁ I then f₁.w I else 0) = 0 :=
                Finset.sum_eq_zero fun k hk => by simp [Finset.disjoint_right.1 hd hk]
              rw [hzero, zero_add]
            · simp only [hd, ↓reduceIte, add_zero]
              rw [Finset.not_disjoint_iff] at hd
              obtain ⟨k₀, hk₀I, hk₀K⟩ := hd
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀I]
              · intro k hk hne
                have hnot : k ∉ lift₁ I := fun hkI => hK_disj₁ k hk k₀ hk₀K hne I h0 ⟨hkI, hk₀I⟩
                simp [hnot]
              · intro h; exact absurd hk₀K h
        have h2 : (∑ k ∈ K, ∑ I ∈ univ.filter (fun I => k ∈ lift₁ I), f₁.w I) =
            ∑ I : Finset {x : V // x ∈ (V₁ : Set V)}, ∑ k ∈ K, if k ∈ lift₁ I then f₁.w I else 0 := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        rw [← h2] at h1
        exact h1.symm
      have hKsum : (∑ k ∈ K, ∑ I ∈ univ.filter (fun I => k ∈ lift₁ I), f₁.w I) = (K.card : ℝ) := by
        have : ∀ k ∈ K, (∑ I ∈ univ.filter (fun I => k ∈ lift₁ I), f₁.w I) = 1 := hcov₁_val
        rw [Finset.sum_congr rfl this]; simp
      linarith
    have hE₂_mass : ∑ J ∈ E₂, f₂.w J = r - (K.card : ℝ) := by
      have hpart : f₂.weight = (∑ k ∈ K, ∑ J ∈ univ.filter (fun J => k ∈ lift₂ J), f₂.w J) +
          ∑ J ∈ E₂, f₂.w J := by
        show (∑ J, f₂.w J) = _
        have h1 : (∑ J : Finset {x : V // x ∈ (V₂ : Set V)},
            ∑ k ∈ K, if k ∈ lift₂ J then f₂.w J else 0) + ∑ J ∈ E₂, f₂.w J =
            ∑ J : Finset {x : V // x ∈ (V₂ : Set V)}, f₂.w J := by
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases h0 : f₂.w J = 0
          · simp [h0]
          · by_cases hd : Disjoint (lift₂ J) K
            · simp only [hd, ↓reduceIte]
              have hzero : (∑ k ∈ K, if k ∈ lift₂ J then f₂.w J else 0) = 0 :=
                Finset.sum_eq_zero fun k hk => by simp [Finset.disjoint_right.1 hd hk]
              rw [hzero, zero_add]
            · simp only [hd, ↓reduceIte, add_zero]
              rw [Finset.not_disjoint_iff] at hd
              obtain ⟨k₀, hk₀J, hk₀K⟩ := hd
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀J]
              · intro k hk hne
                have hnot : k ∉ lift₂ J := fun hkJ => hK_disj₂ k hk k₀ hk₀K hne J h0 ⟨hkJ, hk₀J⟩
                simp [hnot]
              · intro h; exact absurd hk₀K h
        have h2 : (∑ k ∈ K, ∑ J ∈ univ.filter (fun J => k ∈ lift₂ J), f₂.w J) =
            ∑ J : Finset {x : V // x ∈ (V₂ : Set V)}, ∑ k ∈ K, if k ∈ lift₂ J then f₂.w J else 0 := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        rw [← h2] at h1
        exact h1.symm
      have hKsum : (∑ k ∈ K, ∑ J ∈ univ.filter (fun J => k ∈ lift₂ J), f₂.w J) = (K.card : ℝ) := by
        have : ∀ k ∈ K, (∑ J ∈ univ.filter (fun J => k ∈ lift₂ J), f₂.w J) = 1 := hcov₂_val
        rw [Finset.sum_congr rfl this]; simp
      linarith
    set eMass : ℝ := r - (K.card : ℝ)
    have heMass_nn : 0 ≤ eMass := by
      rw [← hE₁_mass]; exact Finset.sum_nonneg fun I _ => f₁.nonneg I
    let pairW : Finset {x : V // x ∈ (V₁ : Set V)} → Finset {x : V // x ∈ (V₂ : Set V)} → ℝ :=
      fun I J =>
        (∑ k ∈ K, if k ∈ lift₁ I ∧ k ∈ lift₂ J then f₁.w I * f₂.w J else 0) +
        (if Disjoint (lift₁ I) K ∧ Disjoint (lift₂ J) K ∧ eMass > 0 then
          f₁.w I * f₂.w J / eMass else 0)
    have hpairW_nn : ∀ I J, 0 ≤ pairW I J := fun I J => by
      dsimp only [pairW]
      refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) ?_
      · split_ifs
        · exact mul_nonneg (f₁.nonneg I) (f₂.nonneg J)
        · exact le_rfl
      · split_ifs with h
        · exact div_nonneg (mul_nonneg (f₁.nonneg I) (f₂.nonneg J)) (le_of_lt h.2.2)
        · exact le_rfl
    -- Key independence lemma: whenever `pairW I J > 0`, `lift₁ I ∪ lift₂ J` is independent in G!
    have hpair_indep : ∀ I J, pairW I J ≠ 0 → G.IsIndepSet ((lift₁ I ∪ lift₂ J : Finset V) : Set V) := by
      intro I J hpne
      -- First deduce f₁.w I ≠ 0 and f₂.w J ≠ 0
      have hf1ne : f₁.w I ≠ 0 := by
        intro h0; apply hpne; simp [pairW, h0]
      have hf2ne : f₂.w J ≠ 0 := by
        intro h0; apply hpne; simp [pairW, h0]
      have hI1 : (G.induce (V₁ : Set V)).IsIndepSet (I : Set _) := by
        by_contra hn; exact hf1ne (f₁.indep I hn)
      have hJ2 : (G.induce (V₂ : Set V)).IsIndepSet (J : Set _) := by
        by_contra hn; exact hf2ne (f₂.indep J hn)
      -- Moreover, lift₁ I ∩ K = lift₂ J ∩ K!
      have hKeq : ∀ v ∈ K, v ∈ lift₁ I ↔ v ∈ lift₂ J := by
        dsimp only [pairW] at hpne
        by_cases hE : Disjoint (lift₁ I) K ∧ Disjoint (lift₂ J) K ∧ eMass > 0
        · intro v hv
          exact ⟨fun h1 => False.elim (Finset.disjoint_right.1 hE.1 hv h1),
                 fun h2 => False.elim (Finset.disjoint_right.1 hE.2.1 hv h2)⟩
        · simp only [hE, ↓reduceIte, add_zero] at hpne
          obtain ⟨k₀, hk₀K, hk₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
          have hk₀both : k₀ ∈ lift₁ I ∧ k₀ ∈ lift₂ J := by
            by_contra hn; apply hk₀ne; simp [hn]
          intro v hv
          by_cases hvk : v = k₀
          · subst hvk; exact ⟨fun _ => hk₀both.2, fun _ => hk₀both.1⟩
          · exact ⟨fun h1 => False.elim (hK_disj₁ v hv k₀ hk₀K hvk I hf1ne ⟨h1, hk₀both.1⟩),
                   fun h2 => False.elim (hK_disj₂ v hv k₀ hk₀K hvk J hf2ne ⟨h2, hk₀both.2⟩)⟩
      intro u hu v hv hne hadj
      simp only [Finset.mem_coe, Finset.mem_union] at hu hv
      have hL1_ind : ∀ x ∈ lift₁ I, ∀ y ∈ lift₁ I, x ≠ y → ¬ G.Adj x y := by
        intro x hx y hy hxy ha
        simp only [lift₁, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
        exact hI1 (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') (fun h => hxy (congrArg Subtype.val h)) ha
      have hL2_ind : ∀ x ∈ lift₂ J, ∀ y ∈ lift₂ J, x ≠ y → ¬ G.Adj x y := by
        intro x hx y hy hxy ha
        simp only [lift₂, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
        exact hJ2 (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') (fun h => hxy (congrArg Subtype.val h)) ha
      have hsub1 : ∀ x ∈ lift₁ I, x ∈ V₁ := by
        intro x hx; simp only [lift₁, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        obtain ⟨x', _, rfl⟩ := hx; exact x'.2
      have hsub2 : ∀ x ∈ lift₂ J, x ∈ V₂ := by
        intro x hx; simp only [lift₂, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        obtain ⟨x', _, rfl⟩ := hx; exact x'.2
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
      · exact hL1_ind u hu1 v hv1 hne hadj
      · by_cases hu2' : u ∈ V₂
        · have huK : u ∈ K := Finset.mem_inter.2 ⟨hsub1 u hu1, hu2'⟩
          exact hL2_ind u ((hKeq u huK).1 hu1) v hv2 hne hadj
        · by_cases hv1' : v ∈ V₁
          · have hvK : v ∈ K := Finset.mem_inter.2 ⟨hv1', hsub2 v hv2⟩
            exact hL1_ind u hu1 v ((hKeq v hvK).2 hv2) hne hadj
          · exact hsep u (hsub1 u hu1) v (hsub2 v hv2) hu2' hv1' hadj
      · by_cases hv2' : v ∈ V₂
        · have hvK : v ∈ K := Finset.mem_inter.2 ⟨hsub1 v hv1, hv2'⟩
          exact hL2_ind u hu2 v ((hKeq v hvK).1 hv1) hne hadj
        · by_cases hu1' : u ∈ V₁
          · have huK : u ∈ K := Finset.mem_inter.2 ⟨hu1', hsub2 u hu2⟩
            exact hL1_ind u ((hKeq u huK).2 hu2) v hv1 hne hadj
          · exact hsep v (hsub1 v hv1) u (hsub2 u hu2) hv2' hu1' (G.symm.symm _ _ hadj)
      · exact hL2_ind u hu2 v hv2 hne hadj
    -- Marginals of pairW: summing over J gives f₁.w I, and summing over I gives f₂.w J!
    have hmarg₁ : ∀ I, (∑ J, pairW I J) = f₁.w I := by
      intro I
      by_cases h0 : f₁.w I = 0
      · simp [pairW, h0]
      · dsimp only [pairW]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        by_cases hd : Disjoint (lift₁ I) K
        · have hK0 : (∑ k ∈ K, ∑ J, if k ∈ lift₁ I ∧ k ∈ lift₂ J then f₁.w I * f₂.w J else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun J _ => by
              simp [Finset.disjoint_right.1 hd hk]
          rw [hK0, zero_add]
          by_cases hpos : eMass > 0
          · have hEsum : (∑ J, if Disjoint (lift₁ I) K ∧ Disjoint (lift₂ J) K ∧ eMass > 0 then
                f₁.w I * f₂.w J / eMass else 0) = (f₁.w I / eMass) * ∑ J ∈ E₂, f₂.w J := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun J _ => ?_
              by_cases hJ : Disjoint (lift₂ J) K
              · simp [hd, hJ, hpos]; ring
              · simp [hJ]
            rw [hEsum, hE₂_mass]
            have hne : eMass ≠ 0 := ne_of_gt hpos
            show (f₁.w I / eMass) * eMass = f₁.w I
            field_simp
          · have he0 : eMass = 0 := le_antisymm (not_lt.1 hpos) heMass_nn
            have hI0 : f₁.w I = 0 := by
              have hsum0 : ∑ I' ∈ E₁, f₁.w I' = 0 := by rw [hE₁_mass]; exact he0
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun I' _ => f₁.nonneg I')).1 hsum0 I
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
            exact absurd hI0 h0
        · have hE0 : (∑ J, if Disjoint (lift₁ I) K ∧ Disjoint (lift₂ J) K ∧ eMass > 0 then
              f₁.w I * f₂.w J / eMass else 0) = 0 :=
            Finset.sum_eq_zero fun J _ => by simp [hd]
          rw [hE0, add_zero]
          rw [Finset.not_disjoint_iff] at hd
          obtain ⟨k₀, hk₀I, hk₀K⟩ := hd
          rw [Finset.sum_eq_single k₀]
          · have h1 : (∑ J, if k₀ ∈ lift₁ I ∧ k₀ ∈ lift₂ J then f₁.w I * f₂.w J else 0) =
                f₁.w I * ∑ J ∈ univ.filter (fun J => k₀ ∈ lift₂ J), f₂.w J := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun J _ => by by_cases hJ : k₀ ∈ lift₂ J <;> simp [hk₀I, hJ]
            rw [h1, hcov₂_val k₀ hk₀K, mul_one]
          · intro k hk hne
            refine Finset.sum_eq_zero fun J _ => by
              have hnot : k ∉ lift₁ I := fun hkI => hK_disj₁ k hk k₀ hk₀K hne I h0 ⟨hkI, hk₀I⟩
              simp [hnot]
          · intro h; exact absurd hk₀K h
    have hmarg₂ : ∀ J, (∑ I, pairW I J) = f₂.w J := by
      intro J
      by_cases h0 : f₂.w J = 0
      · simp [pairW, h0]
      · dsimp only [pairW]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        by_cases hd : Disjoint (lift₂ J) K
        · have hK0 : (∑ k ∈ K, ∑ I, if k ∈ lift₁ I ∧ k ∈ lift₂ J then f₁.w I * f₂.w J else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun I _ => by
              simp [Finset.disjoint_right.1 hd hk]
          rw [hK0, zero_add]
          by_cases hpos : eMass > 0
          · have hEsum : (∑ I, if Disjoint (lift₁ I) K ∧ Disjoint (lift₂ J) K ∧ eMass > 0 then
                f₁.w I * f₂.w J / eMass else 0) = (f₂.w J / eMass) * ∑ I ∈ E₁, f₁.w I := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun I _ => ?_
              by_cases hI : Disjoint (lift₁ I) K
              · simp [hd, hI, hpos]; ring
              · simp [hI]
            rw [hEsum, hE₁_mass]
            have hne : eMass ≠ 0 := ne_of_gt hpos
            show (f₂.w J / eMass) * eMass = f₂.w J
            field_simp
          · have he0 : eMass = 0 := le_antisymm (not_lt.1 hpos) heMass_nn
            have hJ0 : f₂.w J = 0 := by
              have hsum0 : ∑ J' ∈ E₂, f₂.w J' = 0 := by rw [hE₂_mass]; exact he0
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun J' _ => f₂.nonneg J')).1 hsum0 J
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
            exact absurd hJ0 h0
        · have hE0 : (∑ I, if Disjoint (lift₁ I) K ∧ Disjoint (lift₂ J) K ∧ eMass > 0 then
              f₁.w I * f₂.w J / eMass else 0) = 0 :=
            Finset.sum_eq_zero fun I _ => by simp [hd]
          rw [hE0, add_zero]
          rw [Finset.not_disjoint_iff] at hd
          obtain ⟨k₀, hk₀J, hk₀K⟩ := hd
          rw [Finset.sum_eq_single k₀]
          · have h1 : (∑ I, if k₀ ∈ lift₁ I ∧ k₀ ∈ lift₂ J then f₁.w I * f₂.w J else 0) =
                f₂.w J * ∑ I ∈ univ.filter (fun I => k₀ ∈ lift₁ I), f₁.w I := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun I _ => by
                by_cases hI : k₀ ∈ lift₁ I <;> simp [hk₀J, hI, mul_comm]
            rw [h1, hcov₁_val k₀ hk₀K, mul_one]
          · intro k hk hne
            refine Finset.sum_eq_zero fun I _ => by
              have hnot : k ∉ lift₂ J := fun hkJ => hK_disj₂ k hk k₀ hk₀K hne J h0 ⟨hkJ, hk₀J⟩
              simp [hnot]
          · intro h; exact absurd hk₀K h
    let wG : Finset V → ℝ := fun S =>
      ∑ I, ∑ J, if lift₁ I ∪ lift₂ J = S then pairW I J else 0
    let fG : FracColoring G := {
      w := wG
      nonneg := fun S => Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => by
        split_ifs
        · exact hpairW_nn I J
        · exact le_rfl
      indep := fun S hS => by
        refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => ?_
        split_ifs with heq
        · by_contra hne
          exact hS (heq ▸ hpair_indep I J hne)
        · rfl
      cover := fun v => by
        have hv : v ∈ V₁ ∨ v ∈ V₂ := by
          have : v ∈ V₁ ∪ V₂ := by rw [hcov]; exact Finset.mem_univ v
          exact Finset.mem_union.1 this
        -- cov wG v = ∑ I, ∑ J, if v ∈ lift₁ I ∪ lift₂ J then pairW I J else 0
        have hcovG : cov wG v = ∑ I, ∑ J, if v ∈ lift₁ I ∪ lift₂ J then pairW I J else 0 := by
          rw [cov_eq]
          dsimp only [wG]
          have h1 : (∑ S : Finset V, if v ∈ S then (∑ I, ∑ J, if lift₁ I ∪ lift₂ J = S then pairW I J else 0) else 0) =
              ∑ I, ∑ J, ∑ S : Finset V, if v ∈ S then (if lift₁ I ∪ lift₂ J = S then pairW I J else 0) else 0 := by
            calc (∑ S : Finset V, if v ∈ S then (∑ I, ∑ J, if lift₁ I ∪ lift₂ J = S then pairW I J else 0) else 0)
                = ∑ S : Finset V, ∑ I, ∑ J, if v ∈ S then (if lift₁ I ∪ lift₂ J = S then pairW I J else 0) else 0 := by
                  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
              _ = ∑ I, ∑ S : Finset V, ∑ J, if v ∈ S then (if lift₁ I ∪ lift₂ J = S then pairW I J else 0) else 0 :=
                  Finset.sum_comm
              _ = ∑ I, ∑ J, ∑ S : Finset V, if v ∈ S then (if lift₁ I ∪ lift₂ J = S then pairW I J else 0) else 0 :=
                  Finset.sum_congr rfl fun I _ => Finset.sum_comm
          rw [h1]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_eq_single (lift₁ I ∪ lift₂ J)]
          · simp
          · intro S _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        change 1 ≤ cov wG v
        rw [hcovG]
        rcases hv with hv1 | hv2
        · calc (1 : ℝ) ≤ cov f₁.w ⟨v, hv1⟩ := f₁.cover ⟨v, hv1⟩
            _ = ∑ I, if v ∈ lift₁ I then f₁.w I else 0 := by
                rw [cov_eq]
                refine Finset.sum_congr rfl fun I _ => ?_
                have hiff : ⟨v, hv1⟩ ∈ I ↔ v ∈ lift₁ I := by
                  simp only [lift₁, Finset.mem_map, Function.Embedding.coeFn_mk]
                  exact ⟨fun h => ⟨⟨v, hv1⟩, h, rfl⟩,
                         fun ⟨x, hx, hxv⟩ => by have : x = ⟨v, hv1⟩ := Subtype.ext hxv; exact this ▸ hx⟩
                simp [hiff]
            _ = ∑ I, ∑ J, if v ∈ lift₁ I then pairW I J else 0 := by
                refine Finset.sum_congr rfl fun I _ => ?_
                by_cases h : v ∈ lift₁ I
                · simp [h, hmarg₁ I]
                · simp [h]
            _ ≤ ∑ I, ∑ J, if v ∈ lift₁ I ∪ lift₂ J then pairW I J else 0 := by
                refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
                by_cases h : v ∈ lift₁ I
                · simp [h, Finset.mem_union_left _ h]
                · simp only [h, ↓reduceIte]
                  split_ifs
                  · exact hpairW_nn I J
                  · exact le_rfl
        · calc (1 : ℝ) ≤ cov f₂.w ⟨v, hv2⟩ := f₂.cover ⟨v, hv2⟩
            _ = ∑ J, if v ∈ lift₂ J then f₂.w J else 0 := by
                rw [cov_eq]
                refine Finset.sum_congr rfl fun J _ => ?_
                have hiff : ⟨v, hv2⟩ ∈ J ↔ v ∈ lift₂ J := by
                  simp only [lift₂, Finset.mem_map, Function.Embedding.coeFn_mk]
                  exact ⟨fun h => ⟨⟨v, hv2⟩, h, rfl⟩,
                         fun ⟨x, hx, hxv⟩ => by have : x = ⟨v, hv2⟩ := Subtype.ext hxv; exact this ▸ hx⟩
                simp [hiff]
            _ = ∑ J, ∑ I, if v ∈ lift₂ J then pairW I J else 0 := by
                refine Finset.sum_congr rfl fun J _ => ?_
                by_cases h : v ∈ lift₂ J
                · simp [h, hmarg₂ J]
                · simp [h]
            _ = ∑ I, ∑ J, if v ∈ lift₂ J then pairW I J else 0 := Finset.sum_comm
            _ ≤ ∑ I, ∑ J, if v ∈ lift₁ I ∪ lift₂ J then pairW I J else 0 := by
                refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
                by_cases h : v ∈ lift₂ J
                · simp [h, Finset.mem_union_right _ h]
                · simp only [h, ↓reduceIte]
                  split_ifs
                  · exact hpairW_nn I J
                  · exact le_rfl }
    have hwtG : fG.weight = r := by
      show (∑ S : Finset V, ∑ I, ∑ J, if lift₁ I ∪ lift₂ J = S then pairW I J else 0) = r
      calc (∑ S : Finset V, ∑ I, ∑ J, if lift₁ I ∪ lift₂ J = S then pairW I J else 0)
          = ∑ I, ∑ S : Finset V, ∑ J, if lift₁ I ∪ lift₂ J = S then pairW I J else 0 := Finset.sum_comm
        _ = ∑ I, ∑ J, ∑ S : Finset V, if lift₁ I ∪ lift₂ J = S then pairW I J else 0 :=
            Finset.sum_congr rfl fun I _ => Finset.sum_comm
        _ = ∑ I, ∑ J, pairW I J := by
            refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.sum_eq_single (lift₁ I ∪ lift₂ J)]
            · simp
            · intro S _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ I, f₁.w I := Finset.sum_congr rfl fun I _ => hmarg₁ I
        _ = r := hf₁w
    exact hwtG ▸ fracChromaticNumber_le fG
  · exact max_le (fracChromaticNumber_induce_le V₁) (fracChromaticNumber_induce_le V₂)

end CliqueSum

/-! ### Part 2: Exact fractional chromatic number of cycles and outerplanar linear denominator bound -/

/-- The cycle graph `C_n` on `Fin n` (`n ≥ 3`): `i` is adjacent to `i + 1` and `i - 1`. -/
def cycleGraph (n : ℕ) [NeZero n] : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Every independent set of the odd cycle `C_{2m+1}` (`m ≥ 1`) has cardinality at most `m`. -/
lemma oddCycle_indep_card_le (m : ℕ) (hm : 1 ≤ m) {I : Finset (Fin (2 * m + 1))}
    (hI : (cycleGraph (2 * m + 1)).IsIndepSet (I : Set (Fin (2 * m + 1)))) :
    I.card ≤ m := by
  -- Map `i ↦ i + 1` sends `I` injectively into `Iᶜ` (disjoint from `I`), so `2 * I.card ≤ 2 * m + 1`!
  let f : Fin (2 * m + 1) ↪ Fin (2 * m + 1) :=
    ⟨fun i => i + 1, fun a b h => by simpa using h⟩
  have hdisj : Disjoint I (I.map f) := by
    rw [Finset.disjoint_left]
    intro x hx hxmap
    rw [Finset.mem_map] at hxmap
    obtain ⟨y, hy, rfl⟩ := hxmap
    have hne : y ≠ y + 1 := by
      intro heq
      have h1 : (1 : Fin (2 * m + 1)) = 0 := by
        have := congrArg (fun z => z - y) heq
        simpa using this.symm
      have hval := congrArg Fin.val h1
      have hgt : 1 < 2 * m + 1 := by omega
      simp [Nat.mod_eq_of_lt hgt] at hval
    exact hI (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hne ⟨hne, Or.inl rfl⟩
  have hle : (I ∪ I.map f).card ≤ Fintype.card (Fin (2 * m + 1)) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Fintype.card_fin] at hle
  omega

/-- Exact fractional chromatic number of the odd cycle `C_{2m+1}` (`m ≥ 1`):
`χ_f(C_{2m+1}) = (2m + 1) / m`. -/
theorem oddCycle_chi_f (m : ℕ) (hm : 1 ≤ m) :
    fracChromaticNumber (cycleGraph (2 * m + 1)) = ((2 * m + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply le_antisymm
  · -- Upper bound: uniform weight `1 / m` on the `2m + 1` rotated independent sets of size `m`
    -- `S_r = { r + 2*j | j : Fin m }`!
    let S : Fin (2 * m + 1) → Finset (Fin (2 * m + 1)) := fun r =>
      univ.image (fun j : Fin m => r + ⟨2 * j.val, by omega⟩)
    have hS_indep : ∀ r, (cycleGraph (2 * m + 1)).IsIndepSet (S r : Set (Fin (2 * m + 1))) := by
      intro r u hu v hv _ ⟨_, hadj⟩
      simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      obtain ⟨j₁, rfl⟩ := hu
      obtain ⟨j₂, rfl⟩ := hv
      rcases hadj with h | h
      · have hcancel : (⟨2 * j₂.val, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j₁.val, by omega⟩ + 1 := by
          have := congrArg (fun z => z - r) h
          simpa [add_assoc] using this
        have hval := congrArg Fin.val hcancel
        have hgt : 1 < 2 * m + 1 := by omega
        have h1 : (⟨2 * j₁.val, by omega⟩ + (1 : Fin (2 * m + 1))).val = 2 * j₁.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt hgt]
        rw [h1] at hval; dsimp at hval; omega
      · have hcancel : (⟨2 * j₁.val, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j₂.val, by omega⟩ + 1 := by
          have := congrArg (fun z => z - r) h
          simpa [add_assoc] using this
        have hval := congrArg Fin.val hcancel
        have hgt : 1 < 2 * m + 1 := by omega
        have h1 : (⟨2 * j₂.val, by omega⟩ + (1 : Fin (2 * m + 1))).val = 2 * j₂.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt hgt]
        rw [h1] at hval; dsimp at hval; omega
    let f : FracColoring (cycleGraph (2 * m + 1)) := {
      w := fun I => ∑ r : Fin (2 * m + 1), if I = S r then (1 : ℝ) / m else 0
      nonneg := fun I => Finset.sum_nonneg fun r _ => by split_ifs <;> positivity
      indep := fun I hI => Finset.sum_eq_zero fun r _ => by
        split_ifs with h
        · exact absurd (h ▸ hS_indep r) hI
        · rfl
      cover := fun v => by
        change 1 ≤ cov (fun I => ∑ r : Fin (2 * m + 1), if I = S r then (1 : ℝ) / m else 0) v
        rw [cov_eq]
        have h1 : (∑ I : Finset (Fin (2 * m + 1)),
            if v ∈ I then (∑ r : Fin (2 * m + 1), if I = S r then (1 : ℝ) / m else 0) else 0) =
            ∑ r : Fin (2 * m + 1), if v ∈ S r then (1 : ℝ) / m else 0 := by
          have hswap : (∑ I : Finset (Fin (2 * m + 1)),
              if v ∈ I then (∑ r : Fin (2 * m + 1), if I = S r then (1 : ℝ) / m else 0) else 0) =
              ∑ r : Fin (2 * m + 1), ∑ I : Finset (Fin (2 * m + 1)),
                if v ∈ I then (if I = S r then (1 : ℝ) / m else 0) else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
          rw [hswap]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (S r)]
          · simp
          · intro I _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
        have hcard : (univ.filter (fun r : Fin (2 * m + 1) => v ∈ S r)).card = m := by
          have heq : univ.filter (fun r : Fin (2 * m + 1) => v ∈ S r) =
              univ.image (fun j : Fin m => v - ⟨2 * j.val, by omega⟩) := by
            ext r
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨j, hrv⟩
              exact ⟨j, by rw [← hrv]; abel⟩
            · rintro ⟨j, rfl⟩
              exact ⟨j, by abel⟩
          rw [heq, Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
          intro j₁ _ j₂ _ hsub
          have h1 : (⟨2 * j₁.val, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * j₂.val, by omega⟩ := by
            have := congrArg (fun z => v - z) hsub
            simpa using this
          have := congrArg Fin.val h1; dsimp at this
          exact Fin.ext (by omega)
        rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
        rw [mul_one_div_cancel hmne] }
    have hwt : f.weight = ((2 * m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      show (∑ I : Finset (Fin (2 * m + 1)), ∑ r : Fin (2 * m + 1), if I = S r then (1 : ℝ) / m else 0) = _
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin (2 * m + 1),
          (∑ I : Finset (Fin (2 * m + 1)), if I = S r then (1 : ℝ) / m else 0) = (1 : ℝ) / m :=
        fun r => by simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    exact hwt ▸ fracChromaticNumber_le f
  · -- Lower bound: `∑_v cov(v) ≥ 2m + 1`, while each independent set covers at most `m` vertices!
    apply le_fracChromaticNumber
    intro f
    have h1 : ((2 * m + 1 : ℕ) : ℝ) ≤ ∑ v : Fin (2 * m + 1), cov f.w v := by
      calc ((2 * m + 1 : ℕ) : ℝ) = ∑ _v : Fin (2 * m + 1), (1 : ℝ) := by simp
        _ ≤ ∑ v : Fin (2 * m + 1), cov f.w v := Finset.sum_le_sum fun v _ => f.cover v
    have h2 : ∑ v : Fin (2 * m + 1), cov f.w v ≤ (m : ℝ) * f.weight := by
      rw [sum_cov]
      change _ ≤ (m : ℝ) * ∑ I : Finset (Fin (2 * m + 1)), f.w I
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      rw [Finset.inter_univ]
      by_cases hI : (cycleGraph (2 * m + 1)).IsIndepSet (I : Set (Fin (2 * m + 1)))
      · have hc : (I.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast oddCycle_indep_card_le m hm hI
        calc f.w I * (I.card : ℝ) ≤ f.w I * (m : ℝ) := mul_le_mul_of_nonneg_left hc (f.nonneg I)
          _ = (m : ℝ) * f.w I := mul_comm _ _
      · rw [f.indep I hI, zero_mul, mul_zero]
    rw [div_le_iff₀ hmpos]
    linarith

/-- Even cycles `C_{2m}` (`m ≥ 2`) are bipartite with an edge, so `χ_f(C_{2m}) = 2`. -/
theorem evenCycle_chi_f (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m)] :
    fracChromaticNumber (cycleGraph (2 * m)) = 2 := by
  apply le_antisymm
  · let E0 : Finset (Fin (2 * m)) := univ.filter (fun v => v.val % 2 = 0)
    let E1 : Finset (Fin (2 * m)) := univ.filter (fun v => v.val % 2 = 1)
    have hpar : ∀ (u v : Fin (2 * m)), (cycleGraph (2 * m)).Adj u v → u.val % 2 ≠ v.val % 2 := by
      intro u v ⟨_, hadj⟩
      have hgt : 1 < 2 * m := by omega
      have h1 : (1 : Fin (2 * m)).val = 1 := by simp [Nat.mod_eq_of_lt hgt]
      have hmod_step : ∀ x : Fin (2 * m), (x + 1).val % 2 = (x.val + 1) % 2 := by
        intro x
        rw [Fin.val_add, h1]
        by_cases hlt : x.val + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : x.val + 1 = 2 * m := by omega
          rw [heq, Nat.mod_self]; omega
      rcases hadj with rfl | rfl
      · rw [hmod_step u]; omega
      · rw [hmod_step v]; omega
    have hE0 : (cycleGraph (2 * m)).IsIndepSet (E0 : Set _) := by
      intro u hu v hv _ ha
      simp only [E0, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hpar u v ha (hu.trans hv.symm)
    have hE1 : (cycleGraph (2 * m)).IsIndepSet (E1 : Set _) := by
      intro u hu v hv _ ha
      simp only [E1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hpar u v ha (hu.trans hv.symm)
    let f : FracColoring (cycleGraph (2 * m)) := {
      w := fun I => (if I = E0 then (1 : ℝ) else 0) + (if I = E1 then (1 : ℝ) else 0)
      nonneg := fun I => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      indep := fun I hI => by
        have h0 : I ≠ E0 := fun h => hI (h ▸ hE0)
        have h1 : I ≠ E1 := fun h => hI (h ▸ hE1)
        simp [h0, h1]
      cover := fun v => by
        change 1 ≤ cov (fun I => (if I = E0 then (1 : ℝ) else 0) + (if I = E1 then (1 : ℝ) else 0)) v
        rw [cov_eq]
        have hsum : (∑ I : Finset (Fin (2 * m)), if v ∈ I then
            ((if I = E0 then (1 : ℝ) else 0) + (if I = E1 then (1 : ℝ) else 0)) else 0) =
            (if v ∈ E0 then (1 : ℝ) else 0) + (if v ∈ E1 then (1 : ℝ) else 0) := by
          have hs : (∑ I : Finset (Fin (2 * m)), if v ∈ I then
              ((if I = E0 then (1 : ℝ) else 0) + (if I = E1 then (1 : ℝ) else 0)) else 0) =
              (∑ I, if v ∈ I then (if I = E0 then (1 : ℝ) else 0) else 0) +
              (∑ I, if v ∈ I then (if I = E1 then (1 : ℝ) else 0) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
          rw [hs]
          congr 1
          · rw [Finset.sum_eq_single E0]
            · simp
            · intro I _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single E1]
            · simp
            · intro I _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        by_cases hp : v.val % 2 = 0
        · have hv0 : v ∈ E0 := by simp [E0, hp]
          have hv1 : v ∉ E1 := by simp [E1, hp]
          simp [hv0, hv1]
        · have hp1 : v.val % 2 = 1 := by omega
          have hv0 : v ∉ E0 := by simp [E0, hp]
          have hv1 : v ∈ E1 := by simp [E1, hp1]
          simp [hv0, hv1] }
    have hwt : f.weight = 2 := by
      show (∑ I : Finset (Fin (2 * m)), ((if I = E0 then (1 : ℝ) else 0) + (if I = E1 then (1 : ℝ) else 0))) = 2
      rw [Finset.sum_add_distrib]; simp; norm_num
    exact hwt ▸ fracChromaticNumber_le f
  · have hclique : (cycleGraph (2 * m)).IsClique ({0, 1} : Finset (Fin (2 * m))) := by
      intro u hu v hv hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hne, Or.inl (by simp)⟩
      · exact ⟨hne, Or.inr (by simp)⟩
      · exact absurd rfl hne
    have h01 : (0 : Fin (2 * m)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      have hgt : 1 < 2 * m := by omega
      simp [Nat.mod_eq_of_lt hgt] at hv
    have hle := card_le_fracChromaticNumber_of_isClique (G := cycleGraph (2 * m)) hclique
    simpa [Finset.card_pair h01] using hle

/-- **Linear denominator bound for clique-sums of cycles, edges, and singletons**
(`Proposition~\ref{outerplanar-linear}`): if a family of fractional chromatic numbers is closed
under `max` (clique-sums via `fracChromaticNumber_clique_sum`) and generated by cycles `C_ℓ`
(`ℓ ≤ N`) and cliques `K_1, K_2`, then every resulting value equals `p / q` with `1 ≤ q ≤ max 1 ((N - 1) / 2)`. -/
theorem outerplanar_denom_linear_of_max {N : ℕ} {S : Finset ℝ}
    (hne : S.Nonempty)
    (hgen : ∀ x ∈ S, (x = 1 ∨ x = 2) ∨ ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ N ∧ x = ((2 * m + 1 : ℕ) : ℝ) / m) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ max 1 ((N - 1) / 2) ∧ S.max' hne = (p : ℝ) / q := by
  have hmem : S.max' hne ∈ S := Finset.max'_mem S hne
  rcases hgen _ hmem with (h1 | h2) | ⟨m, hm1, hmN, hval⟩
  · exact ⟨1, 1, le_rfl, le_max_left _ _, by simp [h1]⟩
  · exact ⟨2, 1, le_rfl, le_max_left _ _, by simp [h2]⟩
  · exact ⟨2 * m + 1, m, hm1, le_trans (by omega : m ≤ (N - 1) / 2) (le_max_right _ _), hval⟩

/-! ### Part 3: Full Outerplanar Non-Crossing Chord-Decomposition Theorem -/

/-- A biconnected outerplanar graph on `n ≥ 3` vertices (represented in outer-face cyclic order):
it contains the outer cycle `C_n` and every two chords are non-crossing in cyclic order. -/
def IsOuterplanarPolygon (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) : Prop :=
  (∀ u v : Fin n, (cycleGraph n).Adj u v → G.Adj u v) ∧
  (∀ a b c d : Fin n, a.val < c.val → c.val < b.val → b.val < d.val → ¬(G.Adj a b ∧ G.Adj c d))

private lemma fracChromaticNumber_le_of_iso {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {G1 : SimpleGraph A} {G2 : SimpleGraph B} (iso : G1 ≃g G2) :
    fracChromaticNumber G2 ≤ fracChromaticNumber G1 := by
  obtain ⟨f, hf⟩ := exists_optimal G1
  rw [← hf]
  let eqv : Finset B ≃ Finset A :=
    { toFun := fun J => J.image iso.symm
      invFun := fun I => I.image iso
      left_inv := fun J => by ext x; simp [Finset.mem_image]
      right_inv := fun I => by ext x; simp [Finset.mem_image] }
  let f2 : FracColoring G2 := {
    w := fun J => f.w (eqv J)
    nonneg := fun J => f.nonneg _
    indep := fun J hJ => by
      apply f.indep
      intro hI
      apply hJ
      intro x hx y hy hne hadj
      have hx' : iso.symm x ∈ (eqv J : Set A) :=
        Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))
      have hy' : iso.symm y ∈ (eqv J : Set A) :=
        Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hy))
      exact hI hx' hy' (iso.symm.injective.ne hne) (iso.symm.map_rel_iff.2 hadj)
    cover := fun y => by
      have hcov : cov (fun J => f.w (eqv J)) y = cov f.w (iso.symm y) := by
        rw [cov_eq, cov_eq]
        refine Fintype.sum_equiv eqv _ _ fun J => ?_
        have hmem : y ∈ J ↔ iso.symm y ∈ eqv J := by
          simp [eqv, Finset.mem_image]
        simp [hmem]
      change 1 ≤ cov _ y; rw [hcov]; exact f.cover (iso.symm y) }
  have hwt : f2.weight = f.weight := Fintype.sum_equiv eqv _ _ fun _ => rfl
  exact hwt ▸ fracChromaticNumber_le f2

/-- Graph isomorphism preserves `fracChromaticNumber`. -/
lemma fracChromaticNumber_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    fracChromaticNumber G = fracChromaticNumber H :=
  le_antisymm (fracChromaticNumber_le_of_iso e.symm) (fracChromaticNumber_le_of_iso e)

/-- Helper: adjacency in `cycleGraph n` (`n ≥ 3`) when `u.val < v.val` holds iff `v = u + 1` or `(u = 0 ∧ v = n - 1)`. -/
private lemma cycleGraph_adj_of_lt {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} (hlt : u.val < v.val)
    (h : v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n)) :
    (cycleGraph n).Adj u v := by
  have hne : u ≠ v := fun heq => by subst heq; omega
  refine ⟨hne, ?_⟩
  rcases h with h1 | ⟨h0, hlast⟩
  · left
    have h1' : (u.val + 1) % n = v.val := by rw [← h1]; exact Nat.mod_eq_of_lt (by omega)
    exact Fin.ext (by simp [Fin.val_add, h1', Nat.mod_eq_of_lt (by omega : 1 < n)])
  · right
    have h1' : (v.val + 1) % n = u.val := by rw [hlast, Nat.mod_self, h0]
    exact Fin.ext (by simp [Fin.val_add, h1', Nat.mod_eq_of_lt (by omega : 1 < n)])

/-- Converse helper: if `(cycleGraph n).Adj u v` (`n ≥ 3`) and `u.val < v.val`, then
`v.val = u.val + 1` or `(u.val = 0 ∧ v.val + 1 = n)`. -/
private lemma cycleGraph_adj_imp_lt {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n}
    (huv : (cycleGraph n).Adj u v) (hlt : u.val < v.val) :
    v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n) := by
  have hone : (1 : Fin n).val = 1 := by
    change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rcases huv.2 with h1 | h2
  · have hv := congrArg Fin.val h1
    simp only [Fin.val_add, hone] at hv
    by_cases hu1 : u.val + 1 < n
    · rw [Nat.mod_eq_of_lt hu1] at hv; left; exact hv
    · have : u.val + 1 = n := by have := u.isLt; omega
      omega
  · have hu := congrArg Fin.val h2
    simp only [Fin.val_add, hone] at hu
    by_cases hv1 : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hv1] at hu; omega
    · have hvlast : v.val + 1 = n := by have := v.isLt; omega
      rw [hvlast, Nat.mod_self] at hu
      right; exact ⟨hu, hvlast⟩

/-- **Exact fractional chromatic number of every biconnected outerplanar graph (polygon with
pairwise non-crossing chords)** via strong induction on `n` and `fracChromaticNumber_clique_sum`
along a `K_2` chord separator! -/
theorem outerplanarPolygon_chi_f :
    ∀ n : ℕ, [NeZero n] → 3 ≤ n → ∀ G : SimpleGraph (Fin n), IsOuterplanarPolygon n G →
      fracChromaticNumber G = 2 ∨
        ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧ fracChromaticNumber G = ((2 * m + 1 : ℕ) : ℝ) / m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro _ hn G ⟨hcyc, hnc⟩
    by_cases hchord : ∃ a b : Fin n, a.val + 1 < b.val ∧ ¬(a.val = 0 ∧ b.val + 1 = n) ∧ G.Adj a b
    · -- Case 1: `G` has a chord `(a, b)` → `K_2` clique-sum split into two strictly smaller polygons!
      rcases hchord with ⟨a, b, hab_gap, hnotwrap, hab_adj⟩
      let V1 : Finset (Fin n) := univ.filter (fun x : Fin n => a.val ≤ x.val ∧ x.val ≤ b.val)
      let V2 : Finset (Fin n) := univ.filter (fun x : Fin n => x.val ≤ a.val ∨ b.val ≤ x.val)
      have hcov : V1 ∪ V2 = univ := by
        ext x; simp only [V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hsep : ∀ u ∈ V1, ∀ v ∈ V2, u ∉ V2 → v ∉ V1 → ¬G.Adj u v := by
        intro u hu1 v hv2 hu2 hv1 hadj
        simp only [V1, V2, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hv2 hu2 hv1
        have hu' : a.val < u.val ∧ u.val < b.val := by omega
        have hv' : v.val < a.val ∨ b.val < v.val := by omega
        rcases hv' with hva | hbv
        · exact hnc v u a b hva hu'.1 hu'.2 ⟨G.symm.symm _ _ hadj, hab_adj⟩
        · exact hnc a b u v hu'.1 hu'.2 hbv ⟨hab_adj, hadj⟩
      have hK : G.IsClique ((V1 ∩ V2 : Finset (Fin n)) : Set (Fin n)) := by
        intro u hu v hv hne
        simp only [V1, V2, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have hu' : u = a ∨ u = b := by
          rcases (show u.val = a.val ∨ u.val = b.val by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hv' : v = a ∨ v = b := by
          rcases (show v.val = a.val ∨ v.val = b.val by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact absurd rfl hne
        · exact hab_adj
        · exact G.symm.symm _ _ hab_adj
        · exact absurd rfl hne
      have hcs := fracChromaticNumber_clique_sum V1 V2 hcov hsep hK
      -- Sub-polygon 1 on `n1 = b.val - a.val + 1` vertices (`3 ≤ n1 < n`)
      let n1 : ℕ := b.val - a.val + 1
      have hn1_ge : 3 ≤ n1 := by omega
      have hn1_lt : n1 < n := by have := b.isLt; omega
      have : NeZero n1 := ⟨by omega⟩
      let f1 : Fin n1 → {x : Fin n // x ∈ (V1 : Set (Fin n))} :=
        fun i => ⟨⟨a.val + i.val, by have := b.isLt; have := i.isLt; omega⟩,
          by simp only [V1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega⟩
      let g1 : {x : Fin n // x ∈ (V1 : Set (Fin n))} → Fin n1 :=
        fun x => ⟨x.1.val - a.val, by
          have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2; omega⟩
      let eq1 : Fin n1 ≃ {x : Fin n // x ∈ (V1 : Set (Fin n))} :=
        { toFun := f1, invFun := g1
          left_inv := fun i => Fin.ext (by dsimp [f1, g1]; omega)
          right_inv := fun x => Subtype.ext (Fin.ext (by
            have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2; dsimp [f1, g1]; omega)) }
      let G1 : SimpleGraph (Fin n1) := (G.induce (V1 : Set (Fin n))).comap eq1
      let iso1 : G1 ≃g G.induce (V1 : Set (Fin n)) :=
        { toEquiv := eq1, map_rel_iff' := Iff.rfl }
      have hpoly1 : IsOuterplanarPolygon n1 G1 := by
        constructor
        · have hadj1 : ∀ u v : Fin n1, u.val < v.val →
              (v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n1)) → G1.Adj u v := by
            intro u v hlt hor
            rcases hor with heq | ⟨hu0, hvlast⟩
            · exact hcyc _ _ (cycleGraph_adj_of_lt hn (by dsimp [eq1, f1]; omega) (Or.inl (by dsimp [eq1, f1]; omega)))
            · have ha' : (eq1 u).1 = a := Fin.ext (by dsimp [eq1, f1]; omega)
              have hb' : (eq1 v).1 = b := Fin.ext (by dsimp [eq1, f1]; omega)
              show G.Adj (eq1 u).1 (eq1 v).1; rw [ha', hb']; exact hab_adj
          intro u v huv
          have hne : u ≠ v := (cycleGraph n1).ne_of_adj huv
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hadj1 u v hlt (cycleGraph_adj_imp_lt hn1_ge huv hlt)
          · exact G1.symm.symm _ _ (hadj1 v u hgt (cycleGraph_adj_imp_lt hn1_ge ((cycleGraph n1).symm.symm _ _ huv) hgt))
        · intro x y z w hxz hzy hyw ⟨hxy, hzw⟩
          exact hnc (eq1 x).1 (eq1 y).1 (eq1 z).1 (eq1 w).1
            (by dsimp [eq1, f1]; omega) (by dsimp [eq1, f1]; omega) (by dsimp [eq1, f1]; omega) ⟨hxy, hzw⟩
      -- Sub-polygon 2 on `n2 = n - (b.val - a.val) + 1` vertices (`3 ≤ n2 < n`)
      let n2 : ℕ := n - (b.val - a.val) + 1
      have hn2_ge : 3 ≤ n2 := by have := b.isLt; omega
      have hn2_lt : n2 < n := by omega
      have : NeZero n2 := ⟨by omega⟩
      let f2 : Fin n2 → {x : Fin n // x ∈ (V2 : Set (Fin n))} := fun i =>
        if hi : i.val ≤ a.val then
          ⟨⟨i.val, by have := a.isLt; omega⟩,
           by simp only [V2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; left; exact hi⟩
        else
          ⟨⟨b.val + (i.val - (a.val + 1)), by have := i.isLt; have := b.isLt; omega⟩,
           by simp only [V2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; right; omega⟩
      let g2 : {x : Fin n // x ∈ (V2 : Set (Fin n))} → Fin n2 := fun x =>
        if hx : x.1.val ≤ a.val then
          ⟨x.1.val, by have := b.isLt; omega⟩
        else
          ⟨a.val + 1 + (x.1.val - b.val), by
            have hx2 := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2
            have := x.1.isLt; omega⟩
      let eq2 : Fin n2 ≃ {x : Fin n // x ∈ (V2 : Set (Fin n))} :=
        { toFun := f2, invFun := g2
          left_inv := fun i => by
            dsimp [f2, g2]
            by_cases hi : i.val ≤ a.val
            · simp only [hi, ↓reduceDIte]
            · simp only [hi, ↓reduceDIte]
              have hnot : ¬(b.val + (i.val - (a.val + 1)) ≤ a.val) := by omega
              simp only [hnot, ↓reduceDIte]; ext; dsimp; omega
          right_inv := fun x => by
            have hx2 := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2
            dsimp [f2, g2]
            by_cases hx : x.1.val ≤ a.val
            · simp only [hx, ↓reduceDIte]
            · simp only [hx, ↓reduceDIte]
              have hnot : ¬(a.val + 1 + (x.1.val - b.val) ≤ a.val) := by omega
              simp only [hnot, ↓reduceDIte]; apply Subtype.ext; ext; dsimp; omega }
      have heq2_mono : ∀ u v : Fin n2, u.val < v.val → (eq2 u).1.val < (eq2 v).1.val := by
        intro u v huv
        dsimp [eq2, f2]
        split_ifs <;> dsimp <;> omega
      let G2 : SimpleGraph (Fin n2) := (G.induce (V2 : Set (Fin n))).comap eq2
      let iso2 : G2 ≃g G.induce (V2 : Set (Fin n)) :=
        { toEquiv := eq2, map_rel_iff' := Iff.rfl }
      have hpoly2 : IsOuterplanarPolygon n2 G2 := by
        constructor
        · have hadj_lt : ∀ u v : Fin n2, u.val < v.val →
              (v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n2)) → G2.Adj u v := by
            intro u v hlt hor
            rcases hor with heq | ⟨hu0, hvlast⟩
            · by_cases hua : u.val < a.val
              · have hu1 : u.val ≤ a.val := by omega
                show G.Adj (eq2 u).1 (eq2 v).1
                have hlt' : (eq2 u).1.val < (eq2 v).1.val := heq2_mono u v hlt
                exact hcyc _ _ (cycleGraph_adj_of_lt hn hlt' (Or.inl (by dsimp [eq2, f2]; simp [hu1, heq, hua])))
              · by_cases hua2 : u.val = a.val
                · have ha' : (eq2 u).1 = a := Fin.ext (by dsimp [eq2, f2]; simp [hua2])
                  have hb' : (eq2 v).1 = b := Fin.ext (by
                    have hnv : ¬(v.val ≤ a.val) := by omega
                    dsimp [eq2, f2]; simp [hnv]; omega)
                  show G.Adj (eq2 u).1 (eq2 v).1; rw [ha', hb']; exact hab_adj
                · have hnu : ¬(u.val ≤ a.val) := by omega
                  have hnv : ¬(v.val ≤ a.val) := by omega
                  show G.Adj (eq2 u).1 (eq2 v).1
                  have hlt' : (eq2 u).1.val < (eq2 v).1.val := heq2_mono u v hlt
                  exact hcyc _ _ (cycleGraph_adj_of_lt hn hlt' (Or.inl (by dsimp [eq2, f2]; simp [hnu, hnv]; omega)))
            · have h0 : (eq2 u).1.val = 0 := by dsimp [eq2, f2]; simp [hu0]
              have hlast : (eq2 v).1.val + 1 = n := by
                have hnv : ¬(v.val ≤ a.val) := by have := b.isLt; omega
                dsimp [eq2, f2]; simp [hnv]; have := b.isLt; omega
              show G.Adj (eq2 u).1 (eq2 v).1
              exact hcyc _ _ (cycleGraph_adj_of_lt hn (heq2_mono u v hlt) (Or.inr ⟨h0, hlast⟩))
          intro u v huv
          have hne : u ≠ v := (cycleGraph n2).ne_of_adj huv
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hadj_lt u v hlt (cycleGraph_adj_imp_lt hn2_ge huv hlt)
          · exact G2.symm.symm _ _ (hadj_lt v u hgt (cycleGraph_adj_imp_lt hn2_ge ((cycleGraph n2).symm.symm _ _ huv) hgt))
        · intro x y z w hxz hzy hyw ⟨hxy, hzw⟩
          exact hnc (eq2 x).1 (eq2 y).1 (eq2 z).1 (eq2 w).1
            (heq2_mono x z hxz) (heq2_mono z y hzy) (heq2_mono y w hyw) ⟨hxy, hzw⟩
      -- Apply strong induction hypothesis to `G1` and `G2`!
      have hih1 := ih n1 hn1_lt hn1_ge G1 hpoly1
      have hih2 := ih n2 hn2_lt hn2_ge G2 hpoly2
      rw [fracChromaticNumber_iso iso1] at hih1
      rw [fracChromaticNumber_iso iso2] at hih2
      rw [hcs]
      rcases le_total (fracChromaticNumber (G.induce (V1 : Set (Fin n))))
          (fracChromaticNumber (G.induce (V2 : Set (Fin n)))) with hle | hle
      · rw [max_eq_right hle]
        rcases hih2 with h2 | ⟨m, hm1, hmle, hval⟩
        · exact Or.inl h2
        · exact Or.inr ⟨m, hm1, by omega, hval⟩
      · rw [max_eq_left hle]
        rcases hih1 with h2 | ⟨m, hm1, hmle, hval⟩
        · exact Or.inl h2
        · exact Or.inr ⟨m, hm1, by omega, hval⟩
    · -- Case 2: No chords → `G = cycleGraph n`!
      have heqG : G = cycleGraph n := by
        ext u v
        constructor
        · intro hadj
          have hne : u ≠ v := G.ne_of_adj hadj
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · apply cycleGraph_adj_of_lt hn hlt
            by_contra hnot
            push Not at hnot
            exact hchord ⟨u, v, by omega, fun ⟨h1, h2⟩ => hnot.2 h1 h2, hadj⟩
          · apply (cycleGraph n).symm.symm _ _
            apply cycleGraph_adj_of_lt hn hgt
            by_contra hnot
            push Not at hnot
            exact hchord ⟨v, u, by omega, fun ⟨h1, h2⟩ => hnot.2 h1 h2, G.symm.symm _ _ hadj⟩
        · exact hcyc u v
      subst heqG
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        left
        exact evenCycle_chi_f m hm
      · have hm : 1 ≤ m := by omega
        right
        exact ⟨m, hm, le_rfl, oddCycle_chi_f m hm⟩

/-- **Linear denominator bound for every biconnected outerplanar graph** (`Proposition~\ref{outerplanar-linear}`):
for any `n ≥ 3` and any outerplanar polygon `G` on `Fin n`, `χ_f(G) = p / q` with `1 ≤ q ≤ (n - 1) / 2`. -/
theorem outerplanarPolygon_denom_linear {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : IsOuterplanarPolygon n G) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ max 1 ((n - 1) / 2) ∧ fracChromaticNumber G = (p : ℝ) / q := by
  rcases outerplanarPolygon_chi_f n hn G hG with h2 | ⟨m, hm1, hmle, hval⟩
  · exact ⟨2, 1, le_rfl, le_max_left _ _, by simp [h2]⟩
  · exact ⟨2 * m + 1, m, hm1, le_trans (by omega : m ≤ (n - 1) / 2) (le_max_right _ _), by simpa using hval⟩

/-! ### Part 4: Arbitrary convex outerplanar (non-crossing) graphs — disconnected, 1-connected, or 2-connected -/

/-- A graph `G` on `Fin n` is **convex non-crossing** (the exact combinatorial characterization
of arbitrary outerplanar graphs, whether disconnected, 1-connected, trees, or 2-connected) if
no two edges cross in cyclic order `0 < 1 < ... < n - 1`. -/
def IsConvexNonCrossing (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a.val < c.val → c.val < b.val → b.val < d.val →
    ¬ (G.Adj a b ∧ G.Adj c d)

/-- **Geometric bridge**: any graph admitting a straight-line planar embedding on the strictly
convex parabola `i ↦ (i, i^2)` in `ℝ²` is `IsConvexNonCrossing`. -/
theorem convexNonCrossing_of_parabolaEmbedding {n : ℕ} (G : SimpleGraph (Fin n))
    (hemb : PlanarEmbed.IsStraightLineEmbedding G (fun i : Fin n => ((i.val : ℝ), (i.val : ℝ) ^ 2))) :
    IsConvexNonCrossing n G := by
  intro a b c d hac hcb hbd ⟨hab, hcd⟩
  have ha : (a.val : ℝ) < (c.val : ℝ) := by exact_mod_cast hac
  have hc : (c.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hcb
  have hb : (b.val : ℝ) < (d.val : ℝ) := by exact_mod_cast hbd
  have hdisj := hemb.2.2 a b c d hab hcd
    (fun h => by have := congrArg Fin.val h; omega)
    (fun h => by have := congrArg Fin.val h; omega)
    (fun h => by have := congrArg Fin.val h; omega)
    (fun h => by have := congrArg Fin.val h; omega)
  set A : ℝ := (a.val : ℝ)
  set B : ℝ := (b.val : ℝ)
  set C : ℝ := (c.val : ℝ)
  set D : ℝ := (d.val : ℝ)
  have hden : 0 < (C - A) + (D - B) := by linarith
  have hBA : 0 < B - A := by linarith
  have hDC : 0 < D - C := by linarith
  set xstar : ℝ := (C * D - A * B) / ((C - A) + (D - B))
  set t1 : ℝ := (xstar - A) / (B - A)
  set t2 : ℝ := (xstar - C) / (D - C)
  have hCA : 0 < C - A := by linarith
  have hDA : 0 < D - A := by linarith
  have hBC : 0 < B - C := by linarith
  have hDB : 0 < D - B := by linarith
  have ht1_0 : 0 ≤ t1 := by
    apply div_nonneg _ hBA.le
    have hx : xstar - A = (C - A) * (D - A) / ((C - A) + (D - B)) := by
      dsimp [xstar]; field_simp [hden.ne']; ring
    rw [hx]; positivity
  have ht1_1 : t1 ≤ 1 := by
    rw [div_le_one hBA]
    have hx : B - xstar = (B - C) * (D - B) / ((C - A) + (D - B)) := by
      dsimp [xstar]; field_simp [hden.ne']; ring
    have hpos : 0 ≤ B - xstar := by rw [hx]; positivity
    linarith
  have ht2_0 : 0 ≤ t2 := by
    apply div_nonneg _ hDC.le
    have hx : xstar - C = (C - A) * (B - C) / ((C - A) + (D - B)) := by
      dsimp [xstar]; field_simp [hden.ne']; ring
    rw [hx]; positivity
  have ht2_1 : t2 ≤ 1 := by
    rw [div_le_one hDC]
    have hx : D - xstar = (D - A) * (D - B) / ((C - A) + (D - B)) := by
      dsimp [xstar]; field_simp [hden.ne']; ring
    have hpos : 0 ≤ D - xstar := by rw [hx]; positivity
    linarith
  have hpt : PlanarEmbed.segPoint (A, A ^ 2) (B, B ^ 2) t1 =
      PlanarEmbed.segPoint (C, C ^ 2) (D, D ^ 2) t2 := by
    apply Prod.ext
    · dsimp [PlanarEmbed.segPoint, t1, t2]
      field_simp [hBA.ne', hDC.ne']; ring
    · dsimp [PlanarEmbed.segPoint, t1, t2, xstar]
      field_simp [hBA.ne', hDC.ne', hden.ne']; ring
  have hmem1 : PlanarEmbed.segPoint (A, A ^ 2) (B, B ^ 2) t1 ∈
      PlanarEmbed.ClosedSeg (A, A ^ 2) (B, B ^ 2) := ⟨t1, ht1_0, ht1_1, rfl⟩
  have hmem2 : PlanarEmbed.segPoint (A, A ^ 2) (B, B ^ 2) t1 ∈
      PlanarEmbed.ClosedSeg (C, C ^ 2) (D, D ^ 2) := ⟨t2, ht2_0, ht2_1, hpt⟩
  exact Set.disjoint_left.1 hdisj hmem1 hmem2

/-- A graph with no edges on a nonempty type has `χ_f(G) = 1`. -/
private lemma edgeless_chi_f {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hno : ∀ u v, ¬ G.Adj u v) :
    fracChromaticNumber G = 1 := by
  apply le_antisymm
  · let wf : Finset V → ℝ := fun S => if S = univ then 1 else 0
    let f : FracColoring G :=
      { w := wf
        nonneg := fun S => by dsimp [wf]; split_ifs <;> norm_num
        indep := fun S hS => by
          exfalso; apply hS; intro u _ w _ _; exact hno u w
        cover := fun v => by
          calc (1 : ℝ) = wf univ := by simp [wf]
            _ ≤ ∑ S ∈ univ.filter (fun S : Finset V => v ∈ S), wf S :=
                Finset.single_le_sum (f := wf)
                  (fun S _ => by dsimp [wf]; split_ifs <;> norm_num) (by simp) }
    have hle := fracChromaticNumber_le f
    have hwt : f.weight = 1 := by simp [FracColoring.weight, f, wf]
    linarith
  · obtain ⟨f, hopt⟩ := exists_optimal G
    have v0 : V := Classical.arbitrary V
    have h1 := f.cover v0
    have h2 : ∑ S ∈ univ.filter (fun S : Finset V => v0 ∈ S), f.w S ≤ f.weight :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ => f.nonneg S)
    linarith

/-- A bipartite graph with at least one edge has `χ_f(G) = 2`. -/
private lemma bipartite_with_edge_chi_f {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V → Bool)
    (hproper : ∀ u v, G.Adj u v → c u ≠ c v)
    (hedge : ∃ u v, G.Adj u v) :
    fracChromaticNumber G = 2 := by
  apply le_antisymm
  · let I0 : Finset V := univ.filter (fun v => c v = false)
    let I1 : Finset V := univ.filter (fun v => c v = true)
    have hI0 : G.IsIndepSet (I0 : Set V) := by
      intro u hu v hv _ hadj
      have hcu := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      have hcv := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      exact hproper u v hadj (hcu.trans hcv.symm)
    have hI1 : G.IsIndepSet (I1 : Set V) := by
      intro u hu v hv _ hadj
      have hcu := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      have hcv := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      exact hproper u v hadj (hcu.trans hcv.symm)
    let wf : Finset V → ℝ := fun S => (if S = I0 then 1 else 0) + (if S = I1 then 1 else 0)
    let f : FracColoring G :=
      { w := wf
        nonneg := fun S => by dsimp [wf]; split_ifs <;> norm_num
        indep := fun S hS => by
          have h0 : S ≠ I0 := fun h => hS (h ▸ hI0)
          have h1 : S ≠ I1 := fun h => hS (h ▸ hI1)
          simp [wf, h0, h1]
        cover := fun v => by
          cases hcv : c v with
          | false =>
            have hv0 : v ∈ I0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcv⟩
            have hle1 : (1 : ℝ) ≤ wf I0 := by
              dsimp [wf]; simp only [↓reduceIte]; split_ifs <;> norm_num
            exact hle1.trans (Finset.single_le_sum (f := wf)
              (fun S _ => by dsimp [wf]; split_ifs <;> norm_num)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv0⟩))
          | true =>
            have hv1 : v ∈ I1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcv⟩
            have hle1 : (1 : ℝ) ≤ wf I1 := by
              dsimp [wf]; simp only [↓reduceIte]; split_ifs <;> norm_num
            exact hle1.trans (Finset.single_le_sum (f := wf)
              (fun S _ => by dsimp [wf]; split_ifs <;> norm_num)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1⟩)) }
    have hwt : f.weight = 2 := by
      unfold FracColoring.weight
      simp only [f, wf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    exact hwt ▸ fracChromaticNumber_le f
  · rcases hedge with ⟨u, v, huv⟩
    obtain ⟨f, hopt⟩ := exists_optimal G
    have hzero : ∀ S : Finset V, u ∈ S → v ∈ S → f.w S = 0 := fun S hu hv =>
      f.indep S (fun hind => hind (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) (G.ne_of_adj huv) huv)
    have hsum : (∑ S ∈ univ.filter (fun S : Finset V => u ∈ S), f.w S) +
        (∑ S ∈ univ.filter (fun S : Finset V => v ∈ S), f.w S) ≤ f.weight := by
      rw [← Finset.sum_union_inter]
      have hinter : ∑ S ∈ (univ.filter (fun S : Finset V => u ∈ S)) ∩
          (univ.filter (fun S : Finset V => v ∈ S)), f.w S = 0 :=
        Finset.sum_eq_zero fun S hS => by
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          exact hzero S hS.1 hS.2
      rw [hinter, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun S _ _ => f.nonneg S)
    have hcu := f.cover u
    have hcv := f.cover v
    linarith

/-- An actual cycle, with distinct vertices. Chords in the ambient graph are allowed. -/
def HasPolygon {V : Type*} (G : SimpleGraph V) (d : ℕ) [NeZero d] : Prop :=
  ∃ f : Fin d → V, Function.Injective f ∧
    ∀ ⦃x y⦄, (cycleGraph d).Adj x y → G.Adj (f x) (f y)

/-- **Complete outerplanar chromatic theorem**: for ANY `n ≥ 1` and ANY convex non-crossing
(outerplanar) graph `G` on `Fin n` — disconnected, 1-connected, tree, or 2-connected —
either `χ_f(G) ∈ {1, 2}` or `χ_f(G) = (2m + 1) / m` for some `1 ≤ m` with `2m + 1 ≤ n`. -/
theorem convexNonCrossing_witness :
    ∀ n : ℕ, 1 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      IsConvexNonCrossing n G →
      fracChromaticNumber G = 1 ∨ fracChromaticNumber G = 2 ∨
        ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧ fracChromaticNumber G = (2 * m + 1 : ℝ) / m ∧
          HasPolygon G (2 * m + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn G hnc
    by_cases hn3 : n < 3
    · by_cases hedge : ∃ u v : Fin n, G.Adj u v
      · right; left
        rcases hedge with ⟨u, v, huv⟩
        exact bipartite_with_edge_chi_f G (fun x => decide (x = u))
          (fun x y hxy => by
            have hx := x.isLt; have hy := y.isLt; have hu := u.isLt; have hv := v.isLt
            have hne := G.ne_of_adj hxy
            have h1 : x.val ≠ y.val := fun h => hne (Fin.ext h)
            have h2 : x.val = u.val ∨ y.val = u.val := by omega
            cases h2 with
            | inl hx' =>
              have hxe : x = u := Fin.ext hx'
              have hye : y ≠ u := fun h => hne (hxe.trans h.symm)
              simp [hxe, hye]
            | inr hy' =>
              have hye : y = u := Fin.ext hy'
              have hxe : x ≠ u := fun h => hne (h.trans hye.symm)
              simp [hxe, hye])
          ⟨u, v, huv⟩
      · left
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        exact edgeless_chi_f G (fun u v h => hedge ⟨u, v, h⟩)
    · push Not at hn3
      have : NeZero n := ⟨by omega⟩
      by_cases hchord : ∃ a b : Fin n, a.val + 1 < b.val ∧ ¬ (a.val = 0 ∧ b.val + 1 = n) ∧ G.Adj a b
      · -- Case 1: Interior edge `(a, b)` gives a `K_2` clique separator!
        rcases hchord with ⟨a, b, hab_gap, hab_not_outer, hab_adj⟩
        let V1 : Finset (Fin n) := univ.filter (fun x : Fin n => a.val ≤ x.val ∧ x.val ≤ b.val)
        let V2 : Finset (Fin n) := univ.filter (fun x : Fin n => x.val ≤ a.val ∨ b.val ≤ x.val)
        have hcov : V1 ∪ V2 = univ := by
          ext x; simp only [V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        have hno : ∀ u ∈ V1 \ V2, ∀ v ∈ V2 \ V1, ¬ G.Adj u v := by
          intro u hu v hv hadj
          simp only [V1, V2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          have hau : a.val < u.val := by omega
          have hub : u.val < b.val := by omega
          rcases hv.1 with hva | hbv
          · have hva' : v.val < a.val := by omega
            exact hnc v u a b hva' hau hub ⟨G.symm.symm _ _ hadj, hab_adj⟩
          · have hbv' : b.val < v.val := by omega
            exact hnc a b u v hau hub hbv' ⟨hab_adj, hadj⟩
        have hclique : ∀ u ∈ V1 ∩ V2, ∀ v ∈ V1 ∩ V2, u ≠ v → G.Adj u v := by
          intro u hu v hv huv
          simp only [V1, V2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          have hu' : u = a ∨ u = b := by
            rcases hu.2 with h | h <;> [left; right] <;> exact Fin.ext (by omega)
          have hv' : v = a ∨ v = b := by
            rcases hv.2 with h | h <;> [left; right] <;> exact Fin.ext (by omega)
          rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact absurd rfl huv
          · exact hab_adj
          · exact G.symm.symm _ _ hab_adj
          · exact absurd rfl huv
        have hcs := fracChromaticNumber_clique_sum V1 V2 hcov
          (fun u hu v hv hu2 hv1 => hno u (Finset.mem_sdiff.2 ⟨hu, hu2⟩) v (Finset.mem_sdiff.2 ⟨hv, hv1⟩))
          hclique
        -- Piece 1: `[a, b]` on `n1 = b - a + 1 < n` vertices
        let n1 : ℕ := b.val - a.val + 1
        have hn1_ge : 1 ≤ n1 := by omega
        have hn1_lt : n1 < n := by have := b.isLt; omega
        let f1 : Fin n1 → {x : Fin n // x ∈ (V1 : Set (Fin n))} := fun i =>
          ⟨⟨a.val + i.val, by have := i.isLt; have := b.isLt; omega⟩,
           by simp only [V1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega⟩
        let g1 : {x : Fin n // x ∈ (V1 : Set (Fin n))} → Fin n1 := fun x =>
          ⟨x.1.val - a.val, by
            have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2; omega⟩
        let eq1 : Fin n1 ≃ {x : Fin n // x ∈ (V1 : Set (Fin n))} :=
          { toFun := f1, invFun := g1
            left_inv := fun i => Fin.ext (by dsimp [f1, g1]; omega)
            right_inv := fun x => Subtype.ext (Fin.ext (by
              have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2; dsimp [f1, g1]; omega)) }
        let G1 : SimpleGraph (Fin n1) := (G.induce (V1 : Set (Fin n))).comap eq1
        let iso1 : G1 ≃g G.induce (V1 : Set (Fin n)) := { toEquiv := eq1, map_rel_iff' := Iff.rfl }
        have hnc1 : IsConvexNonCrossing n1 G1 := fun x y z w hxz hzy hyw ⟨hxy, hzw⟩ =>
          hnc (eq1 x).1 (eq1 y).1 (eq1 z).1 (eq1 w).1
            (by dsimp [eq1, f1]; omega) (by dsimp [eq1, f1]; omega) (by dsimp [eq1, f1]; omega) ⟨hxy, hzw⟩
        -- Piece 2: `[0, a] ∪ [b, n-1]` on `n2 = n - (b - a) + 1 < n` vertices
        let n2 : ℕ := n - (b.val - a.val) + 1
        have hn2_ge : 1 ≤ n2 := by have := b.isLt; omega
        have hn2_lt : n2 < n := by omega
        let f2 : Fin n2 → {x : Fin n // x ∈ (V2 : Set (Fin n))} := fun i =>
          if hi : i.val ≤ a.val then
            ⟨⟨i.val, by have := a.isLt; omega⟩,
             by simp only [V2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; left; exact hi⟩
          else
            ⟨⟨b.val + (i.val - (a.val + 1)), by have := i.isLt; have := b.isLt; omega⟩,
             by simp only [V2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; right; omega⟩
        let g2 : {x : Fin n // x ∈ (V2 : Set (Fin n))} → Fin n2 := fun x =>
          if hx : x.1.val ≤ a.val then
            ⟨x.1.val, by have := b.isLt; omega⟩
          else
            ⟨a.val + 1 + (x.1.val - b.val), by
              have hx2 := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2
              have := x.1.isLt; omega⟩
        let eq2 : Fin n2 ≃ {x : Fin n // x ∈ (V2 : Set (Fin n))} :=
          { toFun := f2, invFun := g2
            left_inv := fun i => by
              dsimp [f2, g2]
              by_cases hi : i.val ≤ a.val
              · simp only [hi, ↓reduceDIte]
              · simp only [hi, ↓reduceDIte]
                have hnot : ¬(b.val + (i.val - (a.val + 1)) ≤ a.val) := by omega
                simp only [hnot, ↓reduceDIte]; ext; dsimp; omega
            right_inv := fun x => by
              have hx2 := (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2
              dsimp [f2, g2]
              by_cases hx : x.1.val ≤ a.val
              · simp only [hx, ↓reduceDIte]
              · simp only [hx, ↓reduceDIte]
                have hnot : ¬(a.val + 1 + (x.1.val - b.val) ≤ a.val) := by omega
                simp only [hnot, ↓reduceDIte]; apply Subtype.ext; ext; dsimp; omega }
        have heq2_mono : ∀ u v : Fin n2, u.val < v.val → (eq2 u).1.val < (eq2 v).1.val := by
          intro u v huv; dsimp [eq2, f2]; split_ifs <;> dsimp <;> omega
        let G2 : SimpleGraph (Fin n2) := (G.induce (V2 : Set (Fin n))).comap eq2
        let iso2 : G2 ≃g G.induce (V2 : Set (Fin n)) := { toEquiv := eq2, map_rel_iff' := Iff.rfl }
        have hnc2 : IsConvexNonCrossing n2 G2 := fun x y z w hxz hzy hyw ⟨hxy, hzw⟩ =>
          hnc (eq2 x).1 (eq2 y).1 (eq2 z).1 (eq2 w).1
            (heq2_mono x z hxz) (heq2_mono z y hzy) (heq2_mono y w hyw) ⟨hxy, hzw⟩
        have hih1 := ih n1 hn1_lt hn1_ge G1 hnc1
        have hih2 := ih n2 hn2_lt hn2_ge G2 hnc2
        rw [fracChromaticNumber_iso iso1] at hih1
        rw [fracChromaticNumber_iso iso2] at hih2
        rw [hcs]
        rcases le_total (fracChromaticNumber (G.induce (V1 : Set (Fin n))))
            (fracChromaticNumber (G.induce (V2 : Set (Fin n)))) with hle | hle
        · rw [max_eq_right hle]
          rcases hih2 with h1 | h2 | ⟨m, hm1, hmle, hval, f, hf, hmap⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨m, hm1, by omega, hval,
              fun x => (eq2 (f x)).1,
              Subtype.val_injective.comp (eq2.injective.comp hf),fun _ _ e => hmap e⟩)
        · rw [max_eq_left hle]
          rcases hih1 with h1 | h2 | ⟨m, hm1, hmle, hval, f, hf, hmap⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨m, hm1, by omega, hval,
              fun x => (eq1 (f x)).1,
              Subtype.val_injective.comp (eq1.injective.comp hf),fun _ _ e => hmap e⟩)
      · -- Case 2: No interior chord → `G ≤ cycleGraph n`!
        have hsub : G ≤ cycleGraph n := by
          intro u v hadj
          have hne : u ≠ v := G.ne_of_adj hadj
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · apply cycleGraph_adj_of_lt hn3 hlt
            by_contra hnot; push Not at hnot
            exact hchord ⟨u, v, by omega, fun ⟨h1, h2⟩ => hnot.2 h1 h2, hadj⟩
          · apply (cycleGraph n).symm.symm _ _
            apply cycleGraph_adj_of_lt hn3 hgt
            by_contra hnot; push Not at hnot
            exact hchord ⟨v, u, by omega, fun ⟨h1, h2⟩ => hnot.2 h1 h2, G.symm.symm _ _ hadj⟩
        by_cases heqC : G = cycleGraph n
        · subst heqC
          rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
          · right; left; exact evenCycle_chi_f m (by omega)
          · right; right; exact ⟨m, by omega, le_rfl, by simpa using oddCycle_chi_f m (by omega),
              id, Function.injective_id, fun _ _ h => h⟩
        · -- Proper subgraph of `cycleGraph n`: missing at least one outer edge `(k, k + 1 mod n)`!
          by_cases hedge : ∃ u v : Fin n, G.Adj u v
          · right; left
            -- Find a missing edge `k : Fin n` with `¬ G.Adj k (k + 1)`
            have hmiss : ∃ k : Fin n, ¬ G.Adj k ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
              by_contra hall; push Not at hall
              apply heqC; apply le_antisymm hsub
              intro u v huv
              have hne : u ≠ v := (cycleGraph n).ne_of_adj huv
              rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
              · rcases cycleGraph_adj_imp_lt hn3 huv hlt with h1 | ⟨h0, hlast⟩
                · have hv : v = ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                    Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rw [hv]; exact hall u
                · have hu : u = ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                    Fin.ext (by dsimp; have : v.val + 1 = n := hlast; rw [this, Nat.mod_self]; exact h0)
                  exact G.symm.symm _ _ (hu ▸ hall v)
              · rcases cycleGraph_adj_imp_lt hn3 ((cycleGraph n).symm.symm _ _ huv) hgt with h1 | ⟨h0, hlast⟩
                · have hu : u = ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                    Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  exact G.symm.symm _ _ (hu ▸ hall v)
                · have hv : v = ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                    Fin.ext (by dsimp; have : u.val + 1 = n := hlast; rw [this, Nat.mod_self]; exact h0)
                  rw [hv]; exact hall u
            rcases hmiss with ⟨k, hk⟩
            -- Rotate cyclic order so the missing edge is `(n - 1, 0)`; then every edge has `|pos u - pos v| = 1`!
            let pos : Fin n → ℕ := fun x => (x.val + n - (k.val + 1)) % n
            refine bipartite_with_edge_chi_f G (fun x => decide (pos x % 2 = 0)) (fun u v huv => ?_) hedge
            have hcuv := hsub huv
            have hne : u ≠ v := G.ne_of_adj huv
            have hstep : pos v = pos u + 1 ∨ pos u = pos v + 1 := by
              -- Any edge of `cycleGraph n` other than `(k, k+1 mod n)` has consecutive `pos`!
              have hstep_lt : ∀ x y : Fin n, G.Adj x y → x.val < y.val →
                  pos y = pos x + 1 ∨ pos x = pos y + 1 := by
                intro x y hxy hlt
                rcases cycleGraph_adj_imp_lt hn3 (hsub hxy) hlt with h1 | ⟨h0, hlast⟩
                · have hxk : x ≠ k := fun h => by
                    subst h
                    have hy : y = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                      Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                    exact hk (hy ▸ hxy)
                  have hxk' : x.val ≠ k.val := fun h => hxk (Fin.ext h)
                  dsimp [pos]
                  by_cases hxklt : x.val < k.val
                  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; left; omega
                  · have hxgt : k.val < x.val := by omega
                    have hy1 : x.val + 1 + n - (k.val + 1) = (x.val + 1 - (k.val + 1)) + n := by omega
                    have hx1 : x.val + n - (k.val + 1) = (x.val - (k.val + 1)) + n := by omega
                    rw [h1, hy1, hx1, Nat.add_mod_right, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    left; omega
                · have hyk : y ≠ k := fun h => by
                    subst h
                    have hx : x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                      Fin.ext (by dsimp; rw [hlast, Nat.mod_self]; exact h0)
                    exact hk (hx ▸ G.symm.symm _ _ hxy)
                  have hyk' : y.val ≠ k.val := fun h => hyk (Fin.ext h)
                  have hklt : k.val + 1 < n := by have := k.isLt; omega
                  dsimp [pos]
                  rw [h0]
                  have hx1 : 0 + n - (k.val + 1) = n - (k.val + 1) := by omega
                  have hy1 : y.val + n - (k.val + 1) = (n - 1 - (k.val + 1)) + n := by omega
                  rw [hx1, hy1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  right; omega
              rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
              · exact hstep_lt u v huv hlt
              · exact (hstep_lt v u (G.symm.symm _ _ huv) hgt).symm
            intro hcol
            have hmod : (pos u % 2 = 0) ↔ (pos v % 2 = 0) := by simpa using hcol
            omega
          · left
            have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
            exact edgeless_chi_f G (fun u v h => hedge ⟨u, v, h⟩)

theorem convexNonCrossing_chi_f :
    ∀ n : ℕ, 1 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      IsConvexNonCrossing n G →
      fracChromaticNumber G = 1 ∨ fracChromaticNumber G = 2 ∨
        ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧ fracChromaticNumber G = (2 * m + 1 : ℝ) / m := by
  intro n hn G hnc
  rcases convexNonCrossing_witness n hn G hnc with h | h | ⟨m,hm,hle,he,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨m,hm,hle,he⟩)

/-- **Complete linear denominator bound for EVERY outerplanar (convex non-crossing) graph**
(`Proposition~\ref{outerplanar-linear}`, with no biconnectedness or outer-cycle assumption):
for any `n ≥ 1` and any convex non-crossing graph `G` on `Fin n`, `χ_f(G) = p / q` with
`1 ≤ q ≤ max 1 ((n - 1) / 2)`. -/
theorem convexNonCrossing_denom_linear {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : IsConvexNonCrossing n G) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ max 1 ((n - 1) / 2) ∧ fracChromaticNumber G = (p : ℝ) / q := by
  rcases convexNonCrossing_chi_f n hn G hG with h1 | h2 | ⟨m, hm1, hmle, hval⟩
  · exact ⟨1, 1, le_rfl, le_max_left _ _, by simp [h1]⟩
  · exact ⟨2, 1, le_rfl, le_max_left _ _, by simp [h2]⟩
  · exact ⟨2 * m + 1, m, hm1, le_trans (by omega : m ≤ (n - 1) / 2) (le_max_right _ _), by simpa using hval⟩

end CliqueSumOuterplanar

end FracDenom
