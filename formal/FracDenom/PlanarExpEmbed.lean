/-
End-to-end infinite-family `ℝ²` straight-line planarity + exponential veto denominator bound
for `Proposition~\ref{planar-exp}` (`PlanarExpEmbed.lean`).

Assembles the 13 kernel-certified planar two-rail tiles (`PlanarExpTilesA`, `PlanarExpTilesB`)
via `PlanarTileGrid.TileGrid.isPlanar` into an explicit planar graph `planarExpGraph k` on
`O(k)` vertices (`≤ 350 * (k + 1)`) for EVERY `k ≥ 1`, proving:
1. `planarExpGraphPlus_isPlanar`: `PlanarEmbed.IsPlanar (planarExpGraph k ⊔ edge vetoU vetoV)`
   — genuine injective straight-line embedding in `ℝ²` WITH the veto edge included!
2. `planarExpGraph_card_le`: `Fintype.card (ExpVert k) ≤ 350 * (k + 1)`.
3. `planarExpGraph_chi_eq_three` and `planarExpGraph_integral`: `χ_f(planarExpGraph k) = 3`
   with an explicit scale-`2^k` integral optimal coloring of event count `1`.
4. `planarExpGraph_compulsory`: every weight-3 fractional coloring of `planarExpGraph k`
   places event mass at least `1 / 2 ^ k` on `{vetoU}` and `{vetoV}`.
5. `planarExpGraph_veto_denom`: adding the single planar veto edge gives
   `3 < χ_f(planarExpGraph k ⊔ edge vetoU vetoV) ≤ 3 + 1 / 2 ^ k`, so every denominator `q`
   satisfies `2 ^ k ≤ q`.
-/
import FracDenom.PlanarExp
import FracDenom.PlanarTileGrid
import FracDenom.PlanarExpTilesA
import FracDenom.PlanarExpTilesB

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarExpEmbed

open PlanarExp PlanarExpTiles PlanarTileGrid PlanarEmbed

/-! ### Part 1: Vertical reflection preserves straight-line embeddings & graph-level `prop_edge` sync -/

/-- Reflecting `y ↦ 1000 - y` preserves `IsStraightLineEmbedding`. -/
lemma reflectY_embed {n : ℕ} {G : SimpleGraph (Fin n)} {coords : Fin n → ℤ × ℤ}
    (h : IsStraightLineEmbedding G (fun v => intToReal (coords v))) :
    IsStraightLineEmbedding G (fun v => intToReal ((coords v).1, 1000 - (coords v).2)) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 1000 - p.2)
  have hφ_inj : Function.Injective φ := fun a b hab => by
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
    dsimp [φ] at h1 h2; exact Prod.ext h1 (by linarith)
  have hφ_pt : ∀ v : Fin n, intToReal ((coords v).1, 1000 - (coords v).2) = φ (intToReal (coords v)) := by
    intro v; unfold intToReal; dsimp [φ]; ext <;> [rfl; (push_cast; ring)]
  have hφ_seg : ∀ a b t, segPoint (φ a) (φ b) t = φ (segPoint a b t) := by
    intro a b t; unfold segPoint; dsimp [φ]; ext <;> ring
  have hφ_mem : ∀ a b q, φ q ∈ ClosedSeg (φ a) (φ b) ↔ q ∈ ClosedSeg a b := by
    intro a b q
    constructor
    · rintro ⟨t, ht0, ht1, hq⟩
      rw [hφ_seg] at hq; exact ⟨t, ht0, ht1, hφ_inj hq⟩
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨t, ht0, ht1, (hφ_seg a b t).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv; dsimp only at huv; rw [hφ_pt, hφ_pt] at huv; exact h.1 (hφ_inj huv)
  · intro u v w huv hwu hwv
    dsimp only; rw [hφ_pt, hφ_pt, hφ_pt, hφ_mem]
    exact h.2.1 u v w huv hwu hwv
  · intro u v x y huv hxy hux huy hvx hvy
    dsimp only; rw [hφ_pt, hφ_pt, hφ_pt, hφ_pt, Set.disjoint_left]
    intro p hp1 hp2
    let q : ℝ × ℝ := φ p
    have hqp : φ q = p := by dsimp [q, φ]; ext <;> ring
    rw [← hqp, hφ_mem] at hp1 hp2
    exact Set.disjoint_left.1 (h.2.2 u v x y huv hxy hux huy hvx hvy) hp1 hp2

/-- Helper: in any weight-3 fractional coloring of `G`, every triangle `t : Fin 3 → V` has exact
coverage `1` on each vertex and every supported independent set hits `t` in a unique index. -/
private lemma tri_exact_cover {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {f : FracColoring G} (hw : f.weight = 3) {t : Fin 3 → V}
    (ht : ∀ a b : Fin 3, a ≠ b → G.Adj (t a) (t b)) :
    (∀ r : Fin 3, ∑ I ∈ univ.filter (fun I : Finset V => t r ∈ I), f.w I = 1) ∧
    (∀ I : Finset V, f.w I ≠ 0 → ∃! r : Fin 3, t r ∈ I) := by
  have hcard_le : ∀ I : Finset V, f.w I ≠ 0 →
      (univ.filter (fun r : Fin 3 => t r ∈ I)).card ≤ 1 := by
    intro I hI
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 hb).2
    have hind : G.IsIndepSet (I : Set V) := by
      by_contra hn; exact hI (f.indep I hn)
    exact hind (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2) (G.ne_of_adj (ht a b hne)) (ht a b hne)
  have hsum_eq : ∑ r : Fin 3, ∑ I ∈ univ.filter (fun I : Finset V => t r ∈ I), f.w I =
      ∑ I : Finset V, f.w I * ((univ.filter (fun r : Fin 3 => t r ∈ I)).card : ℝ) := by
    trans (∑ r : Fin 3, ∑ I : Finset V, if t r ∈ I then f.w I else 0)
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_filter _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hge3 : (3 : ℝ) ≤ ∑ r : Fin 3, ∑ I ∈ univ.filter (fun I : Finset V => t r ∈ I), f.w I := by
    calc (3 : ℝ) = ∑ _r : Fin 3, (1 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum fun r _ => f.cover (t r)
  have hle3 : ∑ I : Finset V, f.w I * ((univ.filter (fun r : Fin 3 => t r ∈ I)).card : ℝ) ≤ 3 := by
    calc _ ≤ ∑ I : Finset V, f.w I * 1 := by
          refine Finset.sum_le_sum fun I _ => ?_
          by_cases h0 : f.w I = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le I h0) (f.nonneg I)
      _ = f.weight := by simp [FracColoring.weight]
      _ = 3 := hw
  have heq3 : ∑ r : Fin 3, ∑ I ∈ univ.filter (fun I : Finset V => t r ∈ I), f.w I = 3 :=
    le_antisymm (hsum_eq ▸ hle3) hge3
  constructor
  · intro r
    by_contra hne
    have hgt : 1 < ∑ I ∈ univ.filter (fun I : Finset V => t r ∈ I), f.w I :=
      lt_of_le_of_ne (f.cover (t r)) (Ne.symm hne)
    have hstrict : (3 : ℝ) < ∑ x : Fin 3, ∑ I ∈ univ.filter (fun I : Finset V => t x ∈ I), f.w I := by
      calc (3 : ℝ) = ∑ _x : Fin 3, (1 : ℝ) := by norm_num
        _ < _ := Finset.sum_lt_sum (fun x _ => f.cover (t x)) ⟨r, Finset.mem_univ r, hgt⟩
    linarith
  · intro I hI
    have hcard_eq : (univ.filter (fun r : Fin 3 => t r ∈ I)).card = 1 := by
      by_contra hne
      have h0 : (univ.filter (fun r : Fin 3 => t r ∈ I)).card = 0 := by
        have := hcard_le I hI; omega
      have hpos : 0 < f.w I := lt_of_le_of_ne (f.nonneg I) (Ne.symm hI)
      have hstrict : ∑ J : Finset V, f.w J * ((univ.filter (fun r : Fin 3 => t r ∈ J)).card : ℝ) <
          ∑ J : Finset V, f.w J * 1 := by
        refine Finset.sum_lt_sum (fun J _ => ?_) ⟨I, Finset.mem_univ I, ?_⟩
        · by_cases hJ : f.w J = 0
          · simp [hJ]
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le J hJ) (f.nonneg J)
        · rw [h0]; simp; linarith
      have : ∑ J : Finset V, f.w J * 1 = 3 := by simpa [FracColoring.weight] using hw
      linarith
    rcases Finset.card_eq_one.1 hcard_eq with ⟨r, hr⟩
    have hmemr : r ∈ univ.filter (fun r : Fin 3 => t r ∈ I) := hr ▸ Finset.mem_singleton_self r
    refine ⟨r, (Finset.mem_filter.1 hmemr).2, fun r' hr' => ?_⟩
    have hm : r' ∈ ({r} : Finset (Fin 3)) := hr ▸ Finset.mem_filter.2 ⟨Finset.mem_univ r', hr'⟩
    exact Finset.mem_singleton.1 hm

/-- **Graph-level `prop_edge` synchronization**: on ANY graph `G` and ANY weight-3 fractional
coloring `f`, if two triangles `s, d : Fin 3 → V` are linked by the three `prop_edge` edges
`(d k, s i)`, `(d k, s j)`, `(d i, s j)` for distinct `i, j, k : Fin 3`, then `d r ∈ I ↔ s r ∈ I`
for every `I ∈ supp(f)` and every `r : Fin 3`! -/
theorem propEdge_sync_graph {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {f : FracColoring G} (hw : f.weight = 3)
    {s d : Fin 3 → V}
    (hs : ∀ a b : Fin 3, a ≠ b → G.Adj (s a) (s b))
    (hd : ∀ a b : Fin 3, a ≠ b → G.Adj (d a) (d b))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he1 : G.Adj (d k) (s i)) (he2 : G.Adj (d k) (s j)) (he3 : G.Adj (d i) (s j)) :
    ∀ I : Finset V, f.w I ≠ 0 → ∀ r : Fin 3, d r ∈ I ↔ s r ∈ I := by
  obtain ⟨hs_cov, hs_uniq⟩ := tri_exact_cover hw hs
  obtain ⟨hd_cov, hd_uniq⟩ := tri_exact_cover hw hd
  have hfin3 : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by
    intro r
    have hcard : ({i, j, k} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]; simp [hij, hik]
    have : r ∈ ({i, j, k} : Finset (Fin 3)) :=
      (Finset.eq_univ_of_card _ (by rw [hcard]; rfl)) ▸ Finset.mem_univ r
    simpa using this
  have hind : ∀ I : Finset V, f.w I ≠ 0 → G.IsIndepSet (I : Set V) := fun I hI => by
    by_contra hn; exact hI (f.indep I hn)
  -- Helper: if `A → B` on support and both have coverage 1, then `A ↔ B` on support!
  have iff_of_imp : ∀ (a b : V),
      (∑ I ∈ univ.filter (fun I : Finset V => a ∈ I), f.w I = 1) →
      (∑ I ∈ univ.filter (fun I : Finset V => b ∈ I), f.w I = 1) →
      (∀ I : Finset V, f.w I ≠ 0 → a ∈ I → b ∈ I) →
      (∀ I : Finset V, f.w I ≠ 0 → (b ∈ I ↔ a ∈ I)) := by
    intro a b ha hb himp I hI
    refine ⟨fun hbi => ?_, himp I hI⟩
    by_contra hai
    have hsub : ∑ J ∈ univ.filter (fun J : Finset V => a ∈ J), f.w J ≤
        ∑ J ∈ (univ.filter (fun J : Finset V => b ∈ J)).erase I, f.w J := by
      have h1 : ∑ J ∈ univ.filter (fun J : Finset V => a ∈ J), f.w J =
          ∑ J ∈ univ.filter (fun J : Finset V => a ∈ J ∧ f.w J ≠ 0), f.w J := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun J _ => ?_; by_cases h0 : f.w J = 0 <;> simp [h0]
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => f.nonneg J)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      exact Finset.mem_erase.2 ⟨fun heq => hai (heq ▸ hJ.1),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, himp J hJ.2 hJ.1⟩⟩
    have hsp := Finset.add_sum_erase (univ.filter (fun J : Finset V => b ∈ J)) f.w
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbi⟩)
    have hpos : 0 < f.w I := lt_of_le_of_ne (f.nonneg I) (Ne.symm hI)
    linarith
  -- Step 1: `s j ∈ I → d j ∈ I`, hence `d j ∈ I ↔ s j ∈ I`
  have hj_imp : ∀ I : Finset V, f.w I ≠ 0 → s j ∈ I → d j ∈ I := by
    intro I hI hsj
    obtain ⟨r, hdr, _⟩ := hd_uniq I hI
    rcases hfin3 r with hr | hr | hr
    · rw [hr] at hdr; exfalso; exact hind I hI (Finset.mem_coe.2 hdr) (Finset.mem_coe.2 hsj) (G.ne_of_adj he3) he3
    · rw [hr] at hdr; exact hdr
    · rw [hr] at hdr; exfalso; exact hind I hI (Finset.mem_coe.2 hdr) (Finset.mem_coe.2 hsj) (G.ne_of_adj he2) he2
  have hj_iff := iff_of_imp (s j) (d j) (hs_cov j) (hd_cov j) hj_imp
  -- Step 2: `s i ∈ I → d i ∈ I`, hence `d i ∈ I ↔ s i ∈ I`
  have hi_imp : ∀ I : Finset V, f.w I ≠ 0 → s i ∈ I → d i ∈ I := by
    intro I hI hsi
    obtain ⟨r, hdr, _⟩ := hd_uniq I hI
    rcases hfin3 r with hr | hr | hr
    · rw [hr] at hdr; exact hdr
    · rw [hr] at hdr; exfalso
      have hsj : s j ∈ I := (hj_iff I hI).1 hdr
      exact hind I hI (Finset.mem_coe.2 hsi) (Finset.mem_coe.2 hsj) (G.ne_of_adj (hs i j hij)) (hs i j hij)
    · rw [hr] at hdr; exfalso; exact hind I hI (Finset.mem_coe.2 hdr) (Finset.mem_coe.2 hsi) (G.ne_of_adj he1) he1
  have hi_iff := iff_of_imp (s i) (d i) (hs_cov i) (hd_cov i) hi_imp
  -- Step 3: conclude for all `r : Fin 3`
  intro I hI r
  rcases hfin3 r with hr | hr | hr
  · rw [hr]; exact hi_iff I hI
  · rw [hr]; exact hj_iff I hI
  · rw [hr]
    obtain ⟨rs, hrs, hsu⟩ := hs_uniq I hI
    obtain ⟨rd, hrd, hdu⟩ := hd_uniq I hI
    constructor
    · intro hdk
      have h1 : rd = k := (hdu k hdk).symm
      rcases hfin3 rs with hrs' | hrs' | hrs'
      · rw [hrs'] at hrs; exact absurd (hdu i ((hi_iff I hI).2 hrs)) (by rw [h1]; exact hik)
      · rw [hrs'] at hrs; exact absurd (hdu j ((hj_iff I hI).2 hrs)) (by rw [h1]; exact hjk)
      · rw [hrs'] at hrs; exact hrs
    · intro hsk
      have h1 : rs = k := (hsu k hsk).symm
      rcases hfin3 rd with hrd' | hrd' | hrd'
      · rw [hrd'] at hrd; exact absurd (hsu i ((hi_iff I hI).1 hrd)) (by rw [h1]; exact hik)
      · rw [hrd'] at hrd; exact absurd (hsu j ((hj_iff I hI).1 hrd)) (by rw [h1]; exact hjk)
      · rw [hrd'] at hrd; exact hrd

/-! ### Part 2: Unified tile catalogue (the 13 kernel-certified planar tiles) -/

inductive TileKind
  | topStart | botStart | topRail | topU0Veto | topUFork | topW2E0 | topS2E0
  | topW1S0 | topW1E0 | topSel | topW0S1 | topS1E1 | topEndPin
  deriving DecidableEq

def tileCard : TileKind → ℕ
  | .topStart  => 18
  | .botStart  => 21
  | .topRail   => 18
  | .topU0Veto => 33
  | .topUFork  => 33
  | .topW2E0   => 27
  | .topS2E0   => 27
  | .topW1S0   => 30
  | .topW1E0   => 30
  | .topSel    => 21
  | .topW0S1   => 27
  | .topS1E1   => 30
  | .topEndPin => 27

def tileCoordsRaw : (t : TileKind) → Fin (tileCard t) → ℤ × ℤ
  | .topStart  => topStartCoords
  | .botStart  => botStartCoords
  | .topRail   => topRailCoords
  | .topU0Veto => topU0VetoCoords
  | .topUFork  => topUForkCoords
  | .topW2E0   => topW2E0Coords
  | .topS2E0   => topS2E0Coords
  | .topW1S0   => topW1S0Coords
  | .topW1E0   => topW1E0Coords
  | .topSel    => topSelCoords
  | .topW0S1   => topW0S1Coords
  | .topS1E1   => topS1E1Coords
  | .topEndPin => topEndPinCoords

def tileGraph : (t : TileKind) → SimpleGraph (Fin (tileCard t))
  | .topStart  => topStartGraph
  | .botStart  => botStartGraph
  | .topRail   => topRailGraph
  | .topU0Veto => topU0VetoGraph
  | .topUFork  => topUForkGraph
  | .topW2E0   => topW2E0Graph
  | .topS2E0   => topS2E0Graph
  | .topW1S0   => topW1S0Graph
  | .topW1E0   => topW1E0Graph
  | .topSel    => topSelGraph
  | .topW0S1   => topW0S1Graph
  | .topS1E1   => topS1E1Graph
  | .topEndPin => topEndPinGraph

def tileEdges : (t : TileKind) → List (Fin (tileCard t) × Fin (tileCard t))
  | .topStart  => topStartEdges
  | .botStart  => botStartEdges
  | .topRail   => topRailEdges
  | .topU0Veto => topU0VetoEdges
  | .topUFork  => topUForkEdges
  | .topW2E0   => topW2E0Edges
  | .topS2E0   => topS2E0Edges
  | .topW1S0   => topW1S0Edges
  | .topW1E0   => topW1E0Edges
  | .topSel    => topSelEdges
  | .topW0S1   => topW0S1Edges
  | .topS1E1   => topS1E1Edges
  | .topEndPin => topEndPinEdges

def tileAdjBool (t : TileKind) (u v : Fin (tileCard t)) : Bool :=
  (u != v) && ((tileEdges t).elem (u, v) || (tileEdges t).elem (v, u))

lemma tileAdjBool_iff (t : TileKind) (u v : Fin (tileCard t)) :
    tileAdjBool t u v = true ↔ (tileGraph t).Adj u v := by
  unfold tileAdjBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.elem_eq_mem, decide_eq_true_eq]
  cases t <;> rfl

instance (t : TileKind) : DecidableRel (tileGraph t).Adj := fun u v =>
  decidable_of_iff (tileAdjBool t u v = true) (tileAdjBool_iff t u v)

def tileProj : (t : TileKind) → Fin (tileCard t) → Bool × Fin 3
  | .topStart  => topStartProj
  | .botStart  => botStartProj
  | .topRail   => topRailProj
  | .topU0Veto => topU0VetoProj
  | .topUFork  => topUForkProj
  | .topW2E0   => topW2E0Proj
  | .topS2E0   => topS2E0Proj
  | .topW1S0   => topW1S0Proj
  | .topW1E0   => topW1E0Proj
  | .topSel    => topSelProj
  | .topW0S1   => topW0S1Proj
  | .topS1E1   => topS1E1Proj
  | .topEndPin => topEndPinProj

lemma tile_embed (t : TileKind) :
    IsStraightLineEmbedding (tileGraph t) (fun v => intToReal (tileCoordsRaw t v)) := by
  cases t
  · exact topStart_embed
  · exact botStart_embed
  · exact topRail_embed
  · exact topU0Veto_embed
  · exact topUFork_embed
  · exact topW2E0_embed
  · exact topS2E0_embed
  · exact topW1S0_embed
  · exact topW1E0_embed
  · exact topSel_embed
  · exact topW0S1_embed
  · exact topS1E1_embed
  · exact topEndPin_embed

lemma tile_box (t : TileKind) (v : Fin (tileCard t)) :
    100 ≤ (tileCoordsRaw t v).1 ∧ (tileCoordsRaw t v).1 ≤ 900 ∧
    100 ≤ (tileCoordsRaw t v).2 ∧ (tileCoordsRaw t v).2 ≤ 900 := by
  cases t
  · exact topStart_box v
  · exact botStart_box v
  · exact topRail_box v
  · exact topU0Veto_box v
  · exact topUFork_box v
  · exact topW2E0_box v
  · exact topS2E0_box v
  · exact topW1S0_box v
  · exact topW1E0_box v
  · exact topSel_box v
  · exact topW0S1_box v
  · exact topS1E1_box v
  · exact topEndPin_box v

/-- Standard East rail ports `(E0, R1_1, E2)` present in EVERY tile. -/
def tileE0 : (t : TileKind) → Fin (tileCard t)
  | .topStart  => topStart_E0
  | .botStart  => botStart_E0
  | .topRail   => topRail_E0
  | .topU0Veto => topU0Veto_E0
  | .topUFork  => topUFork_E0
  | .topW2E0   => topW2E0_E0
  | .topS2E0   => topS2E0_E0
  | .topW1S0   => topW1S0_E0
  | .topW1E0   => topW1E0_E0
  | .topSel    => topSel_E0
  | .topW0S1   => topW0S1_E0
  | .topS1E1   => topS1E1_E0
  | .topEndPin => topEndPin_E0

def tileE1 : (t : TileKind) → Fin (tileCard t)
  | .topStart  => topStart_R11
  | .botStart  => botStart_R11
  | .topRail   => topRail_R11
  | .topU0Veto => topU0Veto_R11
  | .topUFork  => topUFork_R11
  | .topW2E0   => topW2E0_R11
  | .topS2E0   => topS2E0_R11
  | .topW1S0   => topW1S0_R11
  | .topW1E0   => topW1E0_R11
  | .topSel    => topSel_R11
  | .topW0S1   => topW0S1_R11
  | .topS1E1   => topS1E1_R11
  | .topEndPin => topEndPin_R11

def tileE2 : (t : TileKind) → Fin (tileCard t)
  | .topStart  => topStart_E2
  | .botStart  => botStart_E2
  | .topRail   => topRail_E2
  | .topU0Veto => topU0Veto_E2
  | .topUFork  => topUFork_E2
  | .topW2E0   => topW2E0_E2
  | .topS2E0   => topS2E0_E2
  | .topW1S0   => topW1S0_E2
  | .topW1E0   => topW1E0_E2
  | .topSel    => topSel_E2
  | .topW0S1   => topW0S1_E2
  | .topS1E1   => topS1E1_E2
  | .topEndPin => topEndPin_E2

/-- Standard West rail ports `(W0, W1, R0_0)` present in every non-start tile (defaults to `0` on start tiles). -/
def tileW0 : (t : TileKind) → Fin (tileCard t)
  | .topStart  => ⟨0, by decide⟩
  | .botStart  => ⟨0, by decide⟩
  | .topRail   => topRail_W0
  | .topU0Veto => topU0Veto_W0
  | .topUFork  => topUFork_W0
  | .topW2E0   => topW2E0_W0
  | .topS2E0   => topS2E0_W0
  | .topW1S0   => topW1S0_W0
  | .topW1E0   => topW1E0_W0
  | .topSel    => topSel_W0
  | .topW0S1   => topW0S1_W0
  | .topS1E1   => topS1E1_W0
  | .topEndPin => topEndPin_W0

def tileW1 : (t : TileKind) → Fin (tileCard t)
  | .topStart  => ⟨0, by decide⟩
  | .botStart  => ⟨0, by decide⟩
  | .topRail   => topRail_W1
  | .topU0Veto => topU0Veto_W1
  | .topUFork  => topUFork_W1
  | .topW2E0   => topW2E0_W1
  | .topS2E0   => topS2E0_W1
  | .topW1S0   => topW1S0_W1
  | .topW1E0   => topW1E0_W1
  | .topSel    => topSel_W1
  | .topW0S1   => topW0S1_W1
  | .topS1E1   => topS1E1_W1
  | .topEndPin => topEndPin_W1

def tileW2 : (t : TileKind) → Fin (tileCard t)
  | .topStart  => ⟨0, by decide⟩
  | .botStart  => ⟨0, by decide⟩
  | .topRail   => topRail_R00
  | .topU0Veto => topU0Veto_R00
  | .topUFork  => topUFork_R00
  | .topW2E0   => topW2E0_R00
  | .topS2E0   => topS2E0_R00
  | .topW1S0   => topW1S0_R00
  | .topW1E0   => topW1E0_R00
  | .topSel    => topSel_R00
  | .topW0S1   => topW0S1_R00
  | .topS1E1   => topS1E1_R00
  | .topEndPin => topEndPin_R00

/-- Anchor triangles `R0` (West) and `R1` (East) of every tile. -/
def tileR0 : (t : TileKind) → Fin 3 → Fin (tileCard t)
  | .topStart  => topStart_R0
  | .botStart  => botStart_R0
  | .topRail   => topRail_R0
  | .topU0Veto => topU0Veto_R0
  | .topUFork  => topUFork_R0
  | .topW2E0   => topW2E0_R0
  | .topS2E0   => topS2E0_R0
  | .topW1S0   => topW1S0_R0
  | .topW1E0   => topW1E0_R0
  | .topSel    => topSel_R0
  | .topW0S1   => topW0S1_R0
  | .topS1E1   => topS1E1_R0
  | .topEndPin => topEndPin_R0

def tileR1 : (t : TileKind) → Fin 3 → Fin (tileCard t)
  | .topStart  => topStart_R1
  | .botStart  => botStart_R1
  | .topRail   => topRail_R1
  | .topU0Veto => topU0Veto_R1
  | .topUFork  => topUFork_R1
  | .topW2E0   => topW2E0_R1
  | .topS2E0   => topS2E0_R1
  | .topW1S0   => topW1S0_R1
  | .topW1E0   => topW1E0_R1
  | .topSel    => topSel_R1
  | .topW0S1   => topW0S1_R1
  | .topS1E1   => topS1E1_R1
  | .topEndPin => topEndPin_R1

/-! ### Part 3: Cell layout of `planarExpGrid k` (`k ≥ 1`) -/

/-- The `2 × (5k + 2)` cells of `planarExpGrid k`: `(col, isTop)`. -/
abbrev ExpCell (k : ℕ) := Fin (5 * k + 2) × Bool

/-- Tile kind assigned to cell `(col, isTop)`. -/
def expKind (k : ℕ) (c : ExpCell k) : TileKind :=
  if c.1.val = 0 then
    if c.2 then .topStart else .botStart
  else if c.1.val = 5 * k + 1 then
    if c.2 then .topEndPin else .topRail
  else
    let r := (c.1.val - 1) % 5
    if c.2 then
      if r = 0 then (if c.1.val = 1 then .topU0Veto else .topUFork)
      else if r = 1 then .topW2E0
      else if r = 2 then .topW1S0
      else if r = 3 then .topS1E1
      else .topW2E0
    else
      if r = 0 then .topS2E0
      else if r = 1 then .topW1E0
      else if r = 2 then .topSel
      else if r = 3 then .topW0S1
      else .topRail

/-- Vertex type of `planarExpGraph k`: `(c, v)` with `v : Fin (tileCard (expKind k c))`. -/
abbrev ExpVert (k : ℕ) := Σ c : ExpCell k, Fin (tileCard (expKind k c))

/-- Local coordinate of vertex `v` inside cell `c` (reflected `y ↦ 1000 - y` on bottom non-start cells). -/
def expLoc (k : ℕ) (c : ExpCell k) (v : Fin (tileCard (expKind k c))) : ℤ × ℤ :=
  let p := tileCoordsRaw (expKind k c) v
  if c.2 || c.1.val = 0 then p else (p.1, 1000 - p.2)

/-- Integer grid position `(col, 1 or 0)` of cell `c`. -/
def expCellPos (k : ℕ) (c : ExpCell k) : ℤ × ℤ :=
  ((c.1.val : ℤ), if c.2 then 1 else 0)

/-- Optional East wire port (at `y = 350` on Top, `y = 650` on Bot) for inter-cell wire bridges. -/
def tileWireEast? : (t : TileKind) → Option (Fin (tileCard t))
  | .topU0Veto => some topU0Veto_XE
  | .topUFork  => some topUFork_XE
  | .topW2E0   => some topW2E0_X0
  | .topS2E0   => some topS2E0_X0
  | .topW1E0   => some topW1E0_X0
  | .topSel    => some topSel_S2
  | .topS1E1   => some topS1E1_XE
  | _          => none

/-- Optional West wire port (at `y = 350` on Top, `y = 650` on Bot) for inter-cell wire bridges. -/
def tileWireWest? : (t : TileKind) → Option (Fin (tileCard t))
  | .topUFork  => some topUFork_X1
  | .topW2E0   => some topW2E0_X2
  | .topW1S0   => some topW1S0_X1
  | .topW1E0   => some topW1E0_X1
  | .topSel    => some topSel_S1
  | .topW0S1   => some topW0S1_X0
  | .topEndPin => some topEndPin_X1
  | _          => none

/-- Optional South/North wire port (at `(500, 100)` on Top, `(500, 900)` on Bot). -/
def tileWireVert? : (t : TileKind) → Option (Fin (tileCard t))
  | .topU0Veto => some topU0Veto_XS
  | .topUFork  => some topUFork_XS
  | .topS2E0   => some topS2E0_X2
  | .topW1S0   => some topW1S0_X0
  | .topSel    => some topSel_S0
  | .topW0S1   => some topW0S1_X1
  | .topS1E1   => some topS1E1_X1
  | _          => none

/-- Directed horizontal bridges between `(col, b)` and `(col + 1, b)`. -/
def expHBridge (k : ℕ) (x y : ExpVert k) : Prop :=
  x.1.2 = y.1.2 ∧ y.1.1.val = x.1.1.val + 1 ∧ (
    (x.2 = tileE0 (expKind k x.1) ∧ y.2 = tileW0 (expKind k y.1)) ∨
    (x.2 = tileE1 (expKind k x.1) ∧ y.2 = tileW1 (expKind k y.1)) ∨
    (x.2 = tileE2 (expKind k x.1) ∧ y.2 = tileW2 (expKind k y.1)) ∨
    (tileWireEast? (expKind k x.1) = some x.2 ∧ tileWireWest? (expKind k y.1) = some y.2))

/-- Directed vertical bridges between `(col, false)` (Bot) and `(col, true)` (Top). -/
def expVBridge (k : ℕ) (x y : ExpVert k) : Prop :=
  x.1.1 = y.1.1 ∧ x.1.2 = false ∧ y.1.2 = true ∧ (
    (x.1.1.val = 0 ∧ (
      (HEq x.2 botStart_R00 ∧ HEq y.2 topStart_S2) ∨
      (HEq x.2 botStart_N1  ∧ HEq y.2 topStart_R01) ∨
      (HEq x.2 botStart_N2  ∧ HEq y.2 topStart_S0))) ∨
    (x.1.1.val ≠ 0 ∧ tileWireVert? (expKind k x.1) = some x.2 ∧ tileWireVert? (expKind k y.1) = some y.2))

/-- Intra-cell adjacency (including the veto edge inside `topU0Veto`!). -/
def expIntraPlus (k : ℕ) (x y : ExpVert k) : Prop :=
  ∃ (h : x.1 = y.1), (tileGraph (expKind k x.1)).Adj x.2 (h ▸ y.2)

/-- **The complete planar graph `G_k + veto`** (WITH the veto edge included!). -/
def planarExpGraphPlus (k : ℕ) : SimpleGraph (ExpVert k) where
  Adj x y := x ≠ y ∧ (expIntraPlus k x y ∨ expHBridge k x y ∨ expHBridge k y x ∨ expVBridge k x y ∨ expVBridge k y x)
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨heq, hadj⟩ | hb | hb | vb | vb
    · left; rcases x with ⟨cx, vx⟩; rcases y with ⟨cy, vy⟩; dsimp at heq hadj; subst heq
      exact ⟨rfl, (tileGraph _).symm.symm _ _ hadj⟩
    · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inr (Or.inr vb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl vb)))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def tileWireEastColor : TileKind → Fin 3
  | .topU0Veto | .topUFork | .topS1E1 => 1
  | .topSel => 2
  | _ => 0

def tileWireWestColor : TileKind → Fin 3
  | .topW2E0 => 2
  | .topW0S1 => 0
  | _ => 1

def tileWireVertColor : TileKind → Fin 3
  | .topS2E0 => 2
  | .topW1S0 | .topSel => 0
  | _ => 1

def isVetoPair : (t : TileKind) → Fin (tileCard t) → Fin (tileCard t) → Bool
  | .topU0Veto, u, v =>
      (u == topU0Veto_vetoU && v == topU0Veto_vetoV) ||
      (u == topU0Veto_vetoV && v == topU0Veto_vetoU)
  | _, _, _ => false

/-- The marked veto endpoints `vetoU` (`L1_0`, anchor 0) and `vetoV` (`X_1`, wire `u_0` entry 1)
inside cell `(1, true)` (`topU0Veto`, valid whenever `1 ≤ k`). -/
def expVetoCell (k : ℕ) (hk : 1 ≤ k) : ExpCell k := (⟨1, by omega⟩, true)

lemma expKind_vetoCell (k : ℕ) (hk : 1 ≤ k) : expKind k (expVetoCell k hk) = .topU0Veto := by
  have hk0 : k ≠ 0 := by omega
  simp [expKind, expVetoCell, hk0]

def expVetoU (k : ℕ) (hk : 1 ≤ k) : ExpVert k :=
  ⟨expVetoCell k hk, (expKind_vetoCell k hk).symm ▸ topU0Veto_vetoU⟩

def expVetoV (k : ℕ) (hk : 1 ≤ k) : ExpVert k :=
  ⟨expVetoCell k hk, (expKind_vetoCell k hk).symm ▸ topU0Veto_vetoV⟩

/-- **`planarExpGraph k` (WITHOUT the veto edge)**, obtained by removing the single veto edge
`(expVetoU, expVetoV)` from `planarExpGraphPlus k`. -/
def planarExpGraph (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (ExpVert k) where
  Adj x y := (planarExpGraphPlus k).Adj x y ∧
    ¬((x = expVetoU k hk ∧ y = expVetoV k hk) ∨ (x = expVetoV k hk ∧ y = expVetoU k hk))
  symm := ⟨fun _ _ h => ⟨(planarExpGraphPlus k).symm.symm _ _ h.1, fun h' => h.2 (by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h => (planarExpGraphPlus k).loopless.irrefl _ h.1⟩

lemma planarExpGraph_sup_veto (k : ℕ) (hk : 1 ≤ k) :
    planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk) = planarExpGraphPlus k := by
  have huv_ne : expVetoU k hk ≠ expVetoV k hk := by
    intro heq
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
    have hgen : ∀ (t : TileKind) (he : t = .topU0Veto),
        (he.symm ▸ topU0Veto_vetoU : Fin (tileCard t)) ≠ (he.symm ▸ topU0Veto_vetoV) := by
      intro t he; subst he; decide
    exact hgen (expKind k (expVetoCell k hk)) (expKind_vetoCell k hk) h2
  have huv_adj : (planarExpGraphPlus k).Adj (expVetoU k hk) (expVetoV k hk) := by
    refine ⟨huv_ne, Or.inl ⟨rfl, ?_⟩⟩
    have hgen : ∀ (t : TileKind) (he : t = .topU0Veto),
        (tileGraph t).Adj (he.symm ▸ topU0Veto_vetoU) (he.symm ▸ topU0Veto_vetoV) := by
      intro t he; subst he; decide
    exact hgen (expKind k (expVetoCell k hk)) (expKind_vetoCell k hk)
  ext x y
  simp only [SimpleGraph.sup_adj, planarExpGraph, edge, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact h
    · exact huv_adj
    · exact (planarExpGraphPlus k).symm.symm _ _ huv_adj
  · intro h
    by_cases hv : (x = expVetoU k hk ∧ y = expVetoV k hk) ∨ (x = expVetoV k hk ∧ y = expVetoU k hk)
    · exact Or.inr ⟨hv, h.1⟩
    · exact Or.inl ⟨h, hv⟩

/-! ### Part 4: Genuine `ℝ²` straight-line planarity via `PlanarTileGrid.isPlanar`! -/

private lemma tileE0_coord (t : TileKind) :
    tileCoordsRaw t (tileE0 t) = if t = .botStart then (900, 150) else (900, 850) := by
  cases t <;> decide

private lemma tileE1_coord (t : TileKind) :
    tileCoordsRaw t (tileE1 t) = if t = .botStart then (900, 250) else (900, 750) := by
  cases t <;> decide

private lemma tileE2_coord (t : TileKind) :
    tileCoordsRaw t (tileE2 t) = if t = .botStart then (900, 350) else (900, 650) := by
  cases t <;> decide

private lemma tileW0_coord (t : TileKind) (h1 : t ≠ .topStart) (h2 : t ≠ .botStart) :
    tileCoordsRaw t (tileW0 t) = (100, 850) := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide

private lemma tileW1_coord (t : TileKind) (h1 : t ≠ .topStart) (h2 : t ≠ .botStart) :
    tileCoordsRaw t (tileW1 t) = (100, 750) := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide

private lemma tileW2_coord (t : TileKind) (h1 : t ≠ .topStart) (h2 : t ≠ .botStart) :
    tileCoordsRaw t (tileW2 t) = (100, 650) := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide

private lemma tileWireEast_coord (t : TileKind) (v : Fin (tileCard t))
    (h : tileWireEast? t = some v) : tileCoordsRaw t v = (900, 350) := by
  cases t <;> simp [tileWireEast?] at h <;> (cases h; decide)

private lemma tileWireWest_coord (t : TileKind) (v : Fin (tileCard t))
    (h : tileWireWest? t = some v) : tileCoordsRaw t v = (100, 350) := by
  cases t <;> simp [tileWireWest?] at h <;> (cases h; decide)

private lemma tileWireVert_coord (t : TileKind) (v : Fin (tileCard t))
    (h : tileWireVert? t = some v) : tileCoordsRaw t v = (500, 100) := by
  cases t <;> simp [tileWireVert?] at h <;> (cases h; decide)

private lemma expKind_ne_start {k : ℕ} {c : ExpCell k} (hc : c.1.val ≠ 0) :
    expKind k c ≠ .topStart ∧ expKind k c ≠ .botStart := by
  unfold expKind; simp only [hc, ↓reduceIte]
  split_ifs <;> exact ⟨by decide, by decide⟩

private lemma expKind_eq_botStart_iff {k : ℕ} {c : ExpCell k} :
    expKind k c = .botStart ↔ c.1.val = 0 ∧ c.2 = false := by
  unfold expKind
  by_cases h0 : c.1.val = 0
  · simp only [h0, ↓reduceIte, true_and]; cases c.2 <;> decide
  · simp only [h0, ↓reduceIte, false_and, iff_false]
    split_ifs <;> decide

/-- Instantiation of `PlanarTileGrid.TileGrid` for `planarExpGraphPlus k`. -/
def planarExpTileGrid (k : ℕ) : TileGrid (ExpCell k) (fun c => Fin (tileCard (expKind k c))) where
  G := planarExpGraphPlus k
  M := 1000
  B := 100
  hB := by norm_num
  hBM := by norm_num
  cellPos := expCellPos k
  cellPos_inj := fun a b h => by
    unfold expCellPos at h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    have hcol : a.1 = b.1 := Fin.ext (by exact_mod_cast h1)
    have htop : a.2 = b.2 := by cases ha : a.2 <;> cases hb : b.2 <;> simp [ha, hb] at h2 ⊢
    exact Prod.ext hcol htop
  loc := expLoc k
  loc_box := fun c v => by
    unfold expLoc; dsimp
    have hb := tile_box (expKind k c) v
    split_ifs <;> omega
  cell_embed := fun c => by
    have hemb : IsStraightLineEmbedding (tileGraph (expKind k c))
        (fun v => intToReal (expLoc k c v)) := by
      unfold expLoc; dsimp
      by_cases h : (c.2 || decide (c.1.val = 0)) = true
      · simp only [h, ↓reduceIte]; exact tile_embed (expKind k c)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact reflectY_embed (tile_embed (expKind k c))
    refine ⟨hemb.1, fun u v w huv hwu hwv => ?_, fun u v x y huv hxy hux huy hvx hvy => ?_⟩
    · have hadj : (tileGraph (expKind k c)).Adj u v := by
        rcases huv.2 with ⟨_, h⟩ | hb | hb | vb | vb
        · exact h
        · exfalso; have := hb.2.1; dsimp at this; omega
        · exfalso; have := hb.2.1; dsimp at this; omega
        · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
        · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
      exact hemb.2.1 u v w hadj hwu hwv
    · have hadj1 : (tileGraph (expKind k c)).Adj u v := by
        rcases huv.2 with ⟨_, h⟩ | hb | hb | vb | vb
        · exact h
        · exfalso; have := hb.2.1; dsimp at this; omega
        · exfalso; have := hb.2.1; dsimp at this; omega
        · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
        · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
      have hadj2 : (tileGraph (expKind k c)).Adj x y := by
        rcases hxy.2 with ⟨_, h⟩ | hb | hb | vb | vb
        · exact h
        · exfalso; have := hb.2.1; dsimp at this; omega
        · exfalso; have := hb.2.1; dsimp at this; omega
        · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
        · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
      exact hemb.2.2 u v x y hadj1 hadj2 hux huy hvx hvy
  inter_bridge := fun {c1 c2 u v} hne hadj => by
    have hH_ok : ∀ {a b : ExpCell k} {ua : Fin (tileCard (expKind k a))} {ub : Fin (tileCard (expKind k b))},
        expHBridge k ⟨a, ua⟩ ⟨b, ub⟩ → IsHBridge 1000 100 (expCellPos k) (expLoc k) a b ua ub := by
      intro a b ua ub ⟨htop, hcol, hcase⟩
      dsimp at htop hcol hcase
      have hb0 : b.1.val ≠ 0 := by omega
      obtain ⟨hbn1, hbn2⟩ := expKind_ne_start hb0
      refine ⟨by unfold expCellPos; dsimp; exact_mod_cast hcol,
              by unfold expCellPos; dsimp; rw [htop], ?_⟩
      rcases hcase with ⟨hua, hub⟩ | ⟨hua, hub⟩ | ⟨hua, hub⟩ | ⟨he, hw⟩
      · rw [hua, hub]
        have hc1 := tileE0_coord (expKind k a)
        have hc2 := tileW0_coord (expKind k b) hbn1 hbn2
        unfold expLoc; dsimp
        by_cases ha_top : a.2 = true
        · have hb_top : b.2 = true := htop.symm.trans ha_top
          have hna : expKind k a ≠ .botStart := fun h => by have := expKind_eq_botStart_iff.1 h; rw [ha_top] at this; exact absurd this.2 (by decide)
          simp [ha_top, hb_top, hna, hc1, hc2]
        · have ha_f : a.2 = false := Bool.eq_false_iff.2 ha_top
          have hb_f : b.2 = false := htop.symm.trans ha_f
          by_cases ha0 : a.1.val = 0
          · have hbot : expKind k a = .botStart := expKind_eq_botStart_iff.2 ⟨ha0, ha_f⟩
            simp [ha_f, hb_f, ha0, hb0, hbot, hc1, hc2]
          · have hna : expKind k a ≠ .botStart := fun h => ha0 (expKind_eq_botStart_iff.1 h).1
            simp [ha_f, hb_f, ha0, hb0, hna, hc1, hc2]
      · rw [hua, hub]
        have hc1 := tileE1_coord (expKind k a)
        have hc2 := tileW1_coord (expKind k b) hbn1 hbn2
        unfold expLoc; dsimp
        by_cases ha_top : a.2 = true
        · have hb_top : b.2 = true := htop.symm.trans ha_top
          have hna : expKind k a ≠ .botStart := fun h => by have := expKind_eq_botStart_iff.1 h; rw [ha_top] at this; exact absurd this.2 (by decide)
          simp [ha_top, hb_top, hna, hc1, hc2]
        · have ha_f : a.2 = false := Bool.eq_false_iff.2 ha_top
          have hb_f : b.2 = false := htop.symm.trans ha_f
          by_cases ha0 : a.1.val = 0
          · have hbot : expKind k a = .botStart := expKind_eq_botStart_iff.2 ⟨ha0, ha_f⟩
            simp [ha_f, hb_f, ha0, hb0, hbot, hc1, hc2]
          · have hna : expKind k a ≠ .botStart := fun h => ha0 (expKind_eq_botStart_iff.1 h).1
            simp [ha_f, hb_f, ha0, hb0, hna, hc1, hc2]
      · rw [hua, hub]
        have hc1 := tileE2_coord (expKind k a)
        have hc2 := tileW2_coord (expKind k b) hbn1 hbn2
        unfold expLoc; dsimp
        by_cases ha_top : a.2 = true
        · have hb_top : b.2 = true := htop.symm.trans ha_top
          have hna : expKind k a ≠ .botStart := fun h => by have := expKind_eq_botStart_iff.1 h; rw [ha_top] at this; exact absurd this.2 (by decide)
          simp [ha_top, hb_top, hna, hc1, hc2]
        · have ha_f : a.2 = false := Bool.eq_false_iff.2 ha_top
          have hb_f : b.2 = false := htop.symm.trans ha_f
          by_cases ha0 : a.1.val = 0
          · have hbot : expKind k a = .botStart := expKind_eq_botStart_iff.2 ⟨ha0, ha_f⟩
            simp [ha_f, hb_f, ha0, hb0, hbot, hc1, hc2]
          · have hna : expKind k a ≠ .botStart := fun h => ha0 (expKind_eq_botStart_iff.1 h).1
            simp [ha_f, hb_f, ha0, hb0, hna, hc1, hc2]
      · have hc1 := tileWireEast_coord (expKind k a) ua he
        have hc2 := tileWireWest_coord (expKind k b) ub hw
        have ha0 : a.1.val ≠ 0 := by
          intro h0
          have hst : expKind k a = .topStart ∨ expKind k a = .botStart := by
            unfold expKind; cases a.2 <;> simp [h0]
          rcases hst with hk' | hk'
          · have : tileWireEast? (expKind k a) = none := by rw [hk']; rfl
            rw [this] at he; cases he
          · have : tileWireEast? (expKind k a) = none := by rw [hk']; rfl
            rw [this] at he; cases he
        unfold expLoc; dsimp
        by_cases ha_top : a.2 = true
        · have hb_top : b.2 = true := htop.symm.trans ha_top
          simp [ha_top, hb_top, hc1, hc2]
        · have ha_f : a.2 = false := Bool.eq_false_iff.2 ha_top
          have hb_f : b.2 = false := htop.symm.trans ha_f
          simp [ha_f, hb_f, ha0, hb0, hc1, hc2]
    have hV_ok : ∀ {a b : ExpCell k} {ua : Fin (tileCard (expKind k a))} {ub : Fin (tileCard (expKind k b))},
        expVBridge k ⟨a, ua⟩ ⟨b, ub⟩ → IsVBridge 1000 100 (expCellPos k) (expLoc k) a b ua ub := by
      intro a b ua ub ⟨hcol, haf, hbt, hcase⟩
      dsimp at hcol haf hbt hcase
      refine ⟨by unfold expCellPos; dsimp; rw [hcol],
              by unfold expCellPos; dsimp; rw [haf, hbt]; norm_num, ?_⟩
      rcases hcase with ⟨h0, hstart⟩ | ⟨hne0, hwa, hwb⟩
      · have ha_k : expKind k a = .botStart := by simp [expKind, h0, haf]
        have hb_k : expKind k b = .topStart := by simp [expKind, ← hcol, h0, hbt]
        have hloc_a : expLoc k a ua = tileCoordsRaw (expKind k a) ua := by simp [expLoc, h0]
        have hloc_b : expLoc k b ub = tileCoordsRaw (expKind k b) ub := by simp [expLoc, hbt]
        rw [hloc_a, hloc_b]
        have hcoord_of_heq : ∀ {t : TileKind} {v : Fin (tileCard (expKind k a))} {w : Fin (tileCard t)},
            expKind k a = t → HEq v w → tileCoordsRaw (expKind k a) v = tileCoordsRaw t w := by
          intro t v w ht hvw; revert v hvw; rw [ht]; intro v hvw; cases eq_of_heq hvw; rfl
        have hcoord_of_heq_b : ∀ {t : TileKind} {v : Fin (tileCard (expKind k b))} {w : Fin (tileCard t)},
            expKind k b = t → HEq v w → tileCoordsRaw (expKind k b) v = tileCoordsRaw t w := by
          intro t v w ht hvw; revert v hvw; rw [ht]; intro v hvw; cases eq_of_heq hvw; rfl
        rcases hstart with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hcoord_of_heq ha_k h1, hcoord_of_heq_b hb_k h2]; decide
        · rw [hcoord_of_heq ha_k h1, hcoord_of_heq_b hb_k h2]; decide
        · rw [hcoord_of_heq ha_k h1, hcoord_of_heq_b hb_k h2]; decide
      · have c1 := tileWireVert_coord (expKind k a) ua hwa
        have c2 := tileWireVert_coord (expKind k b) ub hwb
        unfold expLoc; dsimp
        simp [haf, hbt, hne0, c1, c2]
    rcases hadj.2 with ⟨heq, _⟩ | hb | hb | vb | vb
    · exact absurd heq hne
    · exact Or.inl (hH_ok hb)
    · exact Or.inr (Or.inl (hH_ok hb))
    · exact Or.inr (Or.inr (Or.inl (hV_ok vb)))
    · exact Or.inr (Or.inr (Or.inr (hV_ok vb)))

/-- **Infinite-family `ℝ²` straight-line planarity of `planarExpGraph k ⊔ veto`**
(`Proposition~\ref{planar-exp}`): for EVERY `k ≥ 1`, `planarExpGraph k ⊔ edge vetoU vetoV`
admits a genuine injective straight-line planar embedding in `ℝ²`! -/
theorem planarExpGraphPlus_isPlanar (k : ℕ) (hk : 1 ≤ k) :
    IsPlanar (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)) := by
  rw [planarExpGraph_sup_veto]
  exact (planarExpTileGrid k).isPlanar

/-- Vertex count bound: `|V(planarExpGraph k)| ≤ 350 * (k + 1)` (`O(k)` vertices!). -/
theorem planarExpGraph_card_le (k : ℕ) :
    Fintype.card (ExpVert k) ≤ 350 * (k + 1) := by
  rw [Fintype.card_sigma]
  have hle : ∀ c : ExpCell k, Fintype.card (Fin (tileCard (expKind k c))) ≤ 33 := by
    intro c; rw [Fintype.card_fin]; cases expKind k c <;> decide
  calc ∑ c : ExpCell k, Fintype.card (Fin (tileCard (expKind k c)))
      ≤ ∑ _c : ExpCell k, 33 := Finset.sum_le_sum fun c _ => hle c
    _ = Fintype.card (ExpCell k) * 33 := by simp
    _ = (5 * k + 2) * 2 * 33 := by simp [ExpCell]
    _ ≤ 350 * (k + 1) := by omega

/-! ### Part 5: Graph homomorphism `expProjHom : planarExpGraph k →g (coverCore k).graph` -/

/-- Maps each cell `(col, isTop)` to its target `CoreTable k` (for non-anchor `true` slots in `tileProj`). -/
def expCellTable (k : ℕ) (c : ExpCell k) : CoreTable k :=
  if h0 : c.1.val = 0 then .root
  else if hlast : c.1.val = 5 * k + 1 then
    if c.2 then .u (Fin.last k) else .root
  else
    let q : Fin k := ⟨(c.1.val - 1) / 5, by have := c.1.isLt; omega⟩
    let r := (c.1.val - 1) % 5
    if c.2 then
      if r = 0 then .u q.castSucc
      else if r = 1 then .za q
      else if r = 2 then .a q
      else if r = 3 then .v2 q
      else .zv q
    else
      if r = 0 then .zb q
      else if r = 1 then .b q
      else if r = 2 then .sel q
      else if r = 3 then .nv q
      else .root

/-- Vertex projection from `ExpVert k` into `CoreTable k × Fin 3`. -/
def expProjFun (k : ℕ) (x : ExpVert k) : CoreTable k × Fin 3 :=
  let pr := tileProj (expKind k x.1) x.2
  if pr.1 then (expCellTable k x.1, pr.2) else (.root, pr.2)

private def localAdjOk (isWire isPin : Bool) (a b : Bool × Fin 3) : Bool :=
  if a.1 == b.1 then a.2 != b.2
  else
    let rc := if !a.1 then a.2 else b.2
    let wc := if a.1 then a.2 else b.2
    (isWire && (wc == rc + 2)) || (isPin && (rc == 0) && (wc == 0))

private lemma localAdjOk_ft {isWire isPin : Bool} {rc wc : Fin 3}
    (h : localAdjOk isWire isPin (false, rc) (true, wc) = true) :
    (isWire = true ∧ wc = rc + 2) ∨ (isPin = true ∧ rc = 0 ∧ wc = 0) := by
  revert isWire isPin rc wc h; decide

private lemma localAdjOk_tf {isWire isPin : Bool} {wc rc : Fin 3}
    (h : localAdjOk isWire isPin (true, wc) (false, rc) = true) :
    (isWire = true ∧ wc = rc + 2) ∨ (isPin = true ∧ rc = 0 ∧ wc = 0) := by
  revert isWire isPin wc rc h; decide

private lemma tileProj_local_ok_edges (t : TileKind) :
    (tileEdges t).all (fun e =>
      (isVetoPair t e.1 e.2 || localAdjOk (t != .topStart && t != .botStart && t != .topRail && t != .topSel)
        (t == .topEndPin) (tileProj t e.1) (tileProj t e.2)) &&
      (isVetoPair t e.2 e.1 || localAdjOk (t != .topStart && t != .botStart && t != .topRail && t != .topSel)
        (t == .topEndPin) (tileProj t e.2) (tileProj t e.1))) = true := by
  cases t <;> decide

private lemma tileProj_local_ok (t : TileKind) :
    ∀ u v : Fin (tileCard t), (tileGraph t).Adj u v →
      isVetoPair t u v = false →
      localAdjOk (t != .topStart && t != .botStart && t != .topRail && t != .topSel)
        (t == .topEndPin) (tileProj t u) (tileProj t v) = true := by
  intro u v huv hnv
  have hmem : (u, v) ∈ tileEdges t ∨ (v, u) ∈ tileEdges t := by
    have hb := (tileAdjBool_iff t u v).2 huv
    unfold tileAdjBool at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hb
    exact hb.2
  have hall := List.all_eq_true.1 (tileProj_local_ok_edges t)
  rcases hmem with h | h
  · have hok := hall (u, v) h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    rcases hok.1 with hv | hres
    · rw [hnv] at hv; cases hv
    · exact hres
  · have hok := hall (v, u) h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    rcases hok.2 with hv | hres
    · rw [hnv] at hv; cases hv
    · exact hres

private lemma tileE_proj (t : TileKind) :
    tileProj t (tileE0 t) = (false, 0) ∧
    tileProj t (tileE1 t) = (false, 1) ∧
    tileProj t (tileE2 t) = (false, 1) := by
  cases t <;> decide

private lemma tileW_proj (t : TileKind) (h1 : t ≠ .topStart) (h2 : t ≠ .botStart) :
    tileProj t (tileW0 t) = (false, 2) ∧
    tileProj t (tileW1 t) = (false, 2) ∧
    tileProj t (tileW2 t) = (false, 0) := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide

private lemma expCellTable_isWire {k : ℕ} {c : ExpCell k}
    (ht : expKind k c ≠ .topStart ∧ expKind k c ≠ .botStart ∧ expKind k c ≠ .topRail ∧ expKind k c ≠ .topSel) :
    (expCellTable k c).isWire = true := by
  unfold expKind expCellTable at *
  by_cases h0 : c.1.val = 0
  · simp only [h0, ↓reduceIte] at ht; cases hc2 : c.2 <;> simp [hc2] at ht
  · by_cases hl : c.1.val = 5 * k + 1
    · simp [hl] at ht ⊢
      cases hc2 : c.2
      · simp [hc2] at ht
      · simp [CoreTable.isWire]
    · simp only [h0, hl, ↓reduceDIte, ↓reduceIte] at ht ⊢
      cases hc2 : c.2
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        split_ifs at ht ⊢ <;> first | rfl | exact absurd rfl ht.2.2.1 | exact absurd rfl ht.2.2.2
      · simp only [hc2, ↓reduceIte] at ht ⊢
        split_ifs <;> rfl

private lemma expHBridge_hom {k : ℕ} {a b : ExpVert k} (hb : expHBridge k a b) :
    (coverCore k).graph.Adj (expProjFun k a) (expProjFun k b) := by
  have hcore_same : ∀ (t : CoreTable k) (u v : Fin 3), u ≠ v → (coverCore k).graph.Adj (t, u) (t, v) :=
    fun _ _ _ huv => ⟨fun h => huv (congrArg Prod.snd h), Or.inl (Or.inl rfl)⟩
  have hcore_dir : ∀ (u v : CoreTable k × Fin 3), u.1 ≠ v.1 →
      (coverDirConflict u v ∨ coverDirConflict v u) → (coverCore k).graph.Adj u v :=
    fun _ _ hne hdir => ⟨fun h => hne (congrArg Prod.fst h), Or.inl (Or.inr hdir)⟩
  rcases hb with ⟨htop, hcol, hcase⟩
  have hb0 : b.1.1.val ≠ 0 := by omega
  obtain ⟨hbn1, hbn2⟩ := expKind_ne_start hb0
  rcases hcase with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨he, hw⟩
  · rw [expProjFun, expProjFun, ha2, hb2, (tileE_proj _).1, (tileW_proj _ hbn1 hbn2).1]
    exact hcore_same .root 0 2 (by decide)
  · rw [expProjFun, expProjFun, ha2, hb2, (tileE_proj _).2.1, (tileW_proj _ hbn1 hbn2).2.1]
    exact hcore_same .root 1 2 (by decide)
  · rw [expProjFun, expProjFun, ha2, hb2, (tileE_proj _).2.2, (tileW_proj _ hbn1 hbn2).2.2]
    exact hcore_same .root 1 0 (by decide)
  · have ha0 : a.1.1.val ≠ 0 := by
      intro h0
      have hst : expKind k a.1 = .topStart ∨ expKind k a.1 = .botStart := by
        unfold expKind; cases a.1.2 <;> simp [h0]
      rcases hst with hk' | hk'
      · have : tileWireEast? (expKind k a.1) = none := by rw [hk']; rfl
        rw [this] at he; cases he
      · have : tileWireEast? (expKind k a.1) = none := by rw [hk']; rfl
        rw [this] at he; cases he
    have hal : a.1.1.val ≠ 5 * k + 1 := by have := b.1.1.isLt; omega
    let q : Fin k := ⟨(a.1.1.val - 1) / 5, by omega⟩
    have hprojE : ∀ (t : TileKind) (v : Fin (tileCard t)), tileWireEast? t = some v →
        (tileProj t v).1 = true ∧ (tileProj t v).2 = tileWireEastColor t := by
      intro t v ht; cases t <;> simp [tileWireEast?] at ht <;> (cases ht; decide)
    have hprojW : ∀ (t : TileKind) (v : Fin (tileCard t)), tileWireWest? t = some v →
        (tileProj t v).1 = true ∧ (tileProj t v).2 = tileWireWestColor t := by
      intro t v ht; cases t <;> simp [tileWireWest?] at ht <;> (cases ht; decide)
    obtain ⟨hpa1, hpa2⟩ := hprojE _ _ he
    obtain ⟨hpb1, hpb2⟩ := hprojW _ _ hw
    unfold expProjFun; dsimp; simp only [hpa1, hpb1, ↓reduceIte]
    cases ha2 : a.1.2
    · have hb2' : b.1.2 = false := htop.symm.trans ha2
      have hr_cases : (a.1.1.val - 1) % 5 = 0 ∨ (a.1.1.val - 1) % 5 = 1 ∨ (a.1.1.val - 1) % 5 = 2 := by
        by_contra hnot
        have h34 : (a.1.1.val - 1) % 5 = 3 ∨ (a.1.1.val - 1) % 5 = 4 := by omega
        rcases h34 with h3 | h4
        · unfold expKind at he; simp [ha0, hal, ha2, h3, tileWireEast?] at he
        · unfold expKind at he; simp [ha0, hal, ha2, h4, tileWireEast?] at he
      have hbnl : b.1.1.val ≠ 5 * k + 1 := by omega
      have hq_eq : (b.1.1.val - 1) / 5 = q.val := by dsimp [q]; omega
      rcases hr_cases with hr | hr | hr
      · have hka : expKind k a.1 = .topS2E0 := by simp [expKind, ha0, hal, ha2, hr]
        have hkb : expKind k b.1 = .topW1E0 := by simp [expKind, hb0, hbnl, hb2', show (b.1.1.val - 1) % 5 = 1 by omega]
        have hta : expCellTable k a.1 = .zb q := by simp [expCellTable, ha0, hal, ha2, hr, q]
        have htb : expCellTable k b.1 = .b q := by
          simp only [expCellTable, hb0, hbnl, ↓reduceDIte, hb2', Bool.false_eq_true, ↓reduceIte,
            show (b.1.1.val - 1) % 5 = 1 by omega, show (1 : ℕ) ≠ 0 by decide]
          congr 1; exact Fin.ext hq_eq
        rw [hpa2, hpb2, hka, hkb, hta, htb]
        exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))
      · have hka : expKind k a.1 = .topW1E0 := by simp [expKind, ha0, hal, ha2, hr]
        have hkb : expKind k b.1 = .topSel := by simp [expKind, hb0, hbnl, hb2', show (b.1.1.val - 1) % 5 = 2 by omega]
        have hta : expCellTable k a.1 = .b q := by simp [expCellTable, ha0, hal, ha2, hr, q]
        have htb : expCellTable k b.1 = .sel q := by
          simp only [expCellTable, hb0, hbnl, ↓reduceDIte, hb2', Bool.false_eq_true, ↓reduceIte,
            show (b.1.1.val - 1) % 5 = 2 by omega, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          congr 1; exact Fin.ext hq_eq
        rw [hpa2, hpb2, hka, hkb, hta, htb]
        exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩)))
      · have hka : expKind k a.1 = .topSel := by simp [expKind, ha0, hal, ha2, hr]
        have hkb : expKind k b.1 = .topW0S1 := by simp [expKind, hb0, hbnl, hb2', show (b.1.1.val - 1) % 5 = 3 by omega]
        have hta : expCellTable k a.1 = .sel q := by simp [expCellTable, ha0, hal, ha2, hr, q]
        have htb : expCellTable k b.1 = .nv q := by
          simp only [expCellTable, hb0, hbnl, ↓reduceDIte, hb2', Bool.false_eq_true, ↓reduceIte,
            show (b.1.1.val - 1) % 5 = 3 by omega, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          congr 1; exact Fin.ext hq_eq
        rw [hpa2, hpb2, hka, hkb, hta, htb]
        exact hcore_dir _ _ (by simp) (Or.inl (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))⟩)))
    · have hb2' : b.1.2 = true := htop.symm.trans ha2
      have hr_ne2 : (a.1.1.val - 1) % 5 ≠ 2 := by
        intro h2; unfold expKind at he; simp [ha0, hal, ha2, h2, tileWireEast?] at he
      have hr_cases : (a.1.1.val - 1) % 5 = 0 ∨ (a.1.1.val - 1) % 5 = 1 ∨
          (a.1.1.val - 1) % 5 = 3 ∨ (a.1.1.val - 1) % 5 = 4 := by omega
      rcases hr_cases with hr | hr | hr | hr
      · have hbnl : b.1.1.val ≠ 5 * k + 1 := by omega
        have hq_eq : (b.1.1.val - 1) / 5 = q.val := by dsimp [q]; omega
        have hkb : expKind k b.1 = .topW2E0 := by simp [expKind, hb0, hbnl, hb2', show (b.1.1.val - 1) % 5 = 1 by omega]
        have hta : expCellTable k a.1 = .u q.castSucc := by simp [expCellTable, ha0, hal, ha2, hr, q]
        have htb : expCellTable k b.1 = .za q := by
          simp only [expCellTable, hb0, hbnl, ↓reduceDIte, hb2', ↓reduceIte,
            show (b.1.1.val - 1) % 5 = 1 by omega, show (1 : ℕ) ≠ 0 by decide]
          congr 1; exact Fin.ext hq_eq
        have hpa2' : (tileProj (expKind k a.1) a.2).2 = 1 := by
          rw [hpa2]; unfold expKind; simp only [ha0, hal, ha2, hr, ↓reduceIte]; split_ifs <;> rfl
        rw [hpa2', hpb2, hkb, hta, htb]
        exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inr ⟨q, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))
      · have hbnl : b.1.1.val ≠ 5 * k + 1 := by omega
        have hq_eq : (b.1.1.val - 1) / 5 = q.val := by dsimp [q]; omega
        have hka : expKind k a.1 = .topW2E0 := by simp [expKind, ha0, hal, ha2, hr]
        have hkb : expKind k b.1 = .topW1S0 := by simp [expKind, hb0, hbnl, hb2', show (b.1.1.val - 1) % 5 = 2 by omega]
        have hta : expCellTable k a.1 = .za q := by simp [expCellTable, ha0, hal, ha2, hr, q]
        have htb : expCellTable k b.1 = .a q := by
          simp only [expCellTable, hb0, hbnl, ↓reduceDIte, hb2', ↓reduceIte,
            show (b.1.1.val - 1) % 5 = 2 by omega, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          congr 1; exact Fin.ext hq_eq
        rw [hpa2, hpb2, hka, hkb, hta, htb]
        exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inr ⟨q, Or.inl ⟨rfl, rfl⟩⟩)))
      · have hbnl : b.1.1.val ≠ 5 * k + 1 := by omega
        have hq_eq : (b.1.1.val - 1) / 5 = q.val := by dsimp [q]; omega
        have hka : expKind k a.1 = .topS1E1 := by simp [expKind, ha0, hal, ha2, hr]
        have hkb : expKind k b.1 = .topW2E0 := by simp [expKind, hb0, hbnl, hb2', show (b.1.1.val - 1) % 5 = 4 by omega]
        have hta : expCellTable k a.1 = .v2 q := by simp [expCellTable, ha0, hal, ha2, hr, q]
        have htb : expCellTable k b.1 = .zv q := by
          simp only [expCellTable, hb0, hbnl, ↓reduceDIte, hb2', ↓reduceIte,
            show (b.1.1.val - 1) % 5 = 4 by omega, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
          congr 1; exact Fin.ext hq_eq
        rw [hpa2, hpb2, hka, hkb, hta, htb]
        exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩)))
      · have hka : expKind k a.1 = .topW2E0 := by simp [expKind, ha0, hal, ha2, hr]
        have hta : expCellTable k a.1 = .zv q := by simp [expCellTable, ha0, hal, ha2, hr, q]
        have htb : expCellTable k b.1 = .u q.succ := by
          by_cases hlast : b.1.1.val = 5 * k + 1
          · have hfq : Fin.last k = q.succ := Fin.ext (by dsimp [q]; omega)
            simp [expCellTable, hlast, hb2', hfq]
          · simp only [expCellTable, hb0, hlast, ↓reduceDIte, hb2', ↓reduceIte,
              show (b.1.1.val - 1) % 5 = 0 by omega]
            congr 1; exact Fin.ext (by dsimp [q]; omega)
        have hpb2' : (tileProj (expKind k b.1) b.2).2 = 1 := by
          rw [hpb2]
          by_cases hlast : b.1.1.val = 5 * k + 1
          · have hkb : expKind k b.1 = .topEndPin := by simp [expKind, hlast, hb2']
            rw [hkb]; rfl
          · have hb_ne1 : b.1.1.val ≠ 1 := by omega
            have hkb : expKind k b.1 = .topUFork := by
              simp [expKind, hb0, hlast, hb2', show (b.1.1.val - 1) % 5 = 0 by omega, hb_ne1]
            rw [hkb]; rfl
        rw [hpa2, hpb2', hka, hta, htb]
        exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)))

private lemma tileProj_of_heq {t1 t2 : TileKind} {v1 : Fin (tileCard t1)} {v2 : Fin (tileCard t2)}
    (ht : t1 = t2) (hv : HEq v1 v2) : tileProj t1 v1 = tileProj t2 v2 := by
  subst ht; cases eq_of_heq hv; rfl

private lemma expVBridge_hom {k : ℕ} {a b : ExpVert k} (vb : expVBridge k a b) :
    (coverCore k).graph.Adj (expProjFun k a) (expProjFun k b) := by
  have hcore_same : ∀ (t : CoreTable k) (u v : Fin 3), u ≠ v → (coverCore k).graph.Adj (t, u) (t, v) :=
    fun _ _ _ huv => ⟨fun h => huv (congrArg Prod.snd h), Or.inl (Or.inl rfl)⟩
  have hcore_dir : ∀ (u v : CoreTable k × Fin 3), u.1 ≠ v.1 →
      (coverDirConflict u v ∨ coverDirConflict v u) → (coverCore k).graph.Adj u v :=
    fun _ _ hne hdir => ⟨fun h => hne (congrArg Prod.fst h), Or.inl (Or.inr hdir)⟩
  rcases vb with ⟨hcol, haf, hbt, hcase⟩
  rcases hcase with ⟨h0, hstart⟩ | ⟨hne0, hwa, hwb⟩
  · have ha_k : expKind k a.1 = .botStart := by simp [expKind, h0, haf]
    have hb_k : expKind k b.1 = .topStart := by simp [expKind, ← hcol, h0, hbt]
    unfold expProjFun; dsimp
    rcases hstart with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [tileProj_of_heq ha_k h1, tileProj_of_heq hb_k h2]
      exact hcore_same .root 0 1 (by decide)
    · rw [tileProj_of_heq ha_k h1, tileProj_of_heq hb_k h2]
      exact hcore_same .root 2 1 (by decide)
    · rw [tileProj_of_heq ha_k h1, tileProj_of_heq hb_k h2]
      exact hcore_same .root 2 0 (by decide)
  · have hal : a.1.1.val ≠ 5 * k + 1 := by
      intro hl; unfold expKind at hwa; simp [hl, haf, tileWireVert?] at hwa
    have hbn0 : b.1.1.val ≠ 0 := by rw [← hcol]; exact hne0
    have hbnl : b.1.1.val ≠ 5 * k + 1 := by rw [← hcol]; exact hal
    let q : Fin k := ⟨(a.1.1.val - 1) / 5, by have := a.1.1.isLt; omega⟩
    have hq_eq : (b.1.1.val - 1) / 5 = q.val := by rw [← hcol]
    have hr_cases : (a.1.1.val - 1) % 5 = 0 ∨ (a.1.1.val - 1) % 5 = 2 ∨ (a.1.1.val - 1) % 5 = 3 := by
      by_contra hnot
      have h14 : (a.1.1.val - 1) % 5 = 1 ∨ (a.1.1.val - 1) % 5 = 4 := by omega
      rcases h14 with h1 | h4
      · unfold expKind at hwa; simp [hne0, hal, haf, h1, tileWireVert?] at hwa
      · unfold expKind at hwa; simp [hne0, hal, haf, h4, tileWireVert?] at hwa
    have hprojV : ∀ (t : TileKind) (v : Fin (tileCard t)), tileWireVert? t = some v →
        (tileProj t v).1 = true ∧ (tileProj t v).2 = tileWireVertColor t := by
      intro t v ht; cases t <;> simp [tileWireVert?] at ht <;> (cases ht; decide)
    obtain ⟨hpa1, hpa2⟩ := hprojV _ _ hwa
    obtain ⟨hpb1, hpb2⟩ := hprojV _ _ hwb
    unfold expProjFun; dsimp; simp only [hpa1, hpb1, ↓reduceIte]
    rcases hr_cases with hr | hr | hr
    · -- r = 0: zb q (2) -- u q (1)
      have hka : expKind k a.1 = .topS2E0 := by simp [expKind, hne0, hal, haf, hr]
      have hta : expCellTable k a.1 = .zb q := by simp [expCellTable, hne0, hal, haf, hr, q]
      have htb : expCellTable k b.1 = .u q.castSucc := by
        simp only [expCellTable, ← hcol, hne0, hal, ↓reduceDIte, hbt, ↓reduceIte, hr]; rfl
      have hpb2' : (tileProj (expKind k b.1) b.2).2 = 1 := by
        rw [hpb2]; unfold expKind; simp only [← hcol, hne0, hal, hbt, hr, ↓reduceIte]; split_ifs <;> rfl
      rw [hpa2, hpb2', hka, hta, htb]
      exact hcore_dir _ _ (by simp) (Or.inl (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)))
    · -- r = 2: sel q (0) -- a q (0)
      have hka : expKind k a.1 = .topSel := by simp [expKind, hne0, hal, haf, hr]
      have hkb : expKind k b.1 = .topW1S0 := by
        simp [expKind, hbn0, hbnl, hbt, show (b.1.1.val - 1) % 5 = 2 by rw [← hcol]; exact hr]
      have hta : expCellTable k a.1 = .sel q := by simp [expCellTable, hne0, hal, haf, hr, q]
      have htb : expCellTable k b.1 = .a q := by
        simp only [expCellTable, ← hcol, hne0, hal, ↓reduceDIte, hbt, ↓reduceIte, hr,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]; rfl
      rw [hpa2, hpb2, hka, hkb, hta, htb]
      exact hcore_dir _ _ (by simp) (Or.inl (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩)))
    · -- r = 3: nv q (1) -- v2 q (1)
      have hka : expKind k a.1 = .topW0S1 := by simp [expKind, hne0, hal, haf, hr]
      have hkb : expKind k b.1 = .topS1E1 := by
        simp [expKind, hbn0, hbnl, hbt, show (b.1.1.val - 1) % 5 = 3 by rw [← hcol]; exact hr]
      have hta : expCellTable k a.1 = .nv q := by simp [expCellTable, hne0, hal, haf, hr, q]
      have htb : expCellTable k b.1 = .v2 q := by
        simp only [expCellTable, ← hcol, hne0, hal, ↓reduceDIte, hbt, ↓reduceIte, hr,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]; rfl
      rw [hpa2, hpb2, hka, hkb, hta, htb]
      exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)))

/-- **Graph homomorphism `planarExpGraph k →g (coverCore k).graph`**!
Maps every rail/leaf anchor to `.root`, every diamond copy to its source table entry, and every
wire/selector to its corresponding `CoreTable k` entry! -/
def expProjHom (k : ℕ) (hk : 1 ≤ k) : planarExpGraph k hk →g (coverCore k).graph where
  toFun := expProjFun k
  map_rel' := by
    intro x y ⟨hadj, hnotv⟩
    have hcore_same : ∀ (t : CoreTable k) (a b : Fin 3), a ≠ b → (coverCore k).graph.Adj (t, a) (t, b) :=
      fun _ _ _ hab => ⟨fun h => hab (congrArg Prod.snd h), Or.inl (Or.inl rfl)⟩
    have hcore_dir : ∀ (a b : CoreTable k × Fin 3), a.1 ≠ b.1 →
        (coverDirConflict a b ∨ coverDirConflict b a) → (coverCore k).graph.Adj a b :=
      fun _ _ hne hdir => ⟨fun h => hne (congrArg Prod.fst h), Or.inl (Or.inr hdir)⟩
    rcases hadj.2 with ⟨heq, hintra⟩ | hb | hb | vb | vb
    · rcases x with ⟨cx, vx⟩; rcases y with ⟨cy, vy⟩; dsimp at heq; subst heq
      have hnotv_t : isVetoPair (expKind k cx) vx vy = false := by
        by_cases hkt : expKind k cx = .topU0Veto
        · have hcx : cx = expVetoCell k hk := by
            unfold expKind at hkt; unfold expVetoCell
            by_cases h0 : cx.1.val = 0
            · simp only [h0, ↓reduceIte] at hkt; cases hc2 : cx.2 <;> simp [hc2] at hkt
            · by_cases hl : cx.1.val = 5 * k + 1
              · simp only [hl, ↓reduceIte] at hkt; cases hc2 : cx.2 <;> simp [hc2] at hkt
              · simp only [h0, hl, ↓reduceIte] at hkt
                cases hc2 : cx.2
                · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hkt; split_ifs at hkt
                · simp only [hc2, ↓reduceIte] at hkt
                  split_ifs at hkt with hr h1
                  · exact Prod.ext (Fin.ext h1) hc2
          have hgen : ∀ (t : TileKind) (he : t = .topU0Veto) (u v : Fin (tileCard t)),
              isVetoPair t u v = true →
              (u = he.symm ▸ topU0Veto_vetoU ∧ v = he.symm ▸ topU0Veto_vetoV) ∨
              (u = he.symm ▸ topU0Veto_vetoV ∧ v = he.symm ▸ topU0Veto_vetoU) := by
            intro t he u v hv; subst he; revert u v hv; decide
          cases hv : isVetoPair (expKind k cx) vx vy
          · rfl
          · exfalso; apply hnotv
            have hpair := hgen _ hkt vx vy hv
            subst hcx
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨Sigma.ext rfl (by rw [h1]; exact heq_of_eq rfl), Sigma.ext rfl (by rw [h2]; exact heq_of_eq rfl)⟩
            · right; exact ⟨Sigma.ext rfl (by rw [h1]; exact heq_of_eq rfl), Sigma.ext rfl (by rw [h2]; exact heq_of_eq rfl)⟩
        · have : ∀ (t : TileKind) (u v : Fin (tileCard t)), t ≠ .topU0Veto → isVetoPair t u v = false := by
            intro t u v ht; cases t <;> first | exact absurd rfl ht | rfl
          exact this _ vx vy hkt
      have hloc := tileProj_local_ok (expKind k cx) vx vy hintra hnotv_t
      unfold expProjFun
      rcases hx_eq : tileProj (expKind k cx) vx with ⟨bx, rx⟩
      rcases hy_eq : tileProj (expKind k cx) vy with ⟨by_, ry⟩
      simp only [hx_eq, hy_eq] at hloc
      dsimp only
      cases bx <;> cases by_
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hcore_same .root rx ry (by simpa [localAdjOk] using hloc)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases localAdjOk_ft hloc with ⟨hw_b, hwc⟩ | ⟨hpin, hr0, hw0⟩
        · simp only [Bool.and_eq_true, bne_iff_ne] at hw_b
          have ht_ne : expKind k cx ≠ .topStart ∧ expKind k cx ≠ .botStart ∧
              expKind k cx ≠ .topRail ∧ expKind k cx ≠ .topSel := ⟨hw_b.1.1.1, hw_b.1.1.2, hw_b.1.2, hw_b.2⟩
          have hw := expCellTable_isWire ht_ne
          have hne_t : (.root : CoreTable k) ≠ expCellTable k cx := fun h => by rw [← h] at hw; cases hw
          exact hcore_dir _ _ hne_t (Or.inl (Or.inl ⟨rfl, hw, hwc⟩))
        · simp only [beq_iff_eq] at hpin
          have hce : expCellTable k cx = .u (Fin.last k) := by
            unfold expKind at hpin; unfold expCellTable
            by_cases h0 : cx.1.val = 0
            · simp only [h0, ↓reduceIte] at hpin; cases hc2 : cx.2 <;> simp [hc2] at hpin
            · by_cases hl : cx.1.val = 5 * k + 1
              · simp only [hl, ↓reduceIte, ↓reduceDIte] at hpin ⊢
                cases hc2 : cx.2 <;> simp [hc2] at hpin ⊢
              · simp only [h0, hl, ↓reduceIte] at hpin
                cases hc2 : cx.2 <;> simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hpin <;> split_ifs at hpin
          rw [hce, hr0, hw0]
          exact hcore_dir _ _ (by simp) (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases localAdjOk_tf hloc with ⟨hw_b, hwc⟩ | ⟨hpin, hr0, hw0⟩
        · simp only [Bool.and_eq_true, bne_iff_ne] at hw_b
          have ht_ne : expKind k cx ≠ .topStart ∧ expKind k cx ≠ .botStart ∧
              expKind k cx ≠ .topRail ∧ expKind k cx ≠ .topSel := ⟨hw_b.1.1.1, hw_b.1.1.2, hw_b.1.2, hw_b.2⟩
          have hw := expCellTable_isWire ht_ne
          have hne_t : expCellTable k cx ≠ (.root : CoreTable k) := fun h => by rw [h] at hw; cases hw
          exact hcore_dir _ _ hne_t (Or.inr (Or.inl ⟨rfl, hw, hwc⟩))
        · simp only [beq_iff_eq] at hpin
          have hce : expCellTable k cx = .u (Fin.last k) := by
            unfold expKind at hpin; unfold expCellTable
            by_cases h0 : cx.1.val = 0
            · simp only [h0, ↓reduceIte] at hpin; cases hc2 : cx.2 <;> simp [hc2] at hpin
            · by_cases hl : cx.1.val = 5 * k + 1
              · simp only [hl, ↓reduceIte, ↓reduceDIte] at hpin ⊢
                cases hc2 : cx.2 <;> simp [hc2] at hpin ⊢
              · simp only [h0, hl, ↓reduceIte] at hpin
                cases hc2 : cx.2 <;> simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hpin <;> split_ifs at hpin
          rw [hce, hr0, hw0]
          exact hcore_dir _ _ (by simp) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · simp only [↓reduceIte]
        exact hcore_same (expCellTable k cx) rx ry (by simpa [localAdjOk] using hloc)
    · exact expHBridge_hom hb
    · exact (coverCore k).graph.symm.symm _ _ (expHBridge_hom hb)
    · exact expVBridge_hom vb
    · exact (coverCore k).graph.symm.symm _ _ (expVBridge_hom vb)

/-! ### Part 6: Scale-`2^k` integral optimal coloring & `χ_f(planarExpGraph k) = 3` -/

/-- Pullback of an `IntColoring H b s` along any graph homomorphism `π : G →g H`. -/
def intColoringPullback {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {b s : ℕ}
    (π : G →g H) (c : IntColoring H b s) : IntColoring G b s where
  w := fun J => ∑ I ∈ univ.filter (fun I : Finset W => univ.filter (fun v : V => π v ∈ I) = J), c.w I
  indep := fun J hJ => by
    obtain ⟨I, hI, hcw⟩ : ∃ I ∈ univ.filter (fun I : Finset W => univ.filter (fun v : V => π v ∈ I) = J), c.w I ≠ 0 := by
      by_contra hall; push Not at hall
      exact hJ (Finset.sum_eq_zero fun I hI => hall I hI)
    have hIeq := (Finset.mem_filter.1 hI).2
    have hIind : H.IsIndepSet (I : Set W) := c.indep I hcw
    intro u hu v hv _ hadj
    have hu0 : u ∈ univ.filter (fun v : V => π v ∈ I) := hIeq ▸ Finset.mem_coe.1 hu
    have hv0 : v ∈ univ.filter (fun v : V => π v ∈ I) := hIeq ▸ Finset.mem_coe.1 hv
    have hu' : π u ∈ I := (Finset.mem_filter.1 hu0).2
    have hv' : π v ∈ I := (Finset.mem_filter.1 hv0).2
    exact hIind (Finset.mem_coe.2 hu') (Finset.mem_coe.2 hv') (H.ne_of_adj (π.map_rel hadj)) (π.map_rel hadj)
  cover := fun v => by
    rw [← Finset.sum_biUnion]
    · have hsub : univ.filter (fun I : Finset W => π v ∈ I) ⊆
          (univ.filter (fun J : Finset V => v ∈ J)).biUnion
            (fun J => univ.filter (fun I : Finset W => univ.filter (fun u : V => π u ∈ I) = J)) := by
        intro I hI
        have hpv := (Finset.mem_filter.1 hI).2
        refine Finset.mem_biUnion.2 ⟨univ.filter (fun u : V => π u ∈ I),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpv⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      exact (c.cover (π v)).trans (Finset.sum_le_sum_of_subset hsub)
    · intro J1 _ J2 _ hne
      exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
  total := by
    rw [← Finset.sum_biUnion]
    · have huniv : (univ : Finset (Finset V)).biUnion
          (fun J => univ.filter (fun I : Finset W => univ.filter (fun u : V => π u ∈ I) = J)) = univ := by
        ext I; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
        exact ⟨univ.filter (fun u : V => π u ∈ I), rfl⟩
      rw [huniv]; exact c.total
    · intro J1 _ J2 _ hne
      exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)

lemma intColoringPullback_event {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {b s : ℕ}
    (π : G →g H) (c : IntColoring H b s) (u v : V) :
    intEvent (intColoringPullback π c).w {u} {v} = intEvent c.w {π u} {π v} := by
  unfold intEvent intColoringPullback
  rw [← Finset.sum_biUnion]
  · congr 1; ext I
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨J, hJ, rfl⟩
      rcases hJ with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx hy
      exact ⟨⟨π u, Finset.mem_inter.2 ⟨hx.2 ▸ hx.1, Finset.mem_singleton_self _⟩⟩,
             ⟨π v, Finset.mem_inter.2 ⟨hy.2 ▸ hy.1, Finset.mem_singleton_self _⟩⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx hy
      refine ⟨univ.filter (fun w : V => π w ∈ I), ⟨?_, ?_⟩, rfl⟩
      · exact ⟨u, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.2 ▸ hx.1⟩, Finset.mem_singleton_self _⟩⟩
      · exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.2 ▸ hy.1⟩, Finset.mem_singleton_self _⟩⟩
  · intro J1 _ J2 _ hne
    exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)

private lemma expProj_vetoU (k : ℕ) (hk : 1 ≤ k) :
    expProjFun k (expVetoU k hk) = (.root, 0) := by
  unfold expProjFun expVetoU
  have hgen : ∀ (t : TileKind) (h : t = .topU0Veto),
      tileProj t (h.symm ▸ topU0Veto_vetoU) = tileProj .topU0Veto topU0Veto_vetoU := fun t h => by subst h; rfl
  dsimp; rw [hgen _ (expKind_vetoCell k hk)]
  have h2 : tileProj .topU0Veto topU0Veto_vetoU = (false, 0) := by decide
  rw [h2]; rfl

private lemma expProj_vetoV (k : ℕ) (hk : 1 ≤ k) :
    expProjFun k (expVetoV k hk) = (.u 0, 1) := by
  unfold expProjFun expVetoV
  have hgen : ∀ (t : TileKind) (h : t = .topU0Veto),
      tileProj t (h.symm ▸ topU0Veto_vetoV) = tileProj .topU0Veto topU0Veto_vetoV := fun t h => by subst h; rfl
  have h2 : tileProj .topU0Veto topU0Veto_vetoV = (true, 1) := by decide
  have h3 : expCellTable k (expVetoCell k hk) = .u 0 := by
    unfold expCellTable expVetoCell; dsimp
    simp
  dsimp; rw [hgen _ (expKind_vetoCell k hk), h2, h3]; rfl

/-- Explicit scale-`2^k` integral optimal coloring of `planarExpGraph k` with event count `1`! -/
def planarExpInt (k : ℕ) (hk : 1 ≤ k) : IntColoring (planarExpGraph k hk) 3 (2 ^ k) :=
  intColoringPullback (expProjHom k hk) (coverCoreInt k)

theorem planarExpInt_event (k : ℕ) (hk : 1 ≤ k) :
    intEvent (planarExpInt k hk).w {expVetoU k hk} {expVetoV k hk} = 1 := by
  unfold planarExpInt
  rw [intColoringPullback_event, show (expProjHom k hk) (expVetoU k hk) = (.root, 0) from expProj_vetoU k hk,
      show (expProjHom k hk) (expVetoV k hk) = (.u 0, 1) from expProj_vetoV k hk]
  exact coverCoreInt_event k

/-- `χ_f(planarExpGraph k) = 3`. -/
theorem planarExpGraph_chi_eq_three (k : ℕ) (hk : 1 ≤ k) :
    fracChromaticNumber (planarExpGraph k hk) = 3 := by
  have hs : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : fracChromaticNumber (planarExpGraph k hk) ≤ 3 := by
    have := fracChromaticNumber_le (IntColoring.toFrac hs (planarExpInt k hk))
    rwa [IntColoring.toFrac_weight] at this
  have hge : (3 : ℝ) ≤ fracChromaticNumber (planarExpGraph k hk) := by
    -- Triangle `(0, true).R0` has size 3!
    let c0 : ExpCell k := (⟨0, by omega⟩, true)
    have hk0 : expKind k c0 = .topStart := by simp [expKind, c0]
    let emb : Fin 3 ↪ ExpVert k :=
      ⟨fun r => ⟨c0, hk0.symm ▸ topStart_R0 r⟩, fun a b h => by
        have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        have hgen : ∀ (t : TileKind) (he : t = .topStart) (x y : Fin 3),
            (he.symm ▸ topStart_R0 x : Fin (tileCard t)) = (he.symm ▸ topStart_R0 y) → x = y := by
          intro t he x y hxy; subst he; revert x y hxy; decide
        exact hgen _ hk0 a b h2⟩
    let S : Finset (ExpVert k) := univ.map emb
    have hcl : (planarExpGraph k hk).IsClique (S : Set (ExpVert k)) := by
      intro x hx y hy hxy
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hy) with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg emb h)
      refine ⟨⟨hxy, Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
      · have htop_adj : ∀ x y : Fin 3, x ≠ y → tileAdjBool .topStart (topStart_R0 x) (topStart_R0 y) = true := by decide
        have hgen : ∀ (t : TileKind) (he : t = .topStart),
            (tileGraph t).Adj (he.symm ▸ topStart_R0 a) (he.symm ▸ topStart_R0 b) := by
          intro t he; subst he; exact (tileAdjBool_iff _ _ _).1 (htop_adj a b hab)
        exact hgen _ hk0
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · have : c0 = expVetoCell k hk := congrArg Sigma.fst h1
          have := congrArg (fun p => p.1.val) this; simp [c0, expVetoCell] at this
        · have : c0 = expVetoCell k hk := congrArg Sigma.fst h2
          have := congrArg (fun p => p.1.val) this; simp [c0, expVetoCell] at this
    have hcard := card_le_fracChromaticNumber_of_isClique hcl
    simp [S] at hcard; exact hcard
  exact le_antisymm hle hge

/-! ### Part 7: Soundness (anchor/diamond sync → `coverCore_compulsory`) & planar veto denominator! -/

private lemma expGraph_intra {k : ℕ} (hk : 1 ≤ k) {c : ExpCell k}
    {u v : Fin (tileCard (expKind k c))} (h : (tileGraph (expKind k c)).Adj u v)
    (hnv : c = expVetoCell k hk →
      ¬((⟨c, u⟩ = expVetoU k hk ∧ ⟨c, v⟩ = expVetoV k hk) ∨
        (⟨c, u⟩ = expVetoV k hk ∧ ⟨c, v⟩ = expVetoU k hk))) :
    (planarExpGraph k hk).Adj ⟨c, u⟩ ⟨c, v⟩ := by
  refine ⟨⟨fun heq => (tileGraph (expKind k c)).ne_of_adj h (eq_of_heq (Sigma.mk.inj_iff.1 heq).2), Or.inl ⟨rfl, h⟩⟩, ?_⟩
  intro hv
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hnv (congrArg Sigma.fst h1) (Or.inl ⟨h1, h2⟩)
  · exact hnv (congrArg Sigma.fst h1) (Or.inr ⟨h1, h2⟩)

private lemma expGraph_intra_ne_veto {k : ℕ} (hk : 1 ≤ k) {c : ExpCell k}
    {u v : Fin (tileCard (expKind k c))} (h : (tileGraph (expKind k c)).Adj u v)
    (hcheck : isVetoPair (expKind k c) u v = false) :
    (planarExpGraph k hk).Adj ⟨c, u⟩ ⟨c, v⟩ := by
  apply expGraph_intra hk h
  intro hc; subst hc
  have hgen : ∀ (t : TileKind) (he : t = .topU0Veto) (x y : Fin (tileCard t)),
      ((x = he.symm ▸ topU0Veto_vetoU ∧ y = he.symm ▸ topU0Veto_vetoV) ∨
       (x = he.symm ▸ topU0Veto_vetoV ∧ y = he.symm ▸ topU0Veto_vetoU)) →
      isVetoPair t x y = true := by
    intro t he x y hxy; subst he
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have hu := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    have hv := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    have ht := hgen _ (expKind_vetoCell k hk) u v (Or.inl ⟨hu, hv⟩)
    rw [hcheck] at ht; cases ht
  · have hu := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    have hv := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    have ht := hgen _ (expKind_vetoCell k hk) u v (Or.inr ⟨hu, hv⟩)
    rw [hcheck] at ht; cases ht

private lemma expGraph_hBridge {k : ℕ} (hk : 1 ≤ k) {a b : ExpVert k} (hb : expHBridge k a b) :
    (planarExpGraph k hk).Adj a b := by
  have hcol := hb.2.1
  have hne : a ≠ b := fun h => by have := congrArg (fun p => p.1.1.val) h; omega
  refine ⟨⟨hne, Or.inr (Or.inl hb)⟩, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have h1' := congrArg (fun p => p.1.1.val) h1
    have h2' := congrArg (fun p => p.1.1.val) h2
    simp [expVetoU, expVetoV, expVetoCell] at h1' h2'; omega
  · have h1' := congrArg (fun p => p.1.1.val) h1
    have h2' := congrArg (fun p => p.1.1.val) h2
    simp [expVetoU, expVetoV, expVetoCell] at h1' h2'; omega

private lemma expGraph_vBridge {k : ℕ} (hk : 1 ≤ k) {a b : ExpVert k} (vb : expVBridge k a b) :
    (planarExpGraph k hk).Adj a b := by
  have hne : a ≠ b := fun h => by
    have := congrArg (fun p => p.1.2) h; rw [vb.2.1, vb.2.2.1] at this; cases this
  refine ⟨⟨hne, Or.inr (Or.inr (Or.inr (Or.inl vb)))⟩, ?_⟩
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · have := congrArg (fun p => p.1.2) h1; rw [vb.2.1] at this; simp [expVetoU, expVetoCell] at this
  · have := congrArg (fun p => p.1.2) h1; rw [vb.2.1] at this; simp [expVetoV, expVetoCell] at this

/-- Helper: diamond step synchronization directly inside `planarExpGraph k hk`. -/
private lemma cell_diam_sync {k : ℕ} (hk : 1 ≤ k) {f : FracColoring (planarExpGraph k hk)}
    (hw : f.weight = 3) (c : ExpCell k) {t : TileKind} (hkt : expKind k c = t)
    {u a b v : Fin (tileCard t)}
    (h1 : (tileGraph t).Adj u a) (h2 : (tileGraph t).Adj u b) (h3 : (tileGraph t).Adj a b)
    (h4 : (tileGraph t).Adj a v) (h5 : (tileGraph t).Adj b v)
    (hnv1 : isVetoPair t u a = false) (hnv2 : isVetoPair t u b = false)
    (hnv3 : isVetoPair t a b = false) (hnv4 : isVetoPair t a v = false)
    (hnv5 : isVetoPair t b v = false) :
    ∀ I : Finset (ExpVert k), f.w I ≠ 0 →
      ((⟨c, hkt.symm ▸ v⟩ : ExpVert k) ∈ I ↔ (⟨c, hkt.symm ▸ u⟩ : ExpVert k) ∈ I) := by
  have mk_adj : ∀ {x y : Fin (tileCard t)}, (tileGraph t).Adj x y → isVetoPair t x y = false →
      (planarExpGraph k hk).Adj ⟨c, hkt.symm ▸ x⟩ ⟨c, hkt.symm ▸ y⟩ := by
    intro x y hxy hnv
    apply expGraph_intra_ne_veto hk
    · cases hkt; exact hxy
    · cases hkt; exact hnv
  intro I hI
  have hsync := diamond_step_sync f hw
    (mk_adj h3 hnv3) (mk_adj h1 hnv1) (mk_adj h2 hnv2)
    ((planarExpGraph k hk).symm.symm _ _ (mk_adj h4 hnv4))
    ((planarExpGraph k hk).symm.symm _ _ (mk_adj h5 hnv5)) hI
  exact hsync.symm

/-- Helper: `prop_edge` synchronization between two triangles inside the SAME cell `c`. -/
private lemma cell_prop_sync {k : ℕ} (hk : 1 ≤ k) {f : FracColoring (planarExpGraph k hk)}
    (hw : f.weight = 3) (c : ExpCell k) {t : TileKind} (hkt : expKind k c = t)
    {s d : Fin 3 → Fin (tileCard t)} {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hs : ∀ x y : Fin 3, x ≠ y → (tileGraph t).Adj (s x) (s y))
    (hd : ∀ x y : Fin 3, x ≠ y → (tileGraph t).Adj (d x) (d y))
    (he1 : (tileGraph t).Adj (d l) (s i)) (he2 : (tileGraph t).Adj (d l) (s j))
    (he3 : (tileGraph t).Adj (d i) (s j))
    (hnvs : ∀ x y : Fin 3, isVetoPair t (s x) (s y) = false)
    (hnvd : ∀ x y : Fin 3, isVetoPair t (d x) (d y) = false)
    (hnve : ∀ x y : Fin 3, isVetoPair t (d x) (s y) = false) :
    ∀ I : Finset (ExpVert k), f.w I ≠ 0 → ∀ r : Fin 3,
      (⟨c, hkt.symm ▸ d r⟩ : ExpVert k) ∈ I ↔ (⟨c, hkt.symm ▸ s r⟩ : ExpVert k) ∈ I := by
  have mk_adj : ∀ {x y : Fin (tileCard t)}, (tileGraph t).Adj x y → isVetoPair t x y = false →
      (planarExpGraph k hk).Adj ⟨c, hkt.symm ▸ x⟩ ⟨c, hkt.symm ▸ y⟩ := by
    intro x y hxy hnv
    apply expGraph_intra_ne_veto hk
    · cases hkt; exact hxy
    · cases hkt; exact hnv
  exact propEdge_sync_graph hw
    (fun a b hab => mk_adj (hs a b hab) (hnvs a b))
    (fun a b hab => mk_adj (hd a b hab) (hnvd a b))
    hij hil hjl
    (mk_adj he1 (hnve l i))
    (mk_adj he2 (hnve l j))
    (mk_adj he3 (hnve i j))

/-- **Master per-tile synchronization lemma**: in ANY cell `c` and ANY supported independent set `I`
of a weight-3 coloring of `planarExpGraph k hk`, `R1` matches `R0`, all East/West rail ports match
their source anchor entries, and (for start tiles) `S0/S2/N1/N2` match their anchor entries! -/
private lemma tile_rail_sync {k : ℕ} (hk : 1 ≤ k) {f : FracColoring (planarExpGraph k hk)}
    (hw : f.weight = 3) (c : ExpCell k) (I : Finset (ExpVert k)) (hI : f.w I ≠ 0) :
    (∀ r : Fin 3, (⟨c, tileR1 (expKind k c) r⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) r⟩ : ExpVert k) ∈ I) ∧
    ((⟨c, tileE0 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR1 (expKind k c) 0⟩ : ExpVert k) ∈ I) ∧
    ((⟨c, tileE1 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR1 (expKind k c) 1⟩ : ExpVert k) ∈ I) ∧
    ((⟨c, tileE2 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR1 (expKind k c) 1⟩ : ExpVert k) ∈ I) ∧
    (expKind k c ≠ .topStart → expKind k c ≠ .botStart →
      ((⟨c, tileW0 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) 2⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileW1 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) 2⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileW2 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) 0⟩ : ExpVert k) ∈ I)) := by
  have htri_R0 : ∀ (t : TileKind), ∀ a b : Fin 3, a ≠ b → (tileGraph t).Adj (tileR0 t a) (tileR0 t b) := by
    intro t; cases t <;> decide
  have htri_R1 : ∀ (t : TileKind), ∀ a b : Fin 3, a ≠ b → (tileGraph t).Adj (tileR1 t a) (tileR1 t b) := by
    intro t; cases t <;> decide
  have hstd_E : ∀ (t : TileKind) (hkt : expKind k c = t),
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR1 t 0) a ∧ (tileGraph t).Adj (tileR1 t 0) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileE0 t) ∧ (tileGraph t).Adj b (tileE0 t) ∧
        isVetoPair t (tileR1 t 0) a = false ∧ isVetoPair t (tileR1 t 0) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileE0 t) = false ∧ isVetoPair t b (tileE0 t) = false) →
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR1 t 1) a ∧ (tileGraph t).Adj (tileR1 t 1) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileE2 t) ∧ (tileGraph t).Adj b (tileE2 t) ∧
        isVetoPair t (tileR1 t 1) a = false ∧ isVetoPair t (tileR1 t 1) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileE2 t) = false ∧ isVetoPair t b (tileE2 t) = false) →
      (tileE1 t = tileR1 t 1) →
      ((⟨c, tileE0 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR1 (expKind k c) 0⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileE1 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR1 (expKind k c) 1⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileE2 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR1 (expKind k c) 1⟩ : ExpVert k) ∈ I) := by
    intro t hkt ⟨a0, b0, d01, d02, d03, d04, d05, n01, n02, n03, n04, n05⟩
      ⟨a2, b2, d21, d22, d23, d24, d25, n21, n22, n23, n24, n25⟩ he1
    have hE0 := cell_diam_sync hk hw c hkt d01 d02 d03 d04 d05 n01 n02 n03 n04 n05 I hI
    have hE2 := cell_diam_sync hk hw c hkt d21 d22 d23 d24 d25 n21 n22 n23 n24 n25 I hI
    have hE1' : (⟨c, hkt.symm ▸ tileE1 t⟩ : ExpVert k) = ⟨c, hkt.symm ▸ tileR1 t 1⟩ := by rw [he1]
    revert hE0 hE2 hE1'; cases hkt; intro hE0 hE2 hE1'
    exact ⟨hE0, by rw [hE1'], hE2⟩
  have hstd_W : ∀ (t : TileKind) (hkt : expKind k c = t),
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR0 t 2) a ∧ (tileGraph t).Adj (tileR0 t 2) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileW0 t) ∧ (tileGraph t).Adj b (tileW0 t) ∧
        isVetoPair t (tileR0 t 2) a = false ∧ isVetoPair t (tileR0 t 2) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileW0 t) = false ∧ isVetoPair t b (tileW0 t) = false) →
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR0 t 2) a ∧ (tileGraph t).Adj (tileR0 t 2) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileW1 t) ∧ (tileGraph t).Adj b (tileW1 t) ∧
        isVetoPair t (tileR0 t 2) a = false ∧ isVetoPair t (tileR0 t 2) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileW1 t) = false ∧ isVetoPair t b (tileW1 t) = false) →
      (tileW2 t = tileR0 t 0) →
      ((⟨c, tileW0 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) 2⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileW1 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) 2⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileW2 (expKind k c)⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) 0⟩ : ExpVert k) ∈ I) := by
    intro t hkt ⟨a0, b0, d01, d02, d03, d04, d05, n01, n02, n03, n04, n05⟩
      ⟨a1, b1, d11, d12, d13, d14, d15, n11, n12, n13, n14, n15⟩ hw2
    have hW0 := cell_diam_sync hk hw c hkt d01 d02 d03 d04 d05 n01 n02 n03 n04 n05 I hI
    have hW1 := cell_diam_sync hk hw c hkt d11 d12 d13 d14 d15 n11 n12 n13 n14 n15 I hI
    have hW2' : (⟨c, hkt.symm ▸ tileW2 t⟩ : ExpVert k) = ⟨c, hkt.symm ▸ tileR0 t 0⟩ := by rw [hw2]
    revert hW0 hW1 hW2'; cases hkt; intro hW0 hW1 hW2'
    exact ⟨hW0, hW1, by rw [hW2']⟩
  have hE_all : ∀ t : TileKind,
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR1 t 0) a ∧ (tileGraph t).Adj (tileR1 t 0) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileE0 t) ∧ (tileGraph t).Adj b (tileE0 t) ∧
        isVetoPair t (tileR1 t 0) a = false ∧ isVetoPair t (tileR1 t 0) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileE0 t) = false ∧ isVetoPair t b (tileE0 t) = false) ∧
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR1 t 1) a ∧ (tileGraph t).Adj (tileR1 t 1) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileE2 t) ∧ (tileGraph t).Adj b (tileE2 t) ∧
        isVetoPair t (tileR1 t 1) a = false ∧ isVetoPair t (tileR1 t 1) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileE2 t) = false ∧ isVetoPair t b (tileE2 t) = false) ∧
      (tileE1 t = tileR1 t 1) := by
    intro t; cases t <;> decide
  have hW_all : ∀ t : TileKind, t ≠ .topStart → t ≠ .botStart →
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR0 t 2) a ∧ (tileGraph t).Adj (tileR0 t 2) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileW0 t) ∧ (tileGraph t).Adj b (tileW0 t) ∧
        isVetoPair t (tileR0 t 2) a = false ∧ isVetoPair t (tileR0 t 2) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileW0 t) = false ∧ isVetoPair t b (tileW0 t) = false) ∧
      (∃ a b : Fin (tileCard t), (tileGraph t).Adj (tileR0 t 2) a ∧ (tileGraph t).Adj (tileR0 t 2) b ∧
        (tileGraph t).Adj a b ∧ (tileGraph t).Adj a (tileW1 t) ∧ (tileGraph t).Adj b (tileW1 t) ∧
        isVetoPair t (tileR0 t 2) a = false ∧ isVetoPair t (tileR0 t 2) b = false ∧
        isVetoPair t a b = false ∧ isVetoPair t a (tileW1 t) = false ∧ isVetoPair t b (tileW1 t) = false) ∧
      (tileW2 t = tileR0 t 0) := by
    intro t h1 h2; cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide
  have hR01_ne_bot : ∀ t : TileKind, t ≠ .botStart →
      (tileGraph t).Adj (tileR1 t 2) (tileR0 t 0) ∧
      (tileGraph t).Adj (tileR1 t 2) (tileR0 t 1) ∧
      (tileGraph t).Adj (tileR1 t 0) (tileR0 t 1) ∧
      (∀ x y : Fin 3, isVetoPair t (tileR0 t x) (tileR0 t y) = false) ∧
      (∀ x y : Fin 3, isVetoPair t (tileR1 t x) (tileR1 t y) = false) ∧
      (∀ x y : Fin 3, isVetoPair t (tileR1 t x) (tileR0 t y) = false) := by
    intro t hnb; cases t <;> first | exact absurd rfl hnb | decide
  have hE_c := hstd_E (expKind k c) rfl (hE_all _).1 (hE_all _).2.1 (hE_all _).2.2
  have hR01_c : ∀ r : Fin 3, (⟨c, tileR1 (expKind k c) r⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR0 (expKind k c) r⟩ : ExpVert k) ∈ I := by
    by_cases hbot : expKind k c = .botStart
    · -- `botStart` has 2-hop `prop_edge` R0 → Rm → R1!
      have hRm : ∃ m : Fin 3 → Fin (tileCard .botStart),
          (∀ a b : Fin 3, a ≠ b → (tileGraph .botStart).Adj (m a) (m b)) ∧
          (tileGraph .botStart).Adj (m 2) (tileR0 .botStart 0) ∧
          (tileGraph .botStart).Adj (m 2) (tileR0 .botStart 1) ∧
          (tileGraph .botStart).Adj (m 0) (tileR0 .botStart 1) ∧
          (tileGraph .botStart).Adj (tileR1 .botStart 2) (m 0) ∧
          (tileGraph .botStart).Adj (tileR1 .botStart 2) (m 1) ∧
          (tileGraph .botStart).Adj (tileR1 .botStart 0) (m 1) := by
        refine ⟨fun | 0 => ⟨10, by decide⟩ | 1 => ⟨11, by decide⟩ | 2 => ⟨12, by decide⟩, by decide⟩
      rcases hRm with ⟨m, hm_tri, hm1, hm2, hm3, hr1, hr2, hr3⟩
      have h1 := cell_prop_sync hk hw c hbot (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
        (htri_R0 .botStart) hm_tri hm1 hm2 hm3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) I hI
      have h2 := cell_prop_sync hk hw c hbot (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
        hm_tri (htri_R1 .botStart) hr1 hr2 hr3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) I hI
      intro r
      have h12 := (h2 r).trans (h1 r)
      have hR1 : (⟨c, tileR1 (expKind k c) r⟩ : ExpVert k) = ⟨c, hbot.symm ▸ tileR1 .botStart r⟩ := by
        have hgen : ∀ (t : TileKind) (h : t = .botStart), tileR1 t r = h.symm ▸ tileR1 .botStart r := fun t h => by subst h; rfl
        exact Sigma.ext rfl (heq_of_eq (hgen _ hbot))
      have hR0 : (⟨c, tileR0 (expKind k c) r⟩ : ExpVert k) = ⟨c, hbot.symm ▸ tileR0 .botStart r⟩ := by
        have hgen : ∀ (t : TileKind) (h : t = .botStart), tileR0 t r = h.symm ▸ tileR0 .botStart r := fun t h => by subst h; rfl
        exact Sigma.ext rfl (heq_of_eq (hgen _ hbot))
      rw [hR1, hR0]; exact h12
    · obtain ⟨e1, e2, e3, n1, n2, n3⟩ := hR01_ne_bot (expKind k c) hbot
      exact cell_prop_sync hk hw c rfl (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
        (htri_R0 _) (htri_R1 _) e1 e2 e3 n1 n2 n3 I hI
  refine ⟨hR01_c, hE_c.1, hE_c.2.1, hE_c.2.2, fun h1 h2 => ?_⟩
  exact hstd_W (expKind k c) rfl (hW_all _ h1 h2).1 (hW_all _ h1 h2).2.1 (hW_all _ h1 h2).2.2

/-- **Global anchor synchronization**: on EVERY weight-3 fractional coloring `f` of `planarExpGraph k hk`,
every cell's anchor triangles `R0` and `R1` match the root anchor `(0, true).R0` on every `I ∈ supp(f)`! -/
private lemma exp_all_anchors_sync {k : ℕ} (hk : 1 ≤ k) {f : FracColoring (planarExpGraph k hk)}
    (hw : f.weight = 3) (I : Finset (ExpVert k)) (hI : f.w I ≠ 0) :
    let rootCell : ExpCell k := (⟨0, by omega⟩, true)
    ∀ (c : ExpCell k) (r : Fin 3),
      ((⟨c, tileR0 (expKind k c) r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileR1 (expKind k c) r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) := by
  intro rootCell
  -- Helper: triangle `tileR0` / `tileR1` is a clique in `planarExpGraph k hk`
  have htri_R0 : ∀ (c : ExpCell k) (a b : Fin 3), a ≠ b →
      (planarExpGraph k hk).Adj ⟨c, tileR0 (expKind k c) a⟩ ⟨c, tileR0 (expKind k c) b⟩ := by
    intro c a b hab
    apply expGraph_intra_ne_veto hk
    · cases expKind k c <;> revert a b hab <;> decide
    · cases expKind k c <;> revert a b <;> decide
  have htri_R1 : ∀ (c : ExpCell k) (a b : Fin 3), a ≠ b →
      (planarExpGraph k hk).Adj ⟨c, tileR1 (expKind k c) a⟩ ⟨c, tileR1 (expKind k c) b⟩ := by
    intro c a b hab
    apply expGraph_intra_ne_veto hk
    · cases expKind k c <;> revert a b hab <;> decide
    · cases expKind k c <;> revert a b <;> decide
  -- Helper: horizontal rail step `(col, b).R1` synchronizes `(col + 1, b).R0`!
  have hstep : ∀ (col : ℕ) (hcol : col + 1 < 5 * k + 2) (b : Bool),
      let c1 : ExpCell k := (⟨col, by omega⟩, b)
      let c2 : ExpCell k := (⟨col + 1, hcol⟩, b)
      ∀ r : Fin 3, (⟨c2, tileR0 (expKind k c2) r⟩ : ExpVert k) ∈ I ↔ (⟨c1, tileR1 (expKind k c1) r⟩ : ExpVert k) ∈ I := by
    intro col hcol b c1 c2
    have hc2_ne : expKind k c2 ≠ .topStart ∧ expKind k c2 ≠ .botStart := expKind_ne_start (by simp [c2])
    -- Build 3 direct prop_edge conflicts on support via the 3 H-bridges + diamond sync!
    -- Wait: `propEdge_sync_graph` needs actual graph edges, or we prove a 10-line "on-support conflict" corollary!
    -- Actually, we already have exact coverage 1 on every triangle vertex and unique hit on every triangle,
    -- AND on ANY `J ∈ supp(f)`:
    --   `(c2, R0 2) ∈ J → (c2, W0) ∈ J → (c1, E0) ∉ J → (c1, R1 0) ∉ J`, etc.!
    have hdisj_supp : ∀ J : Finset (ExpVert k), f.w J ≠ 0 →
        ¬((⟨c2, tileR0 (expKind k c2) 2⟩ : ExpVert k) ∈ J ∧ (⟨c1, tileR1 (expKind k c1) 0⟩ : ExpVert k) ∈ J) ∧
        ¬((⟨c2, tileR0 (expKind k c2) 2⟩ : ExpVert k) ∈ J ∧ (⟨c1, tileR1 (expKind k c1) 1⟩ : ExpVert k) ∈ J) ∧
        ¬((⟨c2, tileR0 (expKind k c2) 0⟩ : ExpVert k) ∈ J ∧ (⟨c1, tileR1 (expKind k c1) 1⟩ : ExpVert k) ∈ J) := by
      intro J hJ
      have hind : (planarExpGraph k hk).IsIndepSet (J : Set (ExpVert k)) := by
        by_contra hn; exact hJ (f.indep J hn)
      have hs1 := tile_rail_sync hk hw c1 J hJ
      have hs2 := tile_rail_sync hk hw c2 J hJ
      have hw2 := hs2.2.2.2.2 hc2_ne.1 hc2_ne.2
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨h2, h1⟩
        have hb0 : (planarExpGraph k hk).Adj ⟨c1, tileE0 (expKind k c1)⟩ ⟨c2, tileW0 (expKind k c2)⟩ :=
          expGraph_hBridge hk ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
        exact hind (Finset.mem_coe.2 (hs1.2.1.2 h1)) (Finset.mem_coe.2 (hw2.1.2 h2)) (SimpleGraph.ne_of_adj _ hb0) hb0
      · rintro ⟨h2, h1⟩
        have hb1 : (planarExpGraph k hk).Adj ⟨c1, tileE1 (expKind k c1)⟩ ⟨c2, tileW1 (expKind k c2)⟩ :=
          expGraph_hBridge hk ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        exact hind (Finset.mem_coe.2 (hs1.2.2.1.2 h1)) (Finset.mem_coe.2 (hw2.2.1.2 h2)) (SimpleGraph.ne_of_adj _ hb1) hb1
      · rintro ⟨h2, h1⟩
        have hb2 : (planarExpGraph k hk).Adj ⟨c1, tileE2 (expKind k c1)⟩ ⟨c2, tileW2 (expKind k c2)⟩ :=
          expGraph_hBridge hk ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        exact hind (Finset.mem_coe.2 (hs1.2.2.2.1.2 h1)) (Finset.mem_coe.2 (hw2.2.2.2 h2)) (SimpleGraph.ne_of_adj _ hb2) hb2
    -- Apply the exact balance-sync argument using `hdisj_supp`!
    obtain ⟨hs_cov, hs_uniq⟩ := tri_exact_cover hw (htri_R1 c1)
    obtain ⟨hd_cov, hd_uniq⟩ := tri_exact_cover hw (htri_R0 c2)
    have iff_of_imp : ∀ (a b : ExpVert k),
        (∑ J ∈ univ.filter (fun J : Finset (ExpVert k) => a ∈ J), f.w J = 1) →
        (∑ J ∈ univ.filter (fun J : Finset (ExpVert k) => b ∈ J), f.w J = 1) →
        (∀ J : Finset (ExpVert k), f.w J ≠ 0 → a ∈ J → b ∈ J) →
        (∀ J : Finset (ExpVert k), f.w J ≠ 0 → (b ∈ J ↔ a ∈ J)) := by
      intro a b ha hb himp J hJ
      refine ⟨fun hbj => ?_, himp J hJ⟩
      by_contra haj
      have hsub : ∑ K ∈ univ.filter (fun K : Finset (ExpVert k) => a ∈ K), f.w K ≤
          ∑ K ∈ (univ.filter (fun K : Finset (ExpVert k) => b ∈ K)).erase J, f.w K := by
        have h1 : ∑ K ∈ univ.filter (fun K : Finset (ExpVert k) => a ∈ K), f.w K =
            ∑ K ∈ univ.filter (fun K : Finset (ExpVert k) => a ∈ K ∧ f.w K ≠ 0), f.w K := by
          rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun K _ => ?_
          by_cases h0 : f.w K = 0 <;> simp [h0]
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) (fun K _ _ => f.nonneg K)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
        exact Finset.mem_erase.2 ⟨fun heq => haj (heq ▸ hK.1),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, himp K hK.2 hK.1⟩⟩
      have hsp := Finset.add_sum_erase (univ.filter (fun K : Finset (ExpVert k) => b ∈ K)) f.w
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbj⟩)
      have hpos : 0 < f.w J := lt_of_le_of_ne (f.nonneg J) (Ne.symm hJ)
      linarith
    have h1_iff : ∀ J : Finset (ExpVert k), f.w J ≠ 0 →
        ((⟨c2, tileR0 (expKind k c2) 1⟩ : ExpVert k) ∈ J ↔ (⟨c1, tileR1 (expKind k c1) 1⟩ : ExpVert k) ∈ J) :=
      iff_of_imp _ _ (hs_cov 1) (hd_cov 1) fun J hJ hs1 => by
        obtain ⟨r, hdr, _⟩ := hd_uniq J hJ
        fin_cases r
        · exact absurd ⟨hdr, hs1⟩ (hdisj_supp J hJ).2.2
        · exact hdr
        · exact absurd ⟨hdr, hs1⟩ (hdisj_supp J hJ).2.1
    have h0_iff : ∀ J : Finset (ExpVert k), f.w J ≠ 0 →
        ((⟨c2, tileR0 (expKind k c2) 0⟩ : ExpVert k) ∈ J ↔ (⟨c1, tileR1 (expKind k c1) 0⟩ : ExpVert k) ∈ J) :=
      iff_of_imp _ _ (hs_cov 0) (hd_cov 0) fun J hJ hs0 => by
        obtain ⟨r, hdr, _⟩ := hd_uniq J hJ
        fin_cases r
        · exact hdr
        · have hs1 := (h1_iff J hJ).1 hdr
          have hind : (planarExpGraph k hk).IsIndepSet (J : Set (ExpVert k)) := by
            by_contra hn; exact hJ (f.indep J hn)
          exact absurd (htri_R1 c1 0 1 (by decide))
            (fun hadj => hind (Finset.mem_coe.2 hs0) (Finset.mem_coe.2 hs1) (SimpleGraph.ne_of_adj _ hadj) hadj)
        · exact absurd ⟨hdr, hs0⟩ (hdisj_supp J hJ).1
    intro r; fin_cases r
    · exact h0_iff I hI
    · exact h1_iff I hI
    · obtain ⟨rs, hrs, hsu⟩ := hs_uniq I hI
      obtain ⟨rd, hrd, hdu⟩ := hd_uniq I hI
      constructor
      · intro hd2
        have h1 : rd = 2 := (hdu 2 hd2).symm
        fin_cases rs
        · exact absurd (hdu 0 ((h0_iff I hI).2 hrs)) (by rw [h1]; decide)
        · exact absurd (hdu 1 ((h1_iff I hI).2 hrs)) (by rw [h1]; decide)
        · exact hrs
      · intro hs2
        have h1 : rs = 2 := (hsu 2 hs2).symm
        fin_cases rd
        · exact absurd (hsu 0 ((h0_iff I hI).1 hrd)) (by rw [h1]; decide)
        · exact absurd (hsu 1 ((h1_iff I hI).1 hrd)) (by rw [h1]; decide)
        · exact hrd
  -- Base vertical sync: `(0, false).R0 ↔ (0, true).R0` via the 3 start V-bridges!
  have hbot0 : let botCell : ExpCell k := (⟨0, by omega⟩, false)
      ∀ r : Fin 3, (⟨botCell, tileR0 (expKind k botCell) r⟩ : ExpVert k) ∈ I ↔
        (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I := by
    intro botCell
    have hk_top : expKind k rootCell = .topStart := by simp [expKind, rootCell]
    have hk_bot : expKind k botCell = .botStart := by simp [expKind, botCell]
    have hdisj_start : ∀ J : Finset (ExpVert k), f.w J ≠ 0 →
        ¬((⟨botCell, tileR0 (expKind k botCell) 2⟩ : ExpVert k) ∈ J ∧ (⟨rootCell, tileR0 (expKind k rootCell) 0⟩ : ExpVert k) ∈ J) ∧
        ¬((⟨botCell, tileR0 (expKind k botCell) 2⟩ : ExpVert k) ∈ J ∧ (⟨rootCell, tileR0 (expKind k rootCell) 1⟩ : ExpVert k) ∈ J) ∧
        ¬((⟨botCell, tileR0 (expKind k botCell) 0⟩ : ExpVert k) ∈ J ∧ (⟨rootCell, tileR0 (expKind k rootCell) 1⟩ : ExpVert k) ∈ J) := by
      intro J hJ
      have hind : (planarExpGraph k hk).IsIndepSet (J : Set (ExpVert k)) := by
        by_contra hn; exact hJ (f.indep J hn)
      -- Diamond syncs inside topStart (S0 ↔ R0 0, S2 ↔ R0 1) and botStart (N1 ↔ R0 2, N2 ↔ R0 2)!
      have hS0 : (⟨rootCell, hk_top.symm ▸ topStart_S0⟩ : ExpVert k) ∈ J ↔ (⟨rootCell, hk_top.symm ▸ topStart_R0 0⟩ : ExpVert k) ∈ J := by
        have hd : ∃ a b : Fin (tileCard .topStart), tileAdjBool .topStart (topStart_R0 0) a = true ∧
            tileAdjBool .topStart (topStart_R0 0) b = true ∧ tileAdjBool .topStart a b = true ∧
            tileAdjBool .topStart a topStart_S0 = true ∧ tileAdjBool .topStart b topStart_S0 = true := by decide
        rcases hd with ⟨a, b, h1, h2, h3, h4, h5⟩
        exact cell_diam_sync hk hw rootCell hk_top
          ((tileAdjBool_iff _ _ _).1 h1) ((tileAdjBool_iff _ _ _).1 h2) ((tileAdjBool_iff _ _ _).1 h3)
          ((tileAdjBool_iff _ _ _).1 h4) ((tileAdjBool_iff _ _ _).1 h5) rfl rfl rfl rfl rfl J hJ
      have hS2 : (⟨rootCell, hk_top.symm ▸ topStart_S2⟩ : ExpVert k) ∈ J ↔ (⟨rootCell, hk_top.symm ▸ topStart_R0 1⟩ : ExpVert k) ∈ J := by
        have hd : ∃ a b : Fin (tileCard .topStart), tileAdjBool .topStart (topStart_R0 1) a = true ∧
            tileAdjBool .topStart (topStart_R0 1) b = true ∧ tileAdjBool .topStart a b = true ∧
            tileAdjBool .topStart a topStart_S2 = true ∧ tileAdjBool .topStart b topStart_S2 = true := by decide
        rcases hd with ⟨a, b, h1, h2, h3, h4, h5⟩
        exact cell_diam_sync hk hw rootCell hk_top
          ((tileAdjBool_iff _ _ _).1 h1) ((tileAdjBool_iff _ _ _).1 h2) ((tileAdjBool_iff _ _ _).1 h3)
          ((tileAdjBool_iff _ _ _).1 h4) ((tileAdjBool_iff _ _ _).1 h5) rfl rfl rfl rfl rfl J hJ
      have hN1 : (⟨botCell, hk_bot.symm ▸ botStart_N1⟩ : ExpVert k) ∈ J ↔ (⟨botCell, hk_bot.symm ▸ botStart_R0 2⟩ : ExpVert k) ∈ J := by
        have hd : ∃ a b : Fin (tileCard .botStart), tileAdjBool .botStart (botStart_R0 2) a = true ∧
            tileAdjBool .botStart (botStart_R0 2) b = true ∧ tileAdjBool .botStart a b = true ∧
            tileAdjBool .botStart a botStart_N1 = true ∧ tileAdjBool .botStart b botStart_N1 = true := by decide
        rcases hd with ⟨a, b, h1, h2, h3, h4, h5⟩
        exact cell_diam_sync hk hw botCell hk_bot
          ((tileAdjBool_iff _ _ _).1 h1) ((tileAdjBool_iff _ _ _).1 h2) ((tileAdjBool_iff _ _ _).1 h3)
          ((tileAdjBool_iff _ _ _).1 h4) ((tileAdjBool_iff _ _ _).1 h5) rfl rfl rfl rfl rfl J hJ
      have hN2 : (⟨botCell, hk_bot.symm ▸ botStart_N2⟩ : ExpVert k) ∈ J ↔ (⟨botCell, hk_bot.symm ▸ botStart_R0 2⟩ : ExpVert k) ∈ J := by
        have hd : ∃ a b : Fin (tileCard .botStart), tileAdjBool .botStart (botStart_R0 2) a = true ∧
            tileAdjBool .botStart (botStart_R0 2) b = true ∧ tileAdjBool .botStart a b = true ∧
            tileAdjBool .botStart a botStart_N2 = true ∧ tileAdjBool .botStart b botStart_N2 = true := by decide
        rcases hd with ⟨a, b, h1, h2, h3, h4, h5⟩
        exact cell_diam_sync hk hw botCell hk_bot
          ((tileAdjBool_iff _ _ _).1 h1) ((tileAdjBool_iff _ _ _).1 h2) ((tileAdjBool_iff _ _ _).1 h3)
          ((tileAdjBool_iff _ _ _).1 h4) ((tileAdjBool_iff _ _ _).1 h5) rfl rfl rfl rfl rfl J hJ
      have hR0_top : ∀ r : Fin 3, (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) = ⟨rootCell, hk_top.symm ▸ topStart_R0 r⟩ := by
        intro r; have hgen : ∀ (t : TileKind) (h : t = .topStart), tileR0 t r = h.symm ▸ topStart_R0 r := fun t h => by subst h; rfl
        exact Sigma.ext rfl (heq_of_eq (hgen _ hk_top))
      have hR0_bot : ∀ r : Fin 3, (⟨botCell, tileR0 (expKind k botCell) r⟩ : ExpVert k) = ⟨botCell, hk_bot.symm ▸ botStart_R0 r⟩ := by
        intro r; have hgen : ∀ (t : TileKind) (h : t = .botStart), tileR0 t r = h.symm ▸ botStart_R0 r := fun t h => by subst h; rfl
        exact Sigma.ext rfl (heq_of_eq (hgen _ hk_bot))
      have hcast_heq : ∀ {t1 t2 : TileKind} (h : t1 = t2) (v : Fin (tileCard t2)), HEq (h.symm ▸ v : Fin (tileCard t1)) v := by
        intro t1 t2 h v; subst h; exact HEq.rfl
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨h2, h0⟩
        rw [hR0_bot 2] at h2; rw [hR0_top 0] at h0
        have vb : (planarExpGraph k hk).Adj ⟨botCell, hk_bot.symm ▸ botStart_N2⟩ ⟨rootCell, hk_top.symm ▸ topStart_S0⟩ :=
          expGraph_vBridge hk ⟨rfl, rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨hcast_heq hk_bot _, hcast_heq hk_top _⟩)⟩⟩
        exact hind (Finset.mem_coe.2 (hN2.2 h2)) (Finset.mem_coe.2 (hS0.2 h0)) (SimpleGraph.ne_of_adj _ vb) vb
      · rintro ⟨h2, h1⟩
        rw [hR0_bot 2] at h2; rw [hR0_top 1] at h1
        have htop1 : topStart_R0 1 = topStart_R01 := by decide
        have vb : (planarExpGraph k hk).Adj ⟨botCell, hk_bot.symm ▸ botStart_N1⟩ ⟨rootCell, hk_top.symm ▸ topStart_R01⟩ :=
          expGraph_vBridge hk ⟨rfl, rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨hcast_heq hk_bot _, hcast_heq hk_top _⟩)⟩⟩
        exact hind (Finset.mem_coe.2 (hN1.2 h2)) (Finset.mem_coe.2 (by rwa [← htop1])) (SimpleGraph.ne_of_adj _ vb) vb
      · rintro ⟨h0, h1⟩
        rw [hR0_bot 0] at h0; rw [hR0_top 1] at h1
        have hbot0' : botStart_R0 0 = botStart_R00 := by decide
        have vb : (planarExpGraph k hk).Adj ⟨botCell, hk_bot.symm ▸ botStart_R00⟩ ⟨rootCell, hk_top.symm ▸ topStart_S2⟩ :=
          expGraph_vBridge hk ⟨rfl, rfl, rfl, Or.inl ⟨rfl, Or.inl ⟨hcast_heq hk_bot _, hcast_heq hk_top _⟩⟩⟩
        exact hind (Finset.mem_coe.2 (by rwa [← hbot0'])) (Finset.mem_coe.2 (hS2.2 h1)) (SimpleGraph.ne_of_adj _ vb) vb
    obtain ⟨hs_cov, hs_uniq⟩ := tri_exact_cover hw (htri_R0 rootCell)
    obtain ⟨hd_cov, hd_uniq⟩ := tri_exact_cover hw (htri_R0 botCell)
    have iff_of_imp : ∀ (a b : ExpVert k),
        (∑ J ∈ univ.filter (fun J : Finset (ExpVert k) => a ∈ J), f.w J = 1) →
        (∑ J ∈ univ.filter (fun J : Finset (ExpVert k) => b ∈ J), f.w J = 1) →
        (∀ J : Finset (ExpVert k), f.w J ≠ 0 → a ∈ J → b ∈ J) →
        (∀ J : Finset (ExpVert k), f.w J ≠ 0 → (b ∈ J ↔ a ∈ J)) := by
      intro a b ha hb himp J hJ
      refine ⟨fun hbj => ?_, himp J hJ⟩
      by_contra haj
      have hsub : ∑ K ∈ univ.filter (fun K : Finset (ExpVert k) => a ∈ K), f.w K ≤
          ∑ K ∈ (univ.filter (fun K : Finset (ExpVert k) => b ∈ K)).erase J, f.w K := by
        have h1 : ∑ K ∈ univ.filter (fun K : Finset (ExpVert k) => a ∈ K), f.w K =
            ∑ K ∈ univ.filter (fun K : Finset (ExpVert k) => a ∈ K ∧ f.w K ≠ 0), f.w K := by
          rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun K _ => ?_
          by_cases h0 : f.w K = 0 <;> simp [h0]
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) (fun K _ _ => f.nonneg K)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
        exact Finset.mem_erase.2 ⟨fun heq => haj (heq ▸ hK.1),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, himp K hK.2 hK.1⟩⟩
      have hsp := Finset.add_sum_erase (univ.filter (fun K : Finset (ExpVert k) => b ∈ K)) f.w
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbj⟩)
      have hpos : 0 < f.w J := lt_of_le_of_ne (f.nonneg J) (Ne.symm hJ)
      linarith
    have h1_iff : ∀ J : Finset (ExpVert k), f.w J ≠ 0 →
        ((⟨botCell, tileR0 (expKind k botCell) 1⟩ : ExpVert k) ∈ J ↔ (⟨rootCell, tileR0 (expKind k rootCell) 1⟩ : ExpVert k) ∈ J) :=
      iff_of_imp _ _ (hs_cov 1) (hd_cov 1) fun J hJ hs1 => by
        obtain ⟨r, hdr, _⟩ := hd_uniq J hJ
        fin_cases r
        · exact absurd ⟨hdr, hs1⟩ (hdisj_start J hJ).2.2
        · exact hdr
        · exact absurd ⟨hdr, hs1⟩ (hdisj_start J hJ).2.1
    have h0_iff : ∀ J : Finset (ExpVert k), f.w J ≠ 0 →
        ((⟨botCell, tileR0 (expKind k botCell) 0⟩ : ExpVert k) ∈ J ↔ (⟨rootCell, tileR0 (expKind k rootCell) 0⟩ : ExpVert k) ∈ J) :=
      iff_of_imp _ _ (hs_cov 0) (hd_cov 0) fun J hJ hs0 => by
        obtain ⟨r, hdr, _⟩ := hd_uniq J hJ
        fin_cases r
        · exact hdr
        · have hs1 := (h1_iff J hJ).1 hdr
          have hind : (planarExpGraph k hk).IsIndepSet (J : Set (ExpVert k)) := by
            by_contra hn; exact hJ (f.indep J hn)
          exact absurd (htri_R0 rootCell 0 1 (by decide))
            (fun hadj => hind (Finset.mem_coe.2 hs0) (Finset.mem_coe.2 hs1) (SimpleGraph.ne_of_adj _ hadj) hadj)
        · exact absurd ⟨hdr, hs0⟩ (hdisj_start J hJ).1
    intro r; fin_cases r
    · exact h0_iff I hI
    · exact h1_iff I hI
    · obtain ⟨rs, hrs, hsu⟩ := hs_uniq I hI
      obtain ⟨rd, hrd, hdu⟩ := hd_uniq I hI
      constructor
      · intro hd2; have h1 : rd = 2 := (hdu 2 hd2).symm
        fin_cases rs
        · exact absurd (hdu 0 ((h0_iff I hI).2 hrs)) (by rw [h1]; decide)
        · exact absurd (hdu 1 ((h1_iff I hI).2 hrs)) (by rw [h1]; decide)
        · exact hrs
      · intro hs2; have h1 : rs = 2 := (hsu 2 hs2).symm
        fin_cases rd
        · exact absurd (hsu 0 ((h0_iff I hI).1 hrd)) (by rw [h1]; decide)
        · exact absurd (hsu 1 ((h1_iff I hI).1 hrd)) (by rw [h1]; decide)
        · exact hrd
  -- Induction on column `n < 5 * k + 2` for both rows `b ∈ {true, false}`!
  have hind_col : ∀ (n : ℕ) (hn : n < 5 * k + 2) (b : Bool) (r : Fin 3),
      let c : ExpCell k := (⟨n, hn⟩, b)
      ((⟨c, tileR0 (expKind k c) r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      ((⟨c, tileR1 (expKind k c) r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) := by
    intro n
    induction n with
    | zero =>
      intro hn b r
      cases b
      · have h0 := hbot0 r
        exact ⟨h0, (tile_rail_sync hk hw (⟨0, hn⟩, false) I hI).1 r |>.trans h0⟩
      · exact ⟨Iff.rfl, (tile_rail_sync hk hw rootCell I hI).1 r⟩
    | succ m ih =>
      intro hn b r
      have hm := (ih (by omega) b r).2
      have hst := hstep m hn b r
      have h0 := hst.trans hm
      exact ⟨h0, (tile_rail_sync hk hw (⟨m + 1, hn⟩, b) I hI).1 r |>.trans h0⟩
  intro ⟨⟨col, hcol⟩, b⟩ r
  exact hind_col col hcol b r

/-- Local leaf anchor `Rf` synchronization to `R1` inside every wire tile. -/
private lemma tile_Rf_sync {k : ℕ} (hk : 1 ≤ k) {f : FracColoring (planarExpGraph k hk)}
    (hw : f.weight = 3) (c : ExpCell k) (I : Finset (ExpVert k)) (hI : f.w I ≠ 0) :
    ∀ {t : TileKind} (hkt : expKind k c = t) (rf : Fin 3 → Fin (tileCard t)),
      (∃ m1 : Fin 3 → Fin (tileCard t),
        (∀ a b : Fin 3, a ≠ b → (tileGraph t).Adj (m1 a) (m1 b)) ∧
        (∀ a b : Fin 3, a ≠ b → (tileGraph t).Adj (rf a) (rf b)) ∧
        (tileGraph t).Adj (m1 0) (tileR1 t 1) ∧ (tileGraph t).Adj (m1 0) (tileR1 t 2) ∧ (tileGraph t).Adj (m1 1) (tileR1 t 2) ∧
        (∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
          (tileGraph t).Adj (rf l) (m1 i) ∧ (tileGraph t).Adj (rf l) (m1 j) ∧ (tileGraph t).Adj (rf i) (m1 j)) ∧
        (∀ x y : Fin 3, isVetoPair t (tileR1 t x) (tileR1 t y) = false) ∧
        (∀ x y : Fin 3, isVetoPair t (m1 x) (m1 y) = false) ∧
        (∀ x y : Fin 3, isVetoPair t (rf x) (rf y) = false) ∧
        (∀ x y : Fin 3, isVetoPair t (m1 x) (tileR1 t y) = false) ∧
        (∀ x y : Fin 3, isVetoPair t (rf x) (m1 y) = false)) →
      ∀ r : Fin 3, (⟨c, hkt.symm ▸ rf r⟩ : ExpVert k) ∈ I ↔ (⟨c, tileR1 (expKind k c) r⟩ : ExpVert k) ∈ I := by
  intro t hkt rf ⟨m1, hm1_tri, hrf_tri, h1, h2, h3, ⟨i, j, l, hij, hil, hjl, g1, g2, g3⟩, n1, n2, n3, n4, n5⟩
  have htri_R1 : ∀ a b : Fin 3, a ≠ b → (tileGraph t).Adj (tileR1 t a) (tileR1 t b) := by
    cases t <;> decide
  have s1 := cell_prop_sync hk hw c hkt (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide)
    htri_R1 hm1_tri h1 h2 h3 n1 n2 n4 I hI
  have s2 := cell_prop_sync hk hw c hkt hij hil hjl
    hm1_tri hrf_tri g1 g2 g3 n2 n3 n5 I hI
  intro r
  have s12 := (s2 r).trans (s1 r)
  have hR1 : (⟨c, tileR1 (expKind k c) r⟩ : ExpVert k) = ⟨c, hkt.symm ▸ tileR1 t r⟩ := by
    have hgen : ∀ (t0 : TileKind) (h : t0 = t), tileR1 t0 r = h.symm ▸ tileR1 t r := fun t0 h => by subst h; rfl
    exact Sigma.ext rfl (heq_of_eq (hgen _ hkt))
  rw [hR1]; exact s12

/-- Canonical representative vertex in `ExpVert k` for every `(t, r) : CoreTable k × Fin 3`. -/
def coreRep (k : ℕ) (hk : 1 ≤ k) : CoreTable k × Fin 3 → ExpVert k
  | (.root, r) => ⟨(⟨0, by omega⟩, true), tileR0 (expKind k (⟨0, by omega⟩, true)) r⟩
  | (.u i, r) =>
    if hlt : i.val < k then
      let c : ExpCell k := (⟨5 * i.val + 1, by omega⟩, true)
      if hi0 : i.val = 0 then
        ⟨c, (by simp [expKind, c, hi0, show k ≠ 0 by omega] : expKind k c = .topU0Veto).symm ▸ topU0Veto_W r⟩
      else
        ⟨c, (by simp [expKind, c, hi0, show i.val ≠ k by omega] : expKind k c = .topUFork).symm ▸ topUFork_W r⟩
    else
      let c : ExpCell k := (⟨5 * k + 1, by omega⟩, true)
      ⟨c, (by simp [expKind, c] : expKind k c = .topEndPin).symm ▸ topEndPin_W r⟩
  | (.za i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 2, by have := i.isLt; omega⟩, true)
    ⟨c, (by simp [expKind, c, show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega] : expKind k c = .topW2E0).symm ▸ topW2E0_W r⟩
  | (.a i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 3, by have := i.isLt; omega⟩, true)
    ⟨c, (by simp [expKind, c, show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega] : expKind k c = .topW1S0).symm ▸ topW1S0_W r⟩
  | (.v2 i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 4, by have := i.isLt; omega⟩, true)
    ⟨c, (by simp [expKind, c, show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega] : expKind k c = .topS1E1).symm ▸ topS1E1_W r⟩
  | (.zv i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 5, by have := i.isLt; omega⟩, true)
    ⟨c, (by simp [expKind, c, show 5 * i.val + 5 ≠ 5 * k + 1 by have := i.isLt; omega] : expKind k c = .topW2E0).symm ▸ topW2E0_W r⟩
  | (.zb i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 1, by have := i.isLt; omega⟩, false)
    ⟨c, (by simp [expKind, c, show i.val ≠ k by have := i.isLt; omega] : expKind k c = .topS2E0).symm ▸ topS2E0_W r⟩
  | (.b i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 2, by have := i.isLt; omega⟩, false)
    ⟨c, (by simp [expKind, c, show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega] : expKind k c = .topW1E0).symm ▸ topW1E0_W r⟩
  | (.sel i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 3, by have := i.isLt; omega⟩, false)
    ⟨c, (by simp [expKind, c, show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega] : expKind k c = .topSel).symm ▸ topSel_S r⟩
  | (.nv i, r) =>
    let c : ExpCell k := (⟨5 * i.val + 4, by have := i.isLt; omega⟩, false)
    ⟨c, (by simp [expKind, c, show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega] : expKind k c = .topW0S1).symm ▸ topW0S1_W r⟩

private lemma tileWireEast_cast {t1 t2 : TileKind} (h : t1 = t2) {v : Fin (tileCard t2)}
    (he : tileWireEast? t2 = some v) : tileWireEast? t1 = some (h.symm ▸ v) := by
  subst h; exact he

private lemma tileWireWest_cast {t1 t2 : TileKind} (h : t1 = t2) {v : Fin (tileCard t2)}
    (hw : tileWireWest? t2 = some v) : tileWireWest? t1 = some (h.symm ▸ v) := by
  subst h; exact hw

private lemma tileWireVert_cast {t1 t2 : TileKind} (h : t1 = t2) {v : Fin (tileCard t2)}
    (hv : tileWireVert? t2 = some v) : tileWireVert? t1 = some (h.symm ▸ v) := by
  subst h; exact hv

/-- **Compulsory event bound on `planarExpGraph k`**: every optimal (weight-3) fractional coloring
of `planarExpGraph k` places event mass at least `1 / 2 ^ k` on `{expVetoU}` and `{expVetoV}`! -/
theorem planarExpGraph_compulsory (k : ℕ) (hk : 1 ≤ k)
    (f : FracColoring (planarExpGraph k hk)) (hf : f.weight = fracChromaticNumber (planarExpGraph k hk)) :
    (1 : ℝ) / 2 ^ k ≤ eventMass f.w {expVetoU k hk} {expVetoV k hk} := by
  rw [planarExpGraph_chi_eq_three k hk] at hf
  -- Sync of leaf anchor `Rf` inside every wire tile (covering both 2-hop and 3-hop tiles)
  have hRf_all : ∀ (c : ExpCell k) (I : Finset (ExpVert k)) (hI : f.w I ≠ 0),
      let rootCell : ExpCell k := (⟨0, by omega⟩, true)
      (∀ (h : expKind k c = .topU0Veto) (r : Fin 3), (⟨c, h.symm ▸ topU0Veto_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topUFork) (r : Fin 3), (⟨c, h.symm ▸ topUFork_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topW2E0) (r : Fin 3), (⟨c, h.symm ▸ topW2E0_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topS2E0) (r : Fin 3), (⟨c, h.symm ▸ topS2E0_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topW1S0) (r : Fin 3), (⟨c, h.symm ▸ topW1S0_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topW1E0) (r : Fin 3), (⟨c, h.symm ▸ topW1E0_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topW0S1) (r : Fin 3), (⟨c, h.symm ▸ topW0S1_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topS1E1) (r : Fin 3), (⟨c, h.symm ▸ topS1E1_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) ∧
      (∀ (h : expKind k c = .topEndPin) (r : Fin 3), (⟨c, h.symm ▸ topEndPin_Rf r⟩ : ExpVert k) ∈ I ↔ (⟨rootCell, tileR0 (expKind k rootCell) r⟩ : ExpVert k) ∈ I) := by
    intro c I hI
    have hanc := (exp_all_anchors_sync hk hf I hI c)
    -- 2-hop helper for L0 → L1 = Rf
    have hop2 : ∀ {t : TileKind} (hkt : expKind k c = t) (m1 rf : Fin 3 → Fin (tileCard t)),
        (∀ a b : Fin 3, a ≠ b → tileAdjBool t (m1 a) (m1 b) = true) →
        (∀ a b : Fin 3, a ≠ b → tileAdjBool t (rf a) (rf b) = true) →
        tileAdjBool t (m1 0) (tileR1 t 1) = true → tileAdjBool t (m1 0) (tileR1 t 2) = true → tileAdjBool t (m1 1) (tileR1 t 2) = true →
        (∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
          tileAdjBool t (rf l) (m1 i) = true ∧ tileAdjBool t (rf l) (m1 j) = true ∧ tileAdjBool t (rf i) (m1 j) = true) →
        (∀ x y : Fin 3, isVetoPair t (tileR1 t x) (tileR1 t y) = false) →
        (∀ x y : Fin 3, isVetoPair t (m1 x) (m1 y) = false) →
        (∀ x y : Fin 3, isVetoPair t (rf x) (rf y) = false) →
        (∀ x y : Fin 3, isVetoPair t (m1 x) (tileR1 t y) = false) →
        (∀ x y : Fin 3, isVetoPair t (rf x) (m1 y) = false) →
        ∀ r : Fin 3, (⟨c, hkt.symm ▸ rf r⟩ : ExpVert k) ∈ I ↔ (⟨(⟨0, by omega⟩, true), tileR0 (expKind k (⟨0, by omega⟩, true)) r⟩ : ExpVert k) ∈ I := by
      intro t hkt m1 rf h1 h2 h3 h4 h5 ⟨i, j, l, hij, hil, hjl, g1, g2, g3⟩ n1 n2 n3 n4 n5 r
      exact (tile_Rf_sync hk hf c I hI hkt rf ⟨m1, fun a b hab => (tileAdjBool_iff _ _ _).1 (h1 a b hab),
        fun a b hab => (tileAdjBool_iff _ _ _).1 (h2 a b hab),
        (tileAdjBool_iff _ _ _).1 h3, (tileAdjBool_iff _ _ _).1 h4, (tileAdjBool_iff _ _ _).1 h5,
        ⟨i, j, l, hij, hil, hjl, (tileAdjBool_iff _ _ _).1 g1, (tileAdjBool_iff _ _ _).1 g2, (tileAdjBool_iff _ _ _).1 g3⟩,
        n1, n2, n3, n4, n5⟩ r).trans (hanc r).2
    -- 3-hop helper for L0 → L1 → L2 = Rf (for topW1S0, topW1E0)
    have hop3 : ∀ {t : TileKind} (hkt : expKind k c = t) (m1 m2 rf : Fin 3 → Fin (tileCard t)),
        (∀ a b : Fin 3, a ≠ b → tileAdjBool t (m1 a) (m1 b) = true) →
        (∀ a b : Fin 3, a ≠ b → tileAdjBool t (m2 a) (m2 b) = true) →
        (∀ a b : Fin 3, a ≠ b → tileAdjBool t (rf a) (rf b) = true) →
        tileAdjBool t (m1 0) (tileR1 t 1) = true → tileAdjBool t (m1 0) (tileR1 t 2) = true → tileAdjBool t (m1 1) (tileR1 t 2) = true →
        tileAdjBool t (m2 2) (m1 0) = true → tileAdjBool t (m2 2) (m1 1) = true → tileAdjBool t (m2 0) (m1 1) = true →
        tileAdjBool t (rf 1) (m2 2) = true → tileAdjBool t (rf 1) (m2 0) = true → tileAdjBool t (rf 2) (m2 0) = true →
        (∀ x y : Fin (tileCard t), isVetoPair t x y = false) →
        ∀ r : Fin 3, (⟨c, hkt.symm ▸ rf r⟩ : ExpVert k) ∈ I ↔ (⟨(⟨0, by omega⟩, true), tileR0 (expKind k (⟨0, by omega⟩, true)) r⟩ : ExpVert k) ∈ I := by
      intro t hkt m1 m2 rf h1 h2 h3 a1 a2 a3 b1 b2 b3 c1 c2 c3 hnv r
      have htri_R1 : ∀ a b : Fin 3, a ≠ b → (tileGraph t).Adj (tileR1 t a) (tileR1 t b) := by cases t <;> decide
      have s1 := cell_prop_sync hk hf c hkt (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide)
        htri_R1 (fun a b hab => (tileAdjBool_iff _ _ _).1 (h1 a b hab))
        ((tileAdjBool_iff _ _ _).1 a1) ((tileAdjBool_iff _ _ _).1 a2) ((tileAdjBool_iff _ _ _).1 a3)
        (fun _ _ => hnv _ _) (fun _ _ => hnv _ _) (fun _ _ => hnv _ _) I hI r
      have s2 := cell_prop_sync hk hf c hkt (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
        (fun a b hab => (tileAdjBool_iff _ _ _).1 (h1 a b hab))
        (fun a b hab => (tileAdjBool_iff _ _ _).1 (h2 a b hab))
        ((tileAdjBool_iff _ _ _).1 b1) ((tileAdjBool_iff _ _ _).1 b2) ((tileAdjBool_iff _ _ _).1 b3)
        (fun _ _ => hnv _ _) (fun _ _ => hnv _ _) (fun _ _ => hnv _ _) I hI r
      have s3 := cell_prop_sync hk hf c hkt (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide)
        (fun a b hab => (tileAdjBool_iff _ _ _).1 (h2 a b hab))
        (fun a b hab => (tileAdjBool_iff _ _ _).1 (h3 a b hab))
        ((tileAdjBool_iff _ _ _).1 c1) ((tileAdjBool_iff _ _ _).1 c2) ((tileAdjBool_iff _ _ _).1 c3)
        (fun _ _ => hnv _ _) (fun _ _ => hnv _ _) (fun _ _ => hnv _ _) I hI r
      have s123 := (s3.trans s2).trans s1
      have sr : (⟨c, hkt.symm ▸ tileR1 t r⟩ : ExpVert k) = ⟨c, tileR1 (expKind k c) r⟩ := by cases hkt; rfl
      rw [sr] at s123; exact s123.trans (hanc r).2
    refine ⟨fun h => hop2 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topU0Veto_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fun h => hop2 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topUFork_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fun h => hop2 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topW2E0_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fun h => hop2 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topS2E0_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fun h => hop3 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) (fun | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩) topW1S0_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ => rfl),
      fun h => hop3 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) (fun | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩) topW1E0_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ => rfl),
      fun h => hop2 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topW0S1_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fun h => hop2 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topS1E1_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fun h => hop2 h (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topEndPin_Rf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  -- Fork diamond syncs: `XS ↔ X 1`, `XE ↔ X 1` in `topU0Veto`, `topUFork`, `topS1E1`!
  have hfork_sync : ∀ (c : ExpCell k) (I : Finset (ExpVert k)) (hI : f.w I ≠ 0),
      (∀ h : expKind k c = .topU0Veto,
        ((⟨c, h.symm ▸ topU0Veto_XS⟩ : ExpVert k) ∈ I ↔ (⟨c, h.symm ▸ topU0Veto_W 1⟩ : ExpVert k) ∈ I) ∧
        ((⟨c, h.symm ▸ topU0Veto_XE⟩ : ExpVert k) ∈ I ↔ (⟨c, h.symm ▸ topU0Veto_W 1⟩ : ExpVert k) ∈ I)) ∧
      (∀ h : expKind k c = .topUFork,
        ((⟨c, h.symm ▸ topUFork_XS⟩ : ExpVert k) ∈ I ↔ (⟨c, h.symm ▸ topUFork_W 1⟩ : ExpVert k) ∈ I) ∧
        ((⟨c, h.symm ▸ topUFork_XE⟩ : ExpVert k) ∈ I ↔ (⟨c, h.symm ▸ topUFork_W 1⟩ : ExpVert k) ∈ I)) ∧
      (∀ h : expKind k c = .topS1E1,
        ((⟨c, h.symm ▸ topS1E1_XE⟩ : ExpVert k) ∈ I ↔ (⟨c, h.symm ▸ topS1E1_W 1⟩ : ExpVert k) ∈ I)) := by
    intro c I hI
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
    · have hd : ∃ a b : Fin (tileCard .topU0Veto), tileAdjBool .topU0Veto (topU0Veto_W 1) a = true ∧
          tileAdjBool .topU0Veto (topU0Veto_W 1) b = true ∧ tileAdjBool .topU0Veto a b = true ∧
          tileAdjBool .topU0Veto a topU0Veto_XS = true ∧ tileAdjBool .topU0Veto b topU0Veto_XS = true ∧
          isVetoPair .topU0Veto (topU0Veto_W 1) a = false ∧ isVetoPair .topU0Veto (topU0Veto_W 1) b = false ∧
          isVetoPair .topU0Veto a b = false ∧ isVetoPair .topU0Veto a topU0Veto_XS = false ∧ isVetoPair .topU0Veto b topU0Veto_XS = false := by decide
      rcases hd with ⟨a, b, d1, d2, d3, d4, d5, n1, n2, n3, n4, n5⟩
      exact cell_diam_sync hk hf c h ((tileAdjBool_iff _ _ _).1 d1) ((tileAdjBool_iff _ _ _).1 d2)
        ((tileAdjBool_iff _ _ _).1 d3) ((tileAdjBool_iff _ _ _).1 d4) ((tileAdjBool_iff _ _ _).1 d5) n1 n2 n3 n4 n5 I hI
    · have hd : ∃ a b : Fin (tileCard .topU0Veto), tileAdjBool .topU0Veto (topU0Veto_W 1) a = true ∧
          tileAdjBool .topU0Veto (topU0Veto_W 1) b = true ∧ tileAdjBool .topU0Veto a b = true ∧
          tileAdjBool .topU0Veto a topU0Veto_XE = true ∧ tileAdjBool .topU0Veto b topU0Veto_XE = true ∧
          isVetoPair .topU0Veto (topU0Veto_W 1) a = false ∧ isVetoPair .topU0Veto (topU0Veto_W 1) b = false ∧
          isVetoPair .topU0Veto a b = false ∧ isVetoPair .topU0Veto a topU0Veto_XE = false ∧ isVetoPair .topU0Veto b topU0Veto_XE = false := by decide
      rcases hd with ⟨a, b, d1, d2, d3, d4, d5, n1, n2, n3, n4, n5⟩
      exact cell_diam_sync hk hf c h ((tileAdjBool_iff _ _ _).1 d1) ((tileAdjBool_iff _ _ _).1 d2)
        ((tileAdjBool_iff _ _ _).1 d3) ((tileAdjBool_iff _ _ _).1 d4) ((tileAdjBool_iff _ _ _).1 d5) n1 n2 n3 n4 n5 I hI
    · have hd : ∃ a b : Fin (tileCard .topUFork), tileAdjBool .topUFork (topUFork_W 1) a = true ∧
          tileAdjBool .topUFork (topUFork_W 1) b = true ∧ tileAdjBool .topUFork a b = true ∧
          tileAdjBool .topUFork a topUFork_XS = true ∧ tileAdjBool .topUFork b topUFork_XS = true := by decide
      rcases hd with ⟨a, b, d1, d2, d3, d4, d5⟩
      exact cell_diam_sync hk hf c h ((tileAdjBool_iff _ _ _).1 d1) ((tileAdjBool_iff _ _ _).1 d2)
        ((tileAdjBool_iff _ _ _).1 d3) ((tileAdjBool_iff _ _ _).1 d4) ((tileAdjBool_iff _ _ _).1 d5) rfl rfl rfl rfl rfl I hI
    · have hd : ∃ a b : Fin (tileCard .topUFork), tileAdjBool .topUFork (topUFork_W 1) a = true ∧
          tileAdjBool .topUFork (topUFork_W 1) b = true ∧ tileAdjBool .topUFork a b = true ∧
          tileAdjBool .topUFork a topUFork_XE = true ∧ tileAdjBool .topUFork b topUFork_XE = true := by decide
      rcases hd with ⟨a, b, d1, d2, d3, d4, d5⟩
      exact cell_diam_sync hk hf c h ((tileAdjBool_iff _ _ _).1 d1) ((tileAdjBool_iff _ _ _).1 d2)
        ((tileAdjBool_iff _ _ _).1 d3) ((tileAdjBool_iff _ _ _).1 d4) ((tileAdjBool_iff _ _ _).1 d5) rfl rfl rfl rfl rfl I hI
    · have hd : ∃ a b : Fin (tileCard .topS1E1), tileAdjBool .topS1E1 (topS1E1_W 1) a = true ∧
          tileAdjBool .topS1E1 (topS1E1_W 1) b = true ∧ tileAdjBool .topS1E1 a b = true ∧
          tileAdjBool .topS1E1 a topS1E1_XE = true ∧ tileAdjBool .topS1E1 b topS1E1_XE = true := by decide
      rcases hd with ⟨a, b, d1, d2, d3, d4, d5⟩
      exact cell_diam_sync hk hf c h ((tileAdjBool_iff _ _ _).1 d1) ((tileAdjBool_iff _ _ _).1 d2)
        ((tileAdjBool_iff _ _ _).1 d3) ((tileAdjBool_iff _ _ _).1 d4) ((tileAdjBool_iff _ _ _).1 d5) rfl rfl rfl rfl rfl I hI
  -- Restriction map `res I := univ.filter (fun p => coreRep k hk p ∈ I)`
  let res : Finset (ExpVert k) → Finset (CoreTable k × Fin 3) :=
    fun I => univ.filter (fun p => coreRep k hk p ∈ I)
  -- Every supported `I` restricts to an independent set of `(coverCore k).graph`!
  have hres_indep : ∀ I : Finset (ExpVert k), f.w I ≠ 0 → (coverCore k).graph.IsIndepSet ((res I : Finset _) : Set _) := by
    intro I hI
    have hind : (planarExpGraph k hk).IsIndepSet (I : Set (ExpVert k)) := by
      by_contra hn; exact hI (f.indep I hn)
    have hno_edge : ∀ p q : CoreTable k × Fin 3, coreRep k hk p ∈ I → coreRep k hk q ∈ I →
        ¬(coverCore k).graph.Adj p q := by
      -- Prove directed conflicts never hold for both endpoints in `I`
      have hdir_no : ∀ p q : CoreTable k × Fin 3, coreRep k hk p ∈ I → coreRep k hk q ∈ I →
          ¬coverDirConflict p q := by
        intro p q hp hq hconf
        rcases hconf with ⟨hpr, hqw, hq2⟩ | ⟨hpr, hqu⟩ | ⟨i, hstep⟩
        · -- (1) Anchor-wire prism conflict `(.root, r) -- (w, r + 2)`
          rcases p with ⟨pt, pr⟩; rcases q with ⟨qt, qr⟩; dsimp at hpr hqw hq2; subst hpr; subst hq2
          have hrf_adj : ∀ (t : TileKind) (c : ExpCell k) (hkt : expKind k c = t)
              (rf w : Fin 3 → Fin (tileCard t)),
              (∀ r : Fin 3, (⟨c, hkt.symm ▸ rf r⟩ : ExpVert k) ∈ I ↔ (⟨(⟨0, by omega⟩, true), tileR0 (expKind k (⟨0, by omega⟩, true)) r⟩ : ExpVert k) ∈ I) →
              (∀ r : Fin 3, tileAdjBool t (rf r) (w (r + 2)) = true) →
              (∀ r : Fin 3, isVetoPair t (rf r) (w (r + 2)) = false) →
              (⟨c, hkt.symm ▸ w (pr + 2)⟩ : ExpVert k) ∈ I → False := by
            intro t c hkt rf w hsync hadj hnv hw_mem
            have hrf_mem : (⟨c, hkt.symm ▸ rf pr⟩ : ExpVert k) ∈ I := (hsync pr).2 (by simpa [coreRep] using hp)
            have he : (planarExpGraph k hk).Adj ⟨c, hkt.symm ▸ rf pr⟩ ⟨c, hkt.symm ▸ w (pr + 2)⟩ := by
              apply expGraph_intra_ne_veto hk
              · cases hkt; exact (tileAdjBool_iff _ _ _).1 (hadj pr)
              · cases hkt; exact hnv pr
            exact hind (Finset.mem_coe.2 hrf_mem) (Finset.mem_coe.2 hw_mem) (SimpleGraph.ne_of_adj _ he) he
          cases qt with
          | root => cases hqw
          | sel _ => cases hqw
          | u i =>
            dsimp [coreRep] at hq
            by_cases hlt : i.val < k
            · simp only [hlt, ↓reduceDIte] at hq
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte] at hq
                have hku : expKind k (⟨5 * i.val + 1, by omega⟩, true) = .topU0Veto := by
                  simp [expKind, hi0, show k ≠ 0 by omega]
                exact hrf_adj .topU0Veto _ hku topU0Veto_Rf topU0Veto_W
                  ((hRf_all _ I hI).1 hku) (by decide) (by decide) hq
              · simp only [hi0, ↓reduceDIte] at hq
                have hku : expKind k (⟨5 * i.val + 1, by omega⟩, true) = .topUFork := by
                  simp [expKind, hi0, show i.val ≠ k by omega]
                exact hrf_adj .topUFork _ hku topUFork_Rf topUFork_W
                  ((hRf_all _ I hI).2.1 hku) (by decide) (by decide) hq
            · simp only [hlt, ↓reduceDIte] at hq
              have hke : expKind k (⟨5 * k + 1, by omega⟩, true) = .topEndPin := by simp [expKind]
              exact hrf_adj .topEndPin _ hke topEndPin_Rf topEndPin_W
                ((hRf_all _ I hI).2.2.2.2.2.2.2.2 hke) (by decide) (by decide) hq
          | za i =>
            have hkt : expKind k (⟨5 * i.val + 2, by have := i.isLt; omega⟩, true) = .topW2E0 := by
              simp [expKind, show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]
            exact hrf_adj .topW2E0 _ hkt topW2E0_Rf topW2E0_W ((hRf_all _ I hI).2.2.1 hkt) (by decide) (by decide) hq
          | a i =>
            have hkt : expKind k (⟨5 * i.val + 3, by have := i.isLt; omega⟩, true) = .topW1S0 := by
              simp [expKind, show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]
            exact hrf_adj .topW1S0 _ hkt topW1S0_Rf topW1S0_W ((hRf_all _ I hI).2.2.2.2.1 hkt) (by decide) (by decide) hq
          | v2 i =>
            have hkt : expKind k (⟨5 * i.val + 4, by have := i.isLt; omega⟩, true) = .topS1E1 := by
              simp [expKind, show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]
            exact hrf_adj .topS1E1 _ hkt topS1E1_Rf topS1E1_W ((hRf_all _ I hI).2.2.2.2.2.2.2.1 hkt) (by decide) (by decide) hq
          | zv i =>
            have hkt : expKind k (⟨5 * i.val + 5, by have := i.isLt; omega⟩, true) = .topW2E0 := by
              simp [expKind, show 5 * i.val + 5 ≠ 5 * k + 1 by have := i.isLt; omega]
            exact hrf_adj .topW2E0 _ hkt topW2E0_Rf topW2E0_W ((hRf_all _ I hI).2.2.1 hkt) (by decide) (by decide) hq
          | zb i =>
            have hkt : expKind k (⟨5 * i.val + 1, by have := i.isLt; omega⟩, false) = .topS2E0 := by
              simp [expKind, show i.val ≠ k by have := i.isLt; omega]
            exact hrf_adj .topS2E0 _ hkt topS2E0_Rf topS2E0_W ((hRf_all _ I hI).2.2.2.1 hkt) (by decide) (by decide) hq
          | b i =>
            have hkt : expKind k (⟨5 * i.val + 2, by have := i.isLt; omega⟩, false) = .topW1E0 := by
              simp [expKind, show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]
            exact hrf_adj .topW1E0 _ hkt topW1E0_Rf topW1E0_W ((hRf_all _ I hI).2.2.2.2.2.1 hkt) (by decide) (by decide) hq
          | nv i =>
            have hkt : expKind k (⟨5 * i.val + 4, by have := i.isLt; omega⟩, false) = .topW0S1 := by
              simp [expKind, show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]
            exact hrf_adj .topW0S1 _ hkt topW0S1_Rf topW0S1_W ((hRf_all _ I hI).2.2.2.2.2.2.1 hkt) (by decide) (by decide) hq
        · -- (2) Pin `(.root, 0) -- (.u k, 0)` inside `topEndPin`
          subst hpr; subst hqu
          dsimp [coreRep] at hq
          simp only [lt_self_iff_false, ↓reduceDIte] at hq
          let cEnd : ExpCell k := (⟨5 * k + 1, by omega⟩, true)
          have hke : expKind k cEnd = .topEndPin := by simp [expKind, cEnd]
          have hrf0 : (⟨cEnd, hke.symm ▸ topEndPin_Rf 0⟩ : ExpVert k) ∈ I :=
            ((hRf_all cEnd I hI).2.2.2.2.2.2.2.2 hke 0).2 (by simpa [coreRep] using hp)
          have hadj : (planarExpGraph k hk).Adj ⟨cEnd, hke.symm ▸ topEndPin_Rf 0⟩ ⟨cEnd, hke.symm ▸ topEndPin_W 0⟩ := by
            have hgen : ∀ (t : TileKind) (h : t = .topEndPin),
                (tileGraph t).Adj (h.symm ▸ topEndPin_Rf 0) (h.symm ▸ topEndPin_W 0) ∧
                isVetoPair t (h.symm ▸ topEndPin_Rf 0) (h.symm ▸ topEndPin_W 0) = false := fun t h => by subst h; decide
            exact expGraph_intra_ne_veto hk (hgen _ hke).1 (hgen _ hke).2
          exact hind (Finset.mem_coe.2 hrf0) (Finset.mem_coe.2 hq) (SimpleGraph.ne_of_adj _ hadj) hadj
        · -- (3) The 10 per-step covering constraints for `i : Fin k`!
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- (a i, 1) -- (za i, 0): H-bridge (5i+2, true) → (5i+3, true)
            have hb : (planarExpGraph k hk).Adj (coreRep k hk (.za i, 0)) (coreRep k hk (.a i, 1)) := by
              apply expGraph_hBridge hk
              refine ⟨rfl, by dsimp [coreRep], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
              · dsimp only [coreRep]
                exact tileWireEast_cast (by unfold expKind; simp [show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
              · dsimp only [coreRep]
                exact tileWireWest_cast (by unfold expKind; simp [show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
            exact hind (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ hb) hb
          · -- (za i, 2) -- (u i, 1): H-bridge (5i+1, true) XE → (5i+2, true) X2
            let cu : ExpCell k := (⟨5 * i.val + 1, by have := i.isLt; omega⟩, true)
            dsimp [coreRep] at hq; simp only [i.isLt, ↓reduceDIte] at hq
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceDIte] at hq
              have hku : expKind k cu = .topU0Veto := by simp [expKind, cu, hi0, show k ≠ 0 by omega]
              have hxe : (⟨cu, hku.symm ▸ topU0Veto_XE⟩ : ExpVert k) ∈ I := ((hfork_sync cu I hI).1 hku).2.2 hq
              have hb : (planarExpGraph k hk).Adj ⟨cu, hku.symm ▸ topU0Veto_XE⟩ (coreRep k hk (.za i, 2)) := by
                apply expGraph_hBridge hk
                refine ⟨rfl, by dsimp [cu, coreRep], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
                · exact tileWireEast_cast hku rfl
                · dsimp only [coreRep]
                  exact tileWireWest_cast (by unfold expKind; simp [show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
              exact hind (Finset.mem_coe.2 hxe) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ hb) hb
            · simp only [hi0, ↓reduceDIte] at hq
              have hku : expKind k cu = .topUFork := by
                simp [expKind, cu, hi0, show i.val ≠ k by have := i.isLt; omega]
              have hxe : (⟨cu, hku.symm ▸ topUFork_XE⟩ : ExpVert k) ∈ I := ((hfork_sync cu I hI).2.1 hku).2.2 hq
              have hb : (planarExpGraph k hk).Adj ⟨cu, hku.symm ▸ topUFork_XE⟩ (coreRep k hk (.za i, 2)) := by
                apply expGraph_hBridge hk
                refine ⟨rfl, by dsimp [cu, coreRep], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
                · exact tileWireEast_cast hku rfl
                · dsimp only [coreRep]
                  exact tileWireWest_cast (by unfold expKind; simp [show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
              exact hind (Finset.mem_coe.2 hxe) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ hb) hb
          · -- (b i, 1) -- (zb i, 0): H-bridge (5i+1, false) → (5i+2, false)
            have hb : (planarExpGraph k hk).Adj (coreRep k hk (.zb i, 0)) (coreRep k hk (.b i, 1)) := by
              apply expGraph_hBridge hk
              refine ⟨rfl, by dsimp [coreRep], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
              · dsimp only [coreRep]
                exact tileWireEast_cast (by unfold expKind; simp [show i.val ≠ k by have := i.isLt; omega]) rfl
              · dsimp only [coreRep]
                exact tileWireWest_cast (by unfold expKind; simp [show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
            exact hind (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ hb) hb
          · -- (zb i, 2) -- (u i, 1): V-bridge (5i+1, false) X2 → (5i+1, true) XS
            let cu : ExpCell k := (⟨5 * i.val + 1, by have := i.isLt; omega⟩, true)
            dsimp [coreRep] at hq; simp only [i.isLt, ↓reduceDIte] at hq
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceDIte] at hq
              have hku : expKind k cu = .topU0Veto := by simp [expKind, cu, hi0, show k ≠ 0 by omega]
              have hxs : (⟨cu, hku.symm ▸ topU0Veto_XS⟩ : ExpVert k) ∈ I := ((hfork_sync cu I hI).1 hku).1.2 hq
              have vb : (planarExpGraph k hk).Adj (coreRep k hk (.zb i, 2)) ⟨cu, hku.symm ▸ topU0Veto_XS⟩ := by
                apply expGraph_vBridge hk
                refine ⟨rfl, rfl, rfl, Or.inr ⟨by dsimp [coreRep]; omega, ?_, ?_⟩⟩
                · dsimp only [coreRep]
                  exact tileWireVert_cast (by unfold expKind; simp [show i.val ≠ k by have := i.isLt; omega]) rfl
                · exact tileWireVert_cast hku rfl
              exact hind (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hxs) (SimpleGraph.ne_of_adj _ vb) vb
            · simp only [hi0, ↓reduceDIte] at hq
              have hku : expKind k cu = .topUFork := by
                simp [expKind, cu, hi0, show i.val ≠ k by have := i.isLt; omega]
              have hxs : (⟨cu, hku.symm ▸ topUFork_XS⟩ : ExpVert k) ∈ I := ((hfork_sync cu I hI).2.1 hku).1.2 hq
              have vb : (planarExpGraph k hk).Adj (coreRep k hk (.zb i, 2)) ⟨cu, hku.symm ▸ topUFork_XS⟩ := by
                apply expGraph_vBridge hk
                refine ⟨rfl, rfl, rfl, Or.inr ⟨by dsimp [coreRep]; omega, ?_, ?_⟩⟩
                · dsimp only [coreRep]
                  exact tileWireVert_cast (by unfold expKind; simp [show i.val ≠ k by have := i.isLt; omega]) rfl
                · exact tileWireVert_cast hku rfl
              exact hind (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hxs) (SimpleGraph.ne_of_adj _ vb) vb
          · -- (u (i.succ), 1) -- (zv i, 0): H-bridge (5i+5, true) → (5i+6, true)
            have hb : (planarExpGraph k hk).Adj (coreRep k hk (.zv i, 0)) (coreRep k hk (.u i.succ, 1)) := by
              apply expGraph_hBridge hk
              by_cases hlt : i.val + 1 < k
              · let cnext : ExpCell k := (⟨5 * (i.val + 1) + 1, by omega⟩, true)
                have hkn : expKind k cnext = .topUFork := by
                  simp [expKind, cnext, show i.val + 1 ≠ k by omega]
                have hu_eq : coreRep k hk (.u i.succ, 1) = ⟨cnext, hkn.symm ▸ (topUFork_W 1 : Fin (tileCard .topUFork))⟩ := by
                  unfold coreRep; simp only [Fin.val_succ, hlt, ↓reduceDIte, show i.val + 1 ≠ 0 by omega]; rfl
                rw [hu_eq]
                refine ⟨rfl, by dsimp [coreRep, cnext]; omega, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
                · dsimp only [coreRep]
                  exact tileWireEast_cast (by unfold expKind; simp [show 5 * i.val + 5 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
                · exact tileWireWest_cast hkn rfl
              · let cend : ExpCell k := (⟨5 * k + 1, by omega⟩, true)
                have hke : expKind k cend = .topEndPin := by simp [expKind, cend]
                have hu_eq : coreRep k hk (.u i.succ, 1) = ⟨cend, hke.symm ▸ (topEndPin_W 1 : Fin (tileCard .topEndPin))⟩ := by
                  unfold coreRep; simp only [Fin.val_succ, hlt, ↓reduceDIte]; rfl
                rw [hu_eq]
                refine ⟨rfl, by dsimp [coreRep, cend]; have := i.isLt; omega, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
                · dsimp only [coreRep]
                  exact tileWireEast_cast (by unfold expKind; simp [show 5 * i.val + 5 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
                · exact tileWireWest_cast hke rfl
            exact hind (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ hb) hb
          · -- (zv i, 2) -- (v2 i, 1): H-bridge (5i+4, true) XE → (5i+5, true) X2
            let cv : ExpCell k := (⟨5 * i.val + 4, by have := i.isLt; omega⟩, true)
            have hkv : expKind k cv = .topS1E1 := by
              simp [expKind, cv, show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]
            have hxe : (⟨cv, hkv.symm ▸ topS1E1_XE⟩ : ExpVert k) ∈ I := ((hfork_sync cv I hI).2.2 hkv).2 hq
            have hb : (planarExpGraph k hk).Adj ⟨cv, hkv.symm ▸ topS1E1_XE⟩ (coreRep k hk (.zv i, 2)) := by
              apply expGraph_hBridge hk
              refine ⟨rfl, by dsimp [cv, coreRep], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
              · exact tileWireEast_cast hkv rfl
              · dsimp only [coreRep]
                exact tileWireWest_cast (by unfold expKind; simp [show 5 * i.val + 5 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
            exact hind (Finset.mem_coe.2 hxe) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ hb) hb
          · -- (v2 i, 1) -- (nv i, 1): V-bridge (5i+4, false) → (5i+4, true)
            have vb : (planarExpGraph k hk).Adj (coreRep k hk (.nv i, 1)) (coreRep k hk (.v2 i, 1)) := by
              apply expGraph_vBridge hk
              refine ⟨rfl, rfl, rfl, Or.inr ⟨by dsimp [coreRep]; omega, ?_, ?_⟩⟩
              · dsimp only [coreRep]
                exact tileWireVert_cast (by unfold expKind; simp [show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
              · dsimp only [coreRep]
                exact tileWireVert_cast (by unfold expKind; simp [show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
            exact hind (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ vb) vb
          · -- (sel i, 0) -- (a i, 0): V-bridge (5i+3, false) → (5i+3, true)
            have vb : (planarExpGraph k hk).Adj (coreRep k hk (.sel i, 0)) (coreRep k hk (.a i, 0)) := by
              apply expGraph_vBridge hk
              refine ⟨rfl, rfl, rfl, Or.inr ⟨by dsimp [coreRep]; omega, ?_, ?_⟩⟩
              · dsimp only [coreRep]
                exact tileWireVert_cast (by unfold expKind; simp [show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
              · dsimp only [coreRep]
                exact tileWireVert_cast (by unfold expKind; simp [show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
            exact hind (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) (SimpleGraph.ne_of_adj _ vb) vb
          · -- (sel i, 1) -- (b i, 0): H-bridge (5i+2, false) → (5i+3, false)
            have hb : (planarExpGraph k hk).Adj (coreRep k hk (.b i, 0)) (coreRep k hk (.sel i, 1)) := by
              apply expGraph_hBridge hk
              refine ⟨rfl, by dsimp [coreRep], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
              · dsimp only [coreRep]
                exact tileWireEast_cast (by unfold expKind; simp [show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
              · dsimp only [coreRep]
                exact tileWireWest_cast (by unfold expKind; simp [show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
            exact hind (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hp) (SimpleGraph.ne_of_adj _ hb) hb
          · -- (sel i, 2) -- (nv i, 0): H-bridge (5i+3, false) → (5i+4, false)
            have hb : (planarExpGraph k hk).Adj (coreRep k hk (.sel i, 2)) (coreRep k hk (.nv i, 0)) := by
              apply expGraph_hBridge hk
              refine ⟨rfl, by dsimp [coreRep], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
              · dsimp only [coreRep]
                exact tileWireEast_cast (by unfold expKind; simp [show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
              · dsimp only [coreRep]
                exact tileWireWest_cast (by unfold expKind; simp [show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]) rfl
            exact hind (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) (SimpleGraph.ne_of_adj _ hb) hb
      intro p q hp hq hadj
      have hsame_no : ∀ (pt : CoreTable k) (pr qr : Fin 3), pr ≠ qr →
          coreRep k hk (pt, pr) ∈ I → coreRep k hk (pt, qr) ∈ I → False := by
        intro pt pr qr hne hp' hq'
        have mk_tri : ∀ (t : TileKind) (c : ExpCell k) (hkt : expKind k c = t) (w : Fin 3 → Fin (tileCard t)),
            (∀ a b : Fin 3, a ≠ b → tileAdjBool t (w a) (w b) = true) →
            (∀ a b : Fin 3, isVetoPair t (w a) (w b) = false) →
            (planarExpGraph k hk).Adj ⟨c, hkt.symm ▸ w pr⟩ ⟨c, hkt.symm ▸ w qr⟩ := by
          intro t c hkt w hadj_w hnv_w
          have hgen : ∀ (t0 : TileKind) (h : t0 = t),
              (tileGraph t0).Adj (h.symm ▸ w pr) (h.symm ▸ w qr) ∧
              isVetoPair t0 (h.symm ▸ w pr) (h.symm ▸ w qr) = false := by
            intro t0 h; subst h; exact ⟨(tileAdjBool_iff _ _ _).1 (hadj_w pr qr hne), hnv_w pr qr⟩
          exact expGraph_intra_ne_veto hk (hgen _ hkt).1 (hgen _ hkt).2
        have htri_edge : (planarExpGraph k hk).Adj (coreRep k hk (pt, pr)) (coreRep k hk (pt, qr)) := by
          cases pt with
          | root =>
            dsimp only [coreRep]
            have h1 : ∀ t : TileKind, ∀ a b : Fin 3, a ≠ b → tileAdjBool t (tileR0 t a) (tileR0 t b) = true := by
              intro t; cases t <;> decide
            have h2 : ∀ t : TileKind, ∀ a b : Fin 3, isVetoPair t (tileR0 t a) (tileR0 t b) = false := by
              intro t; cases t <;> decide
            exact expGraph_intra_ne_veto hk ((tileAdjBool_iff _ _ _).1 (h1 _ pr qr hne)) (h2 _ pr qr)
          | u i =>
            dsimp only [coreRep]
            by_cases hlt : i.val < k
            · simp only [hlt, ↓reduceDIte]
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte]
                exact mk_tri .topU0Veto _ (by unfold expKind; simp [hi0, show k ≠ 0 by omega]) topU0Veto_W (by decide) (by decide)
              · simp only [hi0, ↓reduceDIte]
                exact mk_tri .topUFork _ (by unfold expKind; simp [hi0, show i.val ≠ k by omega]) topUFork_W (by decide) (by decide)
            · simp only [hlt, ↓reduceDIte]
              exact mk_tri .topEndPin _ (by unfold expKind; simp) topEndPin_W (by decide) (by decide)
          | za i =>
            exact mk_tri .topW2E0 _ (by unfold expKind; simp [show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]) topW2E0_W (by decide) (by decide)
          | a i =>
            exact mk_tri .topW1S0 _ (by unfold expKind; simp [show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]) topW1S0_W (by decide) (by decide)
          | v2 i =>
            exact mk_tri .topS1E1 _ (by unfold expKind; simp [show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]) topS1E1_W (by decide) (by decide)
          | zv i =>
            exact mk_tri .topW2E0 _ (by unfold expKind; simp [show 5 * i.val + 5 ≠ 5 * k + 1 by have := i.isLt; omega]) topW2E0_W (by decide) (by decide)
          | zb i =>
            exact mk_tri .topS2E0 _ (by unfold expKind; simp [show i.val ≠ k by have := i.isLt; omega]) topS2E0_W (by decide) (by decide)
          | b i =>
            exact mk_tri .topW1E0 _ (by unfold expKind; simp [show 5 * i.val + 2 ≠ 5 * k + 1 by have := i.isLt; omega]) topW1E0_W (by decide) (by decide)
          | sel i =>
            exact mk_tri .topSel _ (by unfold expKind; simp [show 5 * i.val + 3 ≠ 5 * k + 1 by have := i.isLt; omega]) topSel_S (by decide) (by decide)
          | nv i =>
            exact mk_tri .topW0S1 _ (by unfold expKind; simp [show 5 * i.val + 4 ≠ 5 * k + 1 by have := i.isLt; omega]) topW0S1_W (by decide) (by decide)
        exact hind (Finset.mem_coe.2 hp') (Finset.mem_coe.2 hq') (SimpleGraph.ne_of_adj _ htri_edge) htri_edge
      rcases hadj with ⟨hpq_ne, (ht | (hdir | hdir)) | (ht | (hdir | hdir))⟩
      · rcases p with ⟨pt, pr⟩; rcases q with ⟨qt, qr⟩; dsimp at ht; subst ht
        exact hsame_no pt pr qr (fun h => hpq_ne (by rw [h])) hp hq
      · exact hdir_no p q hp hq hdir
      · exact hdir_no q p hq hp hdir
      · rcases p with ⟨pt, pr⟩; rcases q with ⟨qt, qr⟩; dsimp at ht; subst ht
        exact hsame_no qt pr qr (fun h => hpq_ne (by rw [h])) hp hq
      · exact hdir_no q p hq hp hdir
      · exact hdir_no p q hp hq hdir
    intro p hp q hq _ hadj
    exact hno_edge p q (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2 hadj
  -- Pushforward fractional coloring `g` on `(coverCore k).graph`!
  let g : FracColoring (coverCore k).graph :=
    { w := fun J => ∑ I ∈ univ.filter (fun I => res I = J), f.w I
      nonneg := fun J => Finset.sum_nonneg fun I _ => f.nonneg I
      indep := fun J hJ => by
        refine Finset.sum_eq_zero fun I hI => ?_
        by_contra hne
        exact hJ ((Finset.mem_filter.1 hI).2 ▸ hres_indep I hne)
      cover := fun p => by
        rw [← Finset.sum_biUnion]
        · have hsub : univ.filter (fun I : Finset (ExpVert k) => coreRep k hk p ∈ I) ⊆
              (univ.filter (fun J : Finset (CoreTable k × Fin 3) => p ∈ J)).biUnion
                (fun J => univ.filter (fun I => res I = J)) := by
            intro I hI
            exact Finset.mem_biUnion.2 ⟨res I,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hI).2⟩⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
          exact (f.cover (coreRep k hk p)).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun I _ _ => f.nonneg I)
        · intro J1 _ J2 _ hne; exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2) }
  have hg_wt : g.weight = fracChromaticNumber (coverCore k).graph := by
    rw [coverCore_chi_eq_three]
    unfold FracColoring.weight; dsimp [g]
    rw [← Finset.sum_biUnion]
    · have huniv : (univ : Finset (Finset (CoreTable k × Fin 3))).biUnion
          (fun J => univ.filter (fun I => res I = J)) = univ := by
        ext I; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]; exact ⟨res I, rfl⟩
      rw [huniv]; exact hf
    · intro J1 _ J2 _ hne; exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
  have hcomp := coverCore_compulsory k g hg_wt
  -- Show `eventMass g.w {(.root, 0)} {(.u 0, 1)} = eventMass f.w {expVetoU} {expVetoV}`!
  have hev_eq : eventMass g.w {(.root, 0)} {(.u 0, 1)} = eventMass f.w {expVetoU k hk} {expVetoV k hk} := by
    unfold eventMass; dsimp [g]
    rw [← Finset.sum_biUnion]
    · have hfilt : ∀ I : Finset (ExpVert k), f.w I ≠ 0 →
          (MeetsBoth ({(.root, 0)} : Finset (CoreTable k × Fin 3)) {(.u 0, 1)} (res I) ↔
           MeetsBoth ({expVetoU k hk} : Finset (ExpVert k)) {expVetoV k hk} I) := by
        intro I hI
        have hsyncU : expVetoU k hk ∈ I ↔ coreRep k hk (.root, 0) ∈ I := by
          have hveq : topU0Veto_vetoU = topU0Veto_Rf 0 := by decide
          have hv : expVetoU k hk = ⟨expVetoCell k hk, (expKind_vetoCell k hk).symm ▸ topU0Veto_Rf 0⟩ := by
            unfold expVetoU; rw [hveq]
          rw [hv]; simpa [coreRep] using (hRf_all (expVetoCell k hk) I hI).1 (expKind_vetoCell k hk) 0
        have hsyncV : expVetoV k hk = coreRep k hk (.u 0, 1) := by
          have hveq : topU0Veto_vetoV = topU0Veto_W 1 := by decide
          unfold expVetoV coreRep; dsimp; simp only [show (0 : ℕ) < k by omega, ↓reduceDIte]
          exact Sigma.ext rfl (by rw [hveq]; exact heq_of_eq rfl)
        simp only [MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, res, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
          exact ⟨⟨_, hsyncU.2 h1, rfl⟩, ⟨_, hsyncV.symm ▸ h2, rfl⟩⟩
        · rintro ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
          exact ⟨⟨_, hsyncU.1 h1, rfl⟩, ⟨_, hsyncV ▸ h2, rfl⟩⟩
      trans (∑ I : Finset (ExpVert k), if MeetsBoth ({(.root, 0)} : Finset _) {(.u 0, 1)} (res I) then f.w I else 0)
      · rw [← Finset.sum_filter]; congr 1; ext I
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨J, hJ, rfl⟩; exact hJ
        · intro h; exact ⟨res I, h, rfl⟩
      · rw [← Finset.sum_filter]; rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases h0 : f.w I = 0
        · simp [h0]
        · simp [hfilt I h0]
    · intro J1 _ J2 _ hne; exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
  linarith

/-- **Complete end-to-end planar exponential denominator theorem** (`Proposition~\ref{planar-exp}`):
for EVERY `k ≥ 1`, `planarExpGraph k hk` and `planarExpGraph k hk ⊔ edge vetoU vetoV` satisfy:
1. Genuine `ℝ²` straight-line planarity of `planarExpGraph k hk ⊔ edge vetoU vetoV`;
2. Linear size `|V| ≤ 350 * (k + 1)`;
3. `χ_f(planarExpGraph k hk) = 3` (with explicit scale-`2^k` integral realization of event count `1`);
4. `3 < χ_f(planarExpGraph k hk ⊔ edge vetoU vetoV) ≤ 3 + 1 / 2 ^ k`;
5. Every denominator `q > 0` of `χ_f(planarExpGraph k hk ⊔ edge vetoU vetoV)` satisfies `2 ^ k ≤ q`! -/
theorem planarExpGraph_veto_denom (k : ℕ) (hk : 1 ≤ k) :
    IsPlanar (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)) ∧
    Fintype.card (ExpVert k) ≤ 350 * (k + 1) ∧
    fracChromaticNumber (planarExpGraph k hk) = 3 ∧
    3 < fracChromaticNumber (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)) ∧
    fracChromaticNumber (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)) ≤ 3 + (1 : ℝ) / 2 ^ k ∧
    ∀ p : ℤ, ∀ q : ℕ, 0 < q →
      fracChromaticNumber (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)) = p / q →
      (2 ^ k : ℝ) ≤ q := by
  have hplan := planarExpGraphPlus_isPlanar k hk
  have hcard := planarExpGraph_card_le k
  have hchi := planarExpGraph_chi_eq_three k hk
  have hdisj : Disjoint ({expVetoU k hk} : Finset (ExpVert k)) {expVetoV k hk} := by
    rw [Finset.disjoint_singleton]
    intro heq
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
    have hgen : ∀ (t : TileKind) (he : t = .topU0Veto),
        (he.symm ▸ topU0Veto_vetoU : Fin (tileCard t)) ≠ (he.symm ▸ topU0Veto_vetoV) := fun t he => by subst he; decide
    exact hgen _ (expKind_vetoCell k hk) h2
  have hjoin_eq : joinAB (planarExpGraph k hk) {expVetoU k hk} {expVetoV k hk} =
      planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk) := by
    ext x y
    simp only [joinAB, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, edge, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, Finset.mem_singleton]
    tauto
  have hgt : 3 < fracChromaticNumber (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)) := by
    rw [← hchi, ← hjoin_eq]
    apply lt_fracChromaticNumber_joinAB hdisj
    intro f hf
    have hpos : (0 : ℝ) < (1 : ℝ) / 2 ^ k := by positivity
    exact lt_of_lt_of_le hpos (planarExpGraph_compulsory k hk f hf)
  have hle : fracChromaticNumber (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)) ≤
      3 + (1 : ℝ) / 2 ^ k := by
    rw [← hjoin_eq]
    have hs : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let f0 := IntColoring.toFrac hs (planarExpInt k hk)
    have h1 := fracChromaticNumber_joinAB_le f0 hdisj
    dsimp only [f0] at h1
    rw [IntColoring.toFrac_weight, IntColoring.toFrac_event, planarExpInt_event] at h1
    simpa using h1
  refine ⟨hplan, hcard, hchi, hgt, hle, fun p q hq hpq => ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_gt : (3 * q : ℤ) < p := by
    have : (3 : ℝ) < (p : ℝ) / q := hpq ▸ hgt
    have : (3 : ℝ) * q < p := (lt_div_iff₀ hqpos).1 this
    exact_mod_cast this
  have hp_ge : (3 * q + 1 : ℤ) ≤ p := by omega
  have h1 : ((3 * q + 1 : ℤ) : ℝ) / q ≤ (p : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hp_ge) hqpos.le
  rw [← hpq] at h1
  have h2 : (3 : ℝ) + 1 / q ≤ 3 + 1 / 2 ^ k := by
    have h3 : ((3 * q + 1 : ℤ) : ℝ) / q = 3 + 1 / q := by
      push_cast; field_simp [hqpos.ne']
    linarith
  have h4 : (1 : ℝ) / q ≤ 1 / 2 ^ k := by linarith
  exact (one_div_le_one_div hqpos h2pos).1 h4

end PlanarExpEmbed

end FracDenom
