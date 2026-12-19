/-
End-to-end infinite-family `ℝ²` straight-line planarity + exact dyadic optimal-face forcing
for `Proposition~\ref{planar-exact-dyadic}` (`PlanarExactDyadicEmbed.lean`).

For EVERY `k ≥ 1` and EVERY odd `p < 2 ^ k`, assembles 20 kernel-certified planar two-rail tiles
(`PlanarExpTilesA`, `PlanarExpTilesB`, `PlanarExactDyadicTiles`, `PlanarExactDyadicTilesB`) via
`PlanarTileGrid.TileGrid.isPlanar` into a uniform stride-6 two-row planar graph
`planarDyadicGraph p k hk` on `O(k)` vertices (`≤ 1050 * (k + 1)`), proving:
1. `planarDyadicGraphPlus_isPlanar`: `PlanarEmbed.IsPlanar (planarDyadicGraph p k hk ⊔ edge vetoU vetoV)`
   — genuine injective straight-line embedding in `ℝ²` WITH the marked veto edge included;
2. `planarDyadicGraph_card_le`: `Fintype.card (DyadVert p k) ≤ 1050 * (k + 1)`;
3. `planarDyadicGraph_chi_eq_three` and `planarDyadicInt`: `χ_f(planarDyadicGraph p k hk) = 3`
   with an explicit scale-`2 ^ k` integral optimal coloring realizing event count `p`;
4. `planarDyadicGraph_exact_sound`: EVERY weight-3 fractional coloring `f` of
   `planarDyadicGraph p k hk` satisfies `eventMass f.w {vetoU} {vetoV} = (p : ℝ) / 2 ^ k` identically!
-/
import FracDenom.PlanarExactDyadic
import FracDenom.PlanarTileGrid
import FracDenom.PlanarExpTilesA
import FracDenom.PlanarExpTilesB
import FracDenom.PlanarExactDyadicTiles
import FracDenom.PlanarExactDyadicTilesB
import FracDenom.IntegralDefs

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarExactDyadicEmbed

open PlanarExactDyadic PlanarExpTiles PlanarExactDyadicTiles PlanarTileGrid PlanarEmbed

/-! ### Part 1: Axis reflections & graph-level prism / gadget soundness lemmas -/

/-- Optional horizontal and vertical reflection inside `[0, 1000]²`. -/
def applyReflect (rx ry : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  (if rx then 1000 - p.1 else p.1, if ry then 1000 - p.2 else p.2)

/-- Axis reflection preserves `IsStraightLineEmbedding`. -/
lemma reflect_embed {n : ℕ} {G : SimpleGraph (Fin n)} {coords : Fin n → ℤ × ℤ}
    (rx ry : Bool)
    (h : IsStraightLineEmbedding G (fun v => intToReal (coords v))) :
    IsStraightLineEmbedding G (fun v => intToReal (applyReflect rx ry (coords v))) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (if rx then 1000 - p.1 else p.1, if ry then 1000 - p.2 else p.2)
  have hφ_inv : ∀ p : ℝ × ℝ, φ (φ p) = p := fun p => by
    dsimp [φ]; cases rx <;> cases ry <;> ext <;> dsimp <;> ring
  have hφ_inj : Function.Injective φ := fun a b hab => by
    have := congrArg φ hab; rwa [hφ_inv, hφ_inv] at this
  have hφ_pt : ∀ v : Fin n, intToReal (applyReflect rx ry (coords v)) = φ (intToReal (coords v)) := by
    intro v; unfold intToReal applyReflect; dsimp [φ]
    cases rx <;> cases ry <;> ext <;> dsimp <;> push_cast <;> ring
  have hφ_seg : ∀ a b t, segPoint (φ a) (φ b) t = φ (segPoint a b t) := by
    intro a b t; unfold segPoint; dsimp [φ]
    cases rx <;> cases ry <;> ext <;> dsimp <;> ring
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
    rw [← hφ_inv p, hφ_mem] at hp1 hp2
    exact Set.disjoint_left.1 (h.2.2 u v x y huv hxy hux huy hvx hvy) hp1 hp2

lemma reflect_box {rx ry : Bool} {p : ℤ × ℤ}
    (hp : 100 ≤ p.1 ∧ p.1 ≤ 900 ∧ 100 ≤ p.2 ∧ p.2 ≤ 900) :
    100 ≤ (applyReflect rx ry p).1 ∧ (applyReflect rx ry p).1 ≤ 900 ∧
    100 ≤ (applyReflect rx ry p).2 ∧ (applyReflect rx ry p).2 ≤ 900 := by
  unfold applyReflect; cases rx <;> cases ry <;> dsimp <;> omega

section GraphLevel

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every triangle in a weight-3 fractional coloring has exact coverage `1` on each vertex
and is hit uniquely by every supported independent set. -/
private lemma tri_exact_cover {f : FracColoring G} (hw : f.weight = 3) {t : Fin 3 → V}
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
    have hind : G.IsIndepSet (I : Set V) := by by_contra hn; exact hI (f.indep I hn)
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
      have h0 : (univ.filter (fun r : Fin 3 => t r ∈ I)).card = 0 := by have := hcard_le I hI; omega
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
    exact Finset.mem_singleton.1 (hr ▸ Finset.mem_filter.2 ⟨Finset.mem_univ r', hr'⟩)

/-- Graph-level `prop_edge` synchronization between two triangles `s, d : Fin 3 → V`
given support-disjointness of the 3 linking pairs `(d k, s i)`, `(d k, s j)`, `(d i, s j)`. -/
lemma propEdge_sync_disj {f : FracColoring G} (hw : f.weight = 3)
    {s d : Fin 3 → V}
    (hs : ∀ a b : Fin 3, a ≠ b → G.Adj (s a) (s b))
    (hd : ∀ a b : Fin 3, a ≠ b → G.Adj (d a) (d b))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he1 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (d k ∈ I ∧ s i ∈ I))
    (he2 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (d k ∈ I ∧ s j ∈ I))
    (he3 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (d i ∈ I ∧ s j ∈ I)) :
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
  have hj_imp : ∀ I : Finset V, f.w I ≠ 0 → s j ∈ I → d j ∈ I := by
    intro I hI hsj
    obtain ⟨r, hdr, _⟩ := hd_uniq I hI
    rcases hfin3 r with hr | hr | hr
    · rw [hr] at hdr; exact False.elim (he3 I hI ⟨hdr, hsj⟩)
    · rw [hr] at hdr; exact hdr
    · rw [hr] at hdr; exact False.elim (he2 I hI ⟨hdr, hsj⟩)
  have hj_iff := iff_of_imp (s j) (d j) (hs_cov j) (hd_cov j) hj_imp
  have hi_imp : ∀ I : Finset V, f.w I ≠ 0 → s i ∈ I → d i ∈ I := by
    intro I hI hsi
    obtain ⟨r, hdr, _⟩ := hd_uniq I hI
    rcases hfin3 r with hr | hr | hr
    · rw [hr] at hdr; exact hdr
    · rw [hr] at hdr; exfalso
      have hsj : s j ∈ I := (hj_iff I hI).1 hdr
      exact hind I hI (Finset.mem_coe.2 hsi) (Finset.mem_coe.2 hsj) (G.ne_of_adj (hs i j hij)) (hs i j hij)
    · rw [hr] at hdr; exact False.elim (he1 I hI ⟨hdr, hsi⟩)
  have hi_iff := iff_of_imp (s i) (d i) (hs_cov i) (hd_cov i) hi_imp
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

/-- Graph-level `prop_edge` synchronization from direct graph edges. -/
lemma propEdge_sync_graph {f : FracColoring G} (hw : f.weight = 3)
    {s d : Fin 3 → V}
    (hs : ∀ a b : Fin 3, a ≠ b → G.Adj (s a) (s b))
    (hd : ∀ a b : Fin 3, a ≠ b → G.Adj (d a) (d b))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he1 : G.Adj (d k) (s i)) (he2 : G.Adj (d k) (s j)) (he3 : G.Adj (d i) (s j)) :
    ∀ I : Finset V, f.w I ≠ 0 → ∀ r : Fin 3, d r ∈ I ↔ s r ∈ I := by
  have no_adj : ∀ {u v : V}, G.Adj u v → ∀ I : Finset V, f.w I ≠ 0 → ¬ (u ∈ I ∧ v ∈ I) := by
    intro u v huv I hI ⟨hu, hv⟩
    have hind : G.IsIndepSet (I : Set V) := by by_contra hn; exact hI (f.indep I hn)
    exact hind (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) (G.ne_of_adj huv) huv
  exact propEdge_sync_disj hw hs hd hij hik hjk (no_adj he1) (no_adj he2) (no_adj he3)

/-- Graph-level diamond step synchronization: if `(u, w1, w2)` and `(v, w1, w2)` are triangles,
then `u ∈ I ↔ v ∈ I` on the support of any weight-3 fractional coloring. -/
lemma diamond_sync_graph {f : FracColoring G} (hw : f.weight = 3)
    {u v w1 w2 : V}
    (hu1 : G.Adj u w1) (hu2 : G.Adj u w2) (hv1 : G.Adj v w1) (hv2 : G.Adj v w2) (h12 : G.Adj w1 w2) :
    ∀ I : Finset V, f.w I ≠ 0 → (u ∈ I ↔ v ∈ I) := by
  let tu : Fin 3 → V | 0 => u | 1 => w1 | 2 => w2
  let tv : Fin 3 → V | 0 => v | 1 => w1 | 2 => w2
  have htu : ∀ a b : Fin 3, a ≠ b → G.Adj (tu a) (tu b) := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | exact hu1 | exact hu2 | exact hu1.symm | exact hu2.symm | exact h12 | exact h12.symm
  have htv : ∀ a b : Fin 3, a ≠ b → G.Adj (tv a) (tv b) := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | exact hv1 | exact hv2 | exact hv1.symm | exact hv2.symm | exact h12 | exact h12.symm
  obtain ⟨_, hu_uniq⟩ := tri_exact_cover hw htu
  obtain ⟨_, hv_uniq⟩ := tri_exact_cover hw htv
  intro I hI
  obtain ⟨ru, hru, huu⟩ := hu_uniq I hI
  obtain ⟨rv, hrv, hvu⟩ := hv_uniq I hI
  constructor
  · intro hui
    have h0 : ru = 0 := (huu 0 hui).symm
    fin_cases rv
    · exact hrv
    · exact absurd (huu 1 hrv) (by rw [h0]; decide)
    · exact absurd (huu 2 hrv) (by rw [h0]; decide)
  · intro hvi
    have h0 : rv = 0 := (hvu 0 hvi).symm
    fin_cases ru
    · exact hru
    · exact absurd (hvu 1 hru) (by rw [h0]; decide)
    · exact absurd (hvu 2 hru) (by rw [h0]; decide)

/-- Graph-level sector-`r` true mass of a standard prism `X` over reference `R` (`f.weight = 3`).
Note: `gStdMass f R X 0 = eventMass f.w {R 0} {X 1}` identically! -/
def gStdMass (f : FracColoring G) (R X : Fin 3 → V) (r : Fin 3) : ℝ :=
  ∑ I ∈ univ.filter (fun I : Finset V => R r ∈ I ∧ X (r + 1) ∈ I), f.w I

/-- Graph-level sector-`r` true mass of a shifted prism `D` over reference `R`. -/
def gShMass (f : FracColoring G) (R D : Fin 3 → V) (r : Fin 3) : ℝ :=
  ∑ I ∈ univ.filter (fun I : Finset V => R r ∈ I ∧ D (r + 2) ∈ I), f.w I

/-- A standard prism `X` synchronized to global reference `R` on `supp(f)`. -/
structure IsGraphStdPrism (f : FracColoring G) (R X : Fin 3 → V) : Prop where
  tri : ∀ a b : Fin 3, a ≠ b → G.Adj (X a) (X b)
  no_shift2 : ∀ I : Finset V, f.w I ≠ 0 → ∀ r : Fin 3, R r ∈ I → X (r + 2) ∉ I

/-- A shifted prism `D` synchronized to global reference `R` on `supp(f)`. -/
structure IsGraphShPrism (f : FracColoring G) (R D : Fin 3 → V) : Prop where
  tri : ∀ a b : Fin 3, a ≠ b → G.Adj (D a) (D b)
  no_shift1 : ∀ I : Finset V, f.w I ≠ 0 → ∀ r : Fin 3, R r ∈ I → D (r + 1) ∉ I

private lemma fin3_cases_shift (a b : Fin 3) : b = a ∨ b = a + 1 ∨ b = a + 2 := by
  revert a b; decide

private lemma fin3_ne_add1 (a : Fin 3) : a ≠ a + 1 := by revert a; decide
private lemma fin3_ne_add2 (a : Fin 3) : a ≠ a + 2 := by revert a; decide
private lemma fin3_add1_ne_add11 (a : Fin 3) : a + 1 ≠ a + 1 + 1 := by revert a; decide
private lemma fin3_add2_ne_add22 (a : Fin 3) : a + 2 ≠ a + 2 + 2 := by revert a; decide
private lemma fin3_add22 (a : Fin 3) : a + 2 + 2 = a + 1 := by revert a; decide
private lemma fin3_add11 (a : Fin 3) : a + 1 + 1 = a + 2 := by revert a; decide

private lemma sum_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∑ x ∈ S, f x = ∑ x : α, if x ∈ S then f x else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext x; simp

private lemma gStd_cases {f : FracColoring G} (hw : f.weight = 3)
    {R X : Fin 3 → V} (hX : IsGraphStdPrism f R X)
    {I : Finset V} (hI : f.w I ≠ 0) {r : Fin 3} (hR : R r ∈ I) :
    X r ∈ I ∨ X (r + 1) ∈ I := by
  obtain ⟨rx, hrx, _⟩ := (tri_exact_cover hw hX.tri).2 I hI
  rcases fin3_cases_shift r rx with h | h | h
  · left; rwa [← h]
  · right; rwa [← h]
  · exact False.elim (hX.no_shift2 I hI r hR (h ▸ hrx))

private lemma gSh_cases {f : FracColoring G} (hw : f.weight = 3)
    {R D : Fin 3 → V} (hD : IsGraphShPrism f R D)
    {I : Finset V} (hI : f.w I ≠ 0) {r : Fin 3} (hR : R r ∈ I) :
    D r ∈ I ∨ D (r + 2) ∈ I := by
  obtain ⟨rd, hrd, _⟩ := (tri_exact_cover hw hD.tri).2 I hI
  rcases fin3_cases_shift r rd with h | h | h
  · left; rwa [← h]
  · exact False.elim (hD.no_shift1 I hI r hR (h ▸ hrd))
  · right; rwa [← h]

/-- Graph-level standard prism balance: `gStdMass f R X r = gStdMass f R X (r + 1)`. -/
lemma graph_std_prism_balance {f : FracColoring G} (hw : f.weight = 3)
    {R X : Fin 3 → V} (hR : ∀ a b : Fin 3, a ≠ b → G.Adj (R a) (R b))
    (hX : IsGraphStdPrism f R X) (r : Fin 3) :
    gStdMass f R X r = gStdMass f R X (r + 1) := by
  obtain ⟨hR_cov, hR_uniq⟩ := tri_exact_cover hw hR
  obtain ⟨hX_cov, hX_uniq⟩ := tri_exact_cover hw hX.tri
  have hdisj1 : Disjoint
      (univ.filter (fun I : Finset V => R r ∈ I ∧ X (r + 1) ∈ I))
      (univ.filter (fun I : Finset V => R (r + 1) ∈ I ∧ X (r + 1) ∈ I ∧ f.w I ≠ 0)) := by
    rw [Finset.disjoint_filter]
    intro I _ h1 h2
    obtain ⟨_, _, hu⟩ := hR_uniq I h2.2.2
    exact fin3_ne_add1 r ((hu r h1.1).trans (hu (r + 1) h2.1).symm)
  have hX_split : ∑ I ∈ univ.filter (fun I : Finset V => X (r + 1) ∈ I), f.w I =
      gStdMass f R X r +
      ∑ I ∈ univ.filter (fun I : Finset V => R (r + 1) ∈ I ∧ X (r + 1) ∈ I ∧ f.w I ≠ 0), f.w I := by
    unfold gStdMass
    rw [← Finset.sum_union hdisj1, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine if_congr ?_ rfl rfl
      constructor
      · intro hx
        obtain ⟨rr, hrr, _⟩ := hR_uniq I h0
        rcases fin3_cases_shift r rr with h | h | h
        · exact Or.inl ⟨h ▸ hrr, hx⟩
        · exact Or.inr ⟨h ▸ hrr, hx, h0⟩
        · exfalso; exact hX.no_shift2 I h0 (r + 2) (h ▸ hrr) ((fin3_add22 r).symm ▸ hx)
      · rintro (⟨_, hx⟩ | ⟨_, hx, _⟩) <;> exact hx
  have hdisj2 : Disjoint
      (univ.filter (fun I : Finset V => R (r + 1) ∈ I ∧ X (r + 1) ∈ I ∧ f.w I ≠ 0))
      (univ.filter (fun I : Finset V => R (r + 1) ∈ I ∧ X (r + 1 + 1) ∈ I)) := by
    rw [Finset.disjoint_filter]
    intro I _ h1 h2
    obtain ⟨_, _, hu⟩ := hX_uniq I h1.2.2
    exact fin3_add1_ne_add11 r ((hu (r + 1) h1.2.1).trans (hu (r + 1 + 1) h2.2).symm)
  have hR_split : ∑ I ∈ univ.filter (fun I : Finset V => R (r + 1) ∈ I), f.w I =
      (∑ I ∈ univ.filter (fun I : Finset V => R (r + 1) ∈ I ∧ X (r + 1) ∈ I ∧ f.w I ≠ 0), f.w I) +
      gStdMass f R X (r + 1) := by
    unfold gStdMass
    rw [← Finset.sum_union hdisj2, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine if_congr ?_ rfl rfl
      constructor
      · intro hr1
        rcases gStd_cases hw hX h0 hr1 with hx | hx
        · exact Or.inl ⟨hr1, hx, h0⟩
        · exact Or.inr ⟨hr1, hx⟩
      · rintro (⟨h, _, _⟩ | ⟨h, _⟩) <;> exact h
  have := hX_cov (r + 1); have := hR_cov (r + 1); linarith

/-- Graph-level shifted prism balance: `gShMass f R D r = gShMass f R D (r + 2)`. -/
lemma graph_sh_prism_balance {f : FracColoring G} (hw : f.weight = 3)
    {R D : Fin 3 → V} (hR : ∀ a b : Fin 3, a ≠ b → G.Adj (R a) (R b))
    (hD : IsGraphShPrism f R D) (r : Fin 3) :
    gShMass f R D r = gShMass f R D (r + 2) := by
  obtain ⟨hR_cov, hR_uniq⟩ := tri_exact_cover hw hR
  obtain ⟨hD_cov, hD_uniq⟩ := tri_exact_cover hw hD.tri
  have hdisj1 : Disjoint
      (univ.filter (fun I : Finset V => R r ∈ I ∧ D (r + 2) ∈ I))
      (univ.filter (fun I : Finset V => R (r + 2) ∈ I ∧ D (r + 2) ∈ I ∧ f.w I ≠ 0)) := by
    rw [Finset.disjoint_filter]
    intro I _ h1 h2
    obtain ⟨_, _, hu⟩ := hR_uniq I h2.2.2
    exact fin3_ne_add2 r ((hu r h1.1).trans (hu (r + 2) h2.1).symm)
  have hD_split : ∑ I ∈ univ.filter (fun I : Finset V => D (r + 2) ∈ I), f.w I =
      gShMass f R D r +
      ∑ I ∈ univ.filter (fun I : Finset V => R (r + 2) ∈ I ∧ D (r + 2) ∈ I ∧ f.w I ≠ 0), f.w I := by
    unfold gShMass
    rw [← Finset.sum_union hdisj1, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine if_congr ?_ rfl rfl
      constructor
      · intro hd
        obtain ⟨rr, hrr, _⟩ := hR_uniq I h0
        rcases fin3_cases_shift r rr with h | h | h
        · exact Or.inl ⟨h ▸ hrr, hd⟩
        · exfalso; exact hD.no_shift1 I h0 (r + 1) (h ▸ hrr) ((fin3_add11 r).symm ▸ hd)
        · exact Or.inr ⟨h ▸ hrr, hd, h0⟩
      · rintro (⟨_, hd⟩ | ⟨_, hd, _⟩) <;> exact hd
  have hdisj2 : Disjoint
      (univ.filter (fun I : Finset V => R (r + 2) ∈ I ∧ D (r + 2) ∈ I ∧ f.w I ≠ 0))
      (univ.filter (fun I : Finset V => R (r + 2) ∈ I ∧ D (r + 2 + 2) ∈ I)) := by
    rw [Finset.disjoint_filter]
    intro I _ h1 h2
    obtain ⟨_, _, hu⟩ := hD_uniq I h1.2.2
    exact fin3_add2_ne_add22 r ((hu (r + 2) h1.2.1).trans (hu (r + 2 + 2) h2.2).symm)
  have hR_split : ∑ I ∈ univ.filter (fun I : Finset V => R (r + 2) ∈ I), f.w I =
      (∑ I ∈ univ.filter (fun I : Finset V => R (r + 2) ∈ I ∧ D (r + 2) ∈ I ∧ f.w I ≠ 0), f.w I) +
      gShMass f R D (r + 2) := by
    unfold gShMass
    rw [← Finset.sum_union hdisj2, sum_eq_sum_ite]
    conv_rhs => rw [sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine if_congr ?_ rfl rfl
      constructor
      · intro hr2
        rcases gSh_cases hw hD h0 hr2 with hd | hd
        · exact Or.inl ⟨hr2, hd, h0⟩
        · exact Or.inr ⟨hr2, hd⟩
      · rintro (⟨h, _, _⟩ | ⟨h, _⟩) <;> exact h
  have := hD_cov (r + 2); have := hR_cov (r + 2); linarith

lemma graph_std_le_one {f : FracColoring G} (hw : f.weight = 3)
    {R X : Fin 3 → V} (hR : ∀ a b : Fin 3, a ≠ b → G.Adj (R a) (R b)) :
    gStdMass f R X 0 ≤ 1 := by
  have hcov := (tri_exact_cover hw hR).1 0
  unfold gStdMass
  calc ∑ I ∈ univ.filter (fun I : Finset V => R 0 ∈ I ∧ X (0 + 1) ∈ I), f.w I
      ≤ ∑ I ∈ univ.filter (fun I : Finset V => R 0 ∈ I), f.w I :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢; exact hI.1) (fun I _ _ => f.nonneg I)
    _ = 1 := hcov

/-- Graph-level exact single-edge negation `(X 1, Y 1)` (`gStdMass Y 0 = 1 - gStdMass X 0`). -/
lemma graph_negEdge1_exact {f : FracColoring G} (hw : f.weight = 3)
    {R X Y : Fin 3 → V} (hR : ∀ a b : Fin 3, a ≠ b → G.Adj (R a) (R b))
    (hX : IsGraphStdPrism f R X) (hY : IsGraphStdPrism f R Y)
    (hconf : ∀ I : Finset V, f.w I ≠ 0 → ¬ (X 1 ∈ I ∧ Y 1 ∈ I)) :
    gStdMass f R Y 0 = 1 - gStdMass f R X 0 := by
  have hcov0 := (tri_exact_cover hw hR).1 0
  have hcov1 := (tri_exact_cover hw hR).1 1
  have hsec0 : gStdMass f R X 0 + gStdMass f R Y 0 ≤ 1 := by
    have hdisj : Disjoint
        (univ.filter (fun I : Finset V => R 0 ∈ I ∧ X 1 ∈ I ∧ f.w I ≠ 0))
        (univ.filter (fun I : Finset V => R 0 ∈ I ∧ Y 1 ∈ I ∧ f.w I ≠ 0)) := by
      rw [Finset.disjoint_filter]; intro I _ h1 h2; exact hconf I h1.2.2 ⟨h1.2.1, h2.2.1⟩
    have hsum : gStdMass f R X 0 + gStdMass f R Y 0 =
        ∑ I ∈ (univ.filter (fun I : Finset V => R 0 ∈ I ∧ X 1 ∈ I ∧ f.w I ≠ 0) ∪
          univ.filter (fun I : Finset V => R 0 ∈ I ∧ Y 1 ∈ I ∧ f.w I ≠ 0)), f.w I := by
      rw [Finset.sum_union hdisj]; unfold gStdMass; rw [zero_add]
      congr 1 <;> (rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun I _ => by by_cases h : f.w I = 0 <;> simp [h])
    rw [hsum, ← hcov0]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_) (fun I _ _ => f.nonneg I)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    rcases hI with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
  have hsec1 : 1 ≤ gStdMass f R X 1 + gStdMass f R Y 1 := by
    rw [← hcov1]; unfold gStdMass
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    rw [h11, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases hR1 : R 1 ∈ I
      · rcases gStd_cases hw hX h0 hR1 with hx1 | hx2
        · rcases gStd_cases hw hY h0 hR1 with hy1 | hy2
          · exact False.elim (hconf I h0 ⟨hx1, hy1⟩)
          · rw [h11] at hy2; simp [hR1, hy2]; split_ifs <;> linarith [f.nonneg I]
        · rw [h11] at hx2; simp [hR1, hx2]; split_ifs <;> linarith [f.nonneg I]
      · simp [hR1]
  have hbx := graph_std_prism_balance hw hR hX 0
  have hby := graph_std_prism_balance hw hR hY 0
  rw [zero_add] at hbx hby; linarith

/-- Helper: one-way monotonicity `X ≤ Y` via `(X 1, Z 0)` and `(Z 2, Y 1)` (standard prisms). -/
lemma graph_std_bridge_le {f : FracColoring G} (hw : f.weight = 3)
    {R X Z Y : Fin 3 → V} (hR : ∀ a b : Fin 3, a ≠ b → G.Adj (R a) (R b))
    (hZ : IsGraphStdPrism f R Z) (hY : IsGraphStdPrism f R Y)
    (h1 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (X 1 ∈ I ∧ Z 0 ∈ I))
    (h2 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (Z 2 ∈ I ∧ Y 1 ∈ I)) :
    gStdMass f R X 0 ≤ gStdMass f R Y 0 := by
  have hm0 : gStdMass f R X 0 ≤ gStdMass f R Z 0 := by
    unfold gStdMass; rw [zero_add, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases h : R 0 ∈ I ∧ X 1 ∈ I
      · rcases gStd_cases hw hZ h0 h.1 with hz0 | hz1
        · exact False.elim (h1 I h0 ⟨h.2, hz0⟩)
        · rw [zero_add] at hz1; simp [h, hz1]
      · simp [h]; split_ifs <;> linarith [f.nonneg I]
  have hm1 : gStdMass f R Z 1 ≤ gStdMass f R Y 1 := by
    unfold gStdMass
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    rw [h11, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases h : R 1 ∈ I ∧ Z 2 ∈ I
      · rcases gStd_cases hw hY h0 h.1 with hy1 | hy2
        · exact False.elim (h2 I h0 ⟨h.2, hy1⟩)
        · rw [h11] at hy2; simp [h, hy2]
      · simp [h]; split_ifs <;> linarith [f.nonneg I]
  have hbz := graph_std_prism_balance hw hR hZ 0
  have hby := graph_std_prism_balance hw hR hY 0
  rw [zero_add] at hbz hby; linarith

/-- Helper: one-way monotonicity `X ≤ D` (standard to shifted) via `(X 1, Z 0)` and `(Z 2, D 1)`. -/
lemma graph_std_to_sh_bridge_le {f : FracColoring G} (hw : f.weight = 3)
    {R X Z D : Fin 3 → V} (hR : ∀ a b : Fin 3, a ≠ b → G.Adj (R a) (R b))
    (hZ : IsGraphStdPrism f R Z) (hD : IsGraphShPrism f R D)
    (h1 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (X 1 ∈ I ∧ Z 0 ∈ I))
    (h2 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (Z 2 ∈ I ∧ D 1 ∈ I)) :
    gStdMass f R X 0 ≤ gShMass f R D 0 := by
  have hm0 : gStdMass f R X 0 ≤ gStdMass f R Z 0 := by
    unfold gStdMass; rw [zero_add, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases h : R 0 ∈ I ∧ X 1 ∈ I
      · rcases gStd_cases hw hZ h0 h.1 with hz0 | hz1
        · exact False.elim (h1 I h0 ⟨h.2, hz0⟩)
        · rw [zero_add] at hz1; simp [h, hz1]
      · simp [h]; split_ifs <;> linarith [f.nonneg I]
  have hm1 : gStdMass f R Z 1 ≤ gShMass f R D 1 := by
    unfold gStdMass gShMass
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    rw [h11, h12, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases h : R 1 ∈ I ∧ Z 2 ∈ I
      · rcases gSh_cases hw hD h0 h.1 with hd1 | hd0
        · exact False.elim (h2 I h0 ⟨h.2, hd1⟩)
        · rw [h12] at hd0; simp [h, hd0]
      · simp [h]; split_ifs <;> linarith [f.nonneg I]
  have hbz := graph_std_prism_balance hw hR hZ 0
  have hbd0 := graph_sh_prism_balance hw hR hD 0
  have hbd2 := graph_sh_prism_balance hw hR hD 2
  have h22 : (2 : Fin 3) + 2 = 1 := by decide
  rw [zero_add] at hbz hbd0; rw [h22] at hbd2; linarith

/-- Helper: reverse one-way monotonicity `Y ≤ X` via `(X 1, Z 2)` and `(Z 0, Y 1)` (`COVER` bridges). -/
lemma graph_cover_bridge_le {f : FracColoring G} (hw : f.weight = 3)
    {R X Z Y : Fin 3 → V} (hR : ∀ a b : Fin 3, a ≠ b → G.Adj (R a) (R b))
    (hX : IsGraphStdPrism f R X) (hZ : IsGraphStdPrism f R Z)
    (h1 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (X 1 ∈ I ∧ Z 2 ∈ I))
    (h2 : ∀ I : Finset V, f.w I ≠ 0 → ¬ (Z 0 ∈ I ∧ Y 1 ∈ I)) :
    gStdMass f R Y 0 ≤ gStdMass f R X 0 := by
  have hm0 : gStdMass f R Y 0 ≤ gStdMass f R Z 0 := by
    unfold gStdMass; rw [zero_add, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases h : R 0 ∈ I ∧ Y 1 ∈ I
      · rcases gStd_cases hw hZ h0 h.1 with hz0 | hz1
        · exact False.elim (h2 I h0 ⟨hz0, h.2⟩)
        · rw [zero_add] at hz1; simp [h, hz1]
      · simp [h]; split_ifs <;> linarith [f.nonneg I]
  have hm1 : gStdMass f R Z 1 ≤ gStdMass f R X 1 := by
    unfold gStdMass
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    rw [h11, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases h : R 1 ∈ I ∧ Z 2 ∈ I
      · rcases gStd_cases hw hX h0 h.1 with hx1 | hx2
        · exact False.elim (h1 I h0 ⟨hx1, h.2⟩)
        · rw [h11] at hx2; simp [h, hx2]
      · simp [h]; split_ifs <;> linarith [f.nonneg I]
  have hbz := graph_std_prism_balance hw hR hZ 0
  have hbx := graph_std_prism_balance hw hR hX 0
  rw [zero_add] at hbz hbx; linarith

/-- **Graph-level `COVER` module soundness** (`gStdMass y 0 ≤ 2 * gStdMass x 0`). -/
lemma graph_cover_step {f : FracColoring G} (hw : f.weight = 3)
    {R x za zb a b sel nv v2 zv y : Fin 3 → V}
    (hR : ∀ i j : Fin 3, i ≠ j → G.Adj (R i) (R j))
    (hx : IsGraphStdPrism f R x) (hza : IsGraphStdPrism f R za) (hzb : IsGraphStdPrism f R zb)
    (ha : IsGraphStdPrism f R a) (hb : IsGraphStdPrism f R b)
    (hsel : ∀ i j : Fin 3, i ≠ j → G.Adj (sel i) (sel j))
    (hnv : IsGraphStdPrism f R nv) (hv2 : IsGraphStdPrism f R v2) (hzv : IsGraphStdPrism f R zv)
    (e_x_za : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ za 2 ∈ I))
    (e_za_a : ∀ I, f.w I ≠ 0 → ¬ (za 0 ∈ I ∧ a 1 ∈ I))
    (e_x_zb : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ zb 2 ∈ I))
    (e_zb_b : ∀ I, f.w I ≠ 0 → ¬ (zb 0 ∈ I ∧ b 1 ∈ I))
    (e_sel_a : ∀ I, f.w I ≠ 0 → ¬ (sel 0 ∈ I ∧ a 0 ∈ I))
    (e_sel_b : ∀ I, f.w I ≠ 0 → ¬ (sel 1 ∈ I ∧ b 0 ∈ I))
    (e_sel_nv : ∀ I, f.w I ≠ 0 → ¬ (sel 2 ∈ I ∧ nv 0 ∈ I))
    (e_nv_v2 : ∀ I, f.w I ≠ 0 → ¬ (nv 1 ∈ I ∧ v2 1 ∈ I))
    (e_v2_zv : ∀ I, f.w I ≠ 0 → ¬ (v2 1 ∈ I ∧ zv 2 ∈ I))
    (e_zv_y : ∀ I, f.w I ≠ 0 → ¬ (zv 0 ∈ I ∧ y 1 ∈ I)) :
    gStdMass f R y 0 ≤ 2 * gStdMass f R x 0 := by
  have hax := graph_cover_bridge_le hw hR hx hza e_x_za e_za_a
  have hbx := graph_cover_bridge_le hw hR hx hzb e_x_zb e_zb_b
  have hyv2 := graph_cover_bridge_le hw hR hv2 hzv e_v2_zv e_zv_y
  have hv2_neg := graph_negEdge1_exact hw hR hnv hv2 e_nv_v2
  have hcov0 := (tri_exact_cover hw hR).1 0
  have hsel_uniq := (tri_exact_cover hw hsel).2
  have hcover3 : 1 ≤ gStdMass f R a 0 + gStdMass f R b 0 + gStdMass f R nv 0 := by
    rw [← hcov0]; unfold gStdMass
    rw [zero_add, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : f.w I = 0
    · simp [h0]
    · by_cases hR0 : R 0 ∈ I
      · obtain ⟨rs, hrs, _⟩ := hsel_uniq I h0
        fin_cases rs
        · rcases gStd_cases hw ha h0 hR0 with ha0 | ha1
          · exact False.elim (e_sel_a I h0 ⟨hrs, ha0⟩)
          · rw [zero_add] at ha1; simp [hR0, ha1]; split_ifs <;> linarith [f.nonneg I]
        · rcases gStd_cases hw hb h0 hR0 with hb0 | hb1
          · exact False.elim (e_sel_b I h0 ⟨hrs, hb0⟩)
          · rw [zero_add] at hb1; simp [hR0, hb1]; split_ifs <;> linarith [f.nonneg I]
        · rcases gStd_cases hw hnv h0 hR0 with hnv0 | hnv1
          · exact False.elim (e_sel_nv I h0 ⟨hrs, hnv0⟩)
          · rw [zero_add] at hnv1; simp [hR0, hnv1]; split_ifs <;> linarith [f.nonneg I]
      · simp [hR0]
  linarith

/-- **Graph-level `DISJ` module soundness** (`2 * gStdMass x 0 ≤ gStdMass y 0`). -/
lemma graph_disj_step {f : FracColoring G} (hw : f.weight = 3)
    {R x zc c zd d wp wb zw y : Fin 3 → V}
    (hR : ∀ i j : Fin 3, i ≠ j → G.Adj (R i) (R j))
    (hzc : IsGraphStdPrism f R zc) (hc : IsGraphStdPrism f R c)
    (hzd : IsGraphStdPrism f R zd) (hd : IsGraphShPrism f R d)
    (hwp : IsGraphStdPrism f R wp) (hwb : IsGraphStdPrism f R wb)
    (hzw : IsGraphStdPrism f R zw) (hy : IsGraphStdPrism f R y)
    (e_x_zc : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ zc 0 ∈ I))
    (e_zc_c : ∀ I, f.w I ≠ 0 → ¬ (zc 2 ∈ I ∧ c 1 ∈ I))
    (e_x_zd : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ zd 0 ∈ I))
    (e_zd_d : ∀ I, f.w I ≠ 0 → ¬ (zd 2 ∈ I ∧ d 1 ∈ I))
    (e_c_d : ∀ I, f.w I ≠ 0 → ¬ (c 1 ∈ I ∧ d 2 ∈ I))
    (e_c_wp : ∀ I, f.w I ≠ 0 → ¬ (c 1 ∈ I ∧ wp 0 ∈ I))
    (e_wp_wb : ∀ I, f.w I ≠ 0 → ¬ (wp 0 ∈ I ∧ wb 0 ∈ I))
    (e_d_wb : ∀ I, f.w I ≠ 0 → ¬ (d 2 ∈ I ∧ wb 1 ∈ I))
    (e_wp_zw : ∀ I, f.w I ≠ 0 → ¬ (wp 1 ∈ I ∧ zw 0 ∈ I))
    (e_zw_y : ∀ I, f.w I ≠ 0 → ¬ (zw 2 ∈ I ∧ y 1 ∈ I)) :
    2 * gStdMass f R x 0 ≤ gStdMass f R y 0 := by
  have hxc := graph_std_bridge_le hw hR hzc hc e_x_zc e_zc_c
  have hxd := graph_std_to_sh_bridge_le hw hR hzd hd e_x_zd e_zd_d
  have hwy := graph_std_bridge_le hw hR hzw hy e_wp_zw e_zw_y
  have hpack : gStdMass f R c 0 + gShMass f R d 0 ≤ gStdMass f R wp 0 := by
    have hdisj : Disjoint
        (univ.filter (fun I : Finset V => R 0 ∈ I ∧ c 1 ∈ I ∧ f.w I ≠ 0))
        (univ.filter (fun I : Finset V => R 0 ∈ I ∧ d 2 ∈ I ∧ f.w I ≠ 0)) := by
      rw [Finset.disjoint_filter]; intro I _ h1 h2; exact e_c_d I h1.2.2 ⟨h1.2.1, h2.2.1⟩
    have hsum : gStdMass f R c 0 + gShMass f R d 0 =
        ∑ I ∈ (univ.filter (fun I : Finset V => R 0 ∈ I ∧ c 1 ∈ I ∧ f.w I ≠ 0) ∪
          univ.filter (fun I : Finset V => R 0 ∈ I ∧ d 2 ∈ I ∧ f.w I ≠ 0)), f.w I := by
      rw [Finset.sum_union hdisj]; unfold gStdMass gShMass; rw [zero_add, zero_add]
      congr 1 <;> (rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun I _ => by by_cases h : f.w I = 0 <;> simp [h])
    rw [hsum]; unfold gStdMass; rw [zero_add]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_) (fun I _ _ => f.nonneg I)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    rcases hI with ⟨hR0, hc1, hne⟩ | ⟨hR0, hd2, hne⟩
    · refine ⟨hR0, ?_⟩
      rcases gStd_cases hw hwp hne hR0 with hwp0 | hwp1
      · exact False.elim (e_c_wp I hne ⟨hc1, hwp0⟩)
      · exact hwp1
    · refine ⟨hR0, ?_⟩
      rcases gStd_cases hw hwb hne hR0 with hwb0 | hwb1
      · rcases gStd_cases hw hwp hne hR0 with hwp0 | hwp1
        · exact False.elim (e_wp_wb I hne ⟨hwp0, hwb0⟩)
        · exact hwp1
      · exact False.elim (e_d_wb I hne ⟨hd2, hwb1⟩)
  linarith

/-- Graph-level pin `(R 0, X 0)` forces `1 ≤ gStdMass f R X 0`. -/
lemma graph_endPin {f : FracColoring G} (hw : f.weight = 3)
    {R X : Fin 3 → V} (hR : ∀ i j : Fin 3, i ≠ j → G.Adj (R i) (R j))
    (hX : IsGraphStdPrism f R X)
    (hpin : ∀ I : Finset V, f.w I ≠ 0 → ¬ (R 0 ∈ I ∧ X 0 ∈ I)) :
    1 ≤ gStdMass f R X 0 := by
  have hcov0 := (tri_exact_cover hw hR).1 0
  rw [← hcov0]; unfold gStdMass; rw [zero_add, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun I _ => ?_
  by_cases h0 : f.w I = 0
  · simp [h0]
  · by_cases hR0 : R 0 ∈ I
    · rcases gStd_cases hw hX h0 hR0 with hx0 | hx1
      · exact False.elim (hpin I h0 ⟨hR0, hx0⟩)
      · rw [zero_add] at hx1; simp [hR0, hx1]
    · simp [hR0]

end GraphLevel

/-! ### Part 2: Unified 20-tile catalogue for exact dyadic planar forcing -/

inductive DyadTile
  | topRail | topW2E0 | topS2E0 | topW1S0 | topW1E0 | topSel | topW0S1 | topEndPin
  | topW0E2 | topS0E2 | topShW1S2E2 | topW1S1E1 | topW0S0E1 | topW1E1
  | dyadTopU0 | dyadBotCenter | dyadTopLink | dyadBotLink | topZcC | topV2Zv
  deriving DecidableEq

def dCard : DyadTile → ℕ
  | .topRail       => 18
  | .topW2E0       => 27
  | .topS2E0       => 27
  | .topW1S0       => 30
  | .topW1E0       => 30
  | .topSel        => 21
  | .topW0S1       => 27
  | .topEndPin     => 27
  | .topW0E2       => 27
  | .topS0E2       => 27
  | .topShW1S2E2   => 33
  | .topW1S1E1     => 36
  | .topW0S0E1     => 33
  | .topW1E1       => 33
  | .dyadTopU0     => 36
  | .dyadBotCenter => 21
  | .dyadTopLink   => 18
  | .dyadBotLink   => 21
  | .topZcC        => 42
  | .topV2Zv       => 33

lemma dCard_le (t : DyadTile) : dCard t ≤ 42 := by cases t <;> decide

def dCoordsRaw : (t : DyadTile) → Fin (dCard t) → ℤ × ℤ
  | .topRail       => topRailCoords
  | .topW2E0       => topW2E0Coords
  | .topS2E0       => topS2E0Coords
  | .topW1S0       => topW1S0Coords
  | .topW1E0       => topW1E0Coords
  | .topSel        => topSelCoords
  | .topW0S1       => topW0S1Coords
  | .topEndPin     => topEndPinCoords
  | .topW0E2       => topW0E2Coords
  | .topS0E2       => topS0E2Coords
  | .topShW1S2E2   => topShW1S2E2Coords
  | .topW1S1E1     => topW1S1E1Coords
  | .topW0S0E1     => topW0S0E1Coords
  | .topW1E1       => topW1E1Coords
  | .dyadTopU0     => dyadTopU0Coords
  | .dyadBotCenter => dyadBotCenterCoords
  | .dyadTopLink   => dyadTopLinkCoords
  | .dyadBotLink   => dyadBotLinkCoords
  | .topZcC        => topZcCCoords
  | .topV2Zv       => topV2ZvCoords

def dGraph : (t : DyadTile) → SimpleGraph (Fin (dCard t))
  | .topRail       => topRailGraph
  | .topW2E0       => topW2E0Graph
  | .topS2E0       => topS2E0Graph
  | .topW1S0       => topW1S0Graph
  | .topW1E0       => topW1E0Graph
  | .topSel        => topSelGraph
  | .topW0S1       => topW0S1Graph
  | .topEndPin     => topEndPinGraph
  | .topW0E2       => topW0E2Graph
  | .topS0E2       => topS0E2Graph
  | .topShW1S2E2   => topShW1S2E2Graph
  | .topW1S1E1     => topW1S1E1Graph
  | .topW0S0E1     => topW0S0E1Graph
  | .topW1E1       => topW1E1Graph
  | .dyadTopU0     => dyadTopU0Graph
  | .dyadBotCenter => dyadBotCenterGraph
  | .dyadTopLink   => dyadTopLinkGraph
  | .dyadBotLink   => dyadBotLinkGraph
  | .topZcC        => topZcCGraph
  | .topV2Zv       => topV2ZvGraph

def dEdges : (t : DyadTile) → List (Fin (dCard t) × Fin (dCard t))
  | .topRail       => topRailEdges
  | .topW2E0       => topW2E0Edges
  | .topS2E0       => topS2E0Edges
  | .topW1S0       => topW1S0Edges
  | .topW1E0       => topW1E0Edges
  | .topSel        => topSelEdges
  | .topW0S1       => topW0S1Edges
  | .topEndPin     => topEndPinEdges
  | .topW0E2       => topW0E2Edges
  | .topS0E2       => topS0E2Edges
  | .topShW1S2E2   => topShW1S2E2Edges
  | .topW1S1E1     => topW1S1E1Edges
  | .topW0S0E1     => topW0S0E1Edges
  | .topW1E1       => topW1E1Edges
  | .dyadTopU0     => dyadTopU0Edges
  | .dyadBotCenter => dyadBotCenterEdges
  | .dyadTopLink   => dyadTopLinkEdges
  | .dyadBotLink   => dyadBotLinkEdges
  | .topZcC        => topZcCEdges
  | .topV2Zv       => topV2ZvEdges

def dAdjBool (t : DyadTile) (u v : Fin (dCard t)) : Bool :=
  (u != v) && ((dEdges t).elem (u, v) || (dEdges t).elem (v, u))

lemma dAdjBool_iff (t : DyadTile) (u v : Fin (dCard t)) :
    dAdjBool t u v = true ↔ (dGraph t).Adj u v := by
  unfold dAdjBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.elem_eq_mem, decide_eq_true_eq]
  cases t <;> rfl

/-- Unified tile projection into `Fin 3 × Fin 3`:
`0` = rail/reference, `1` = primary prism (or `WX`/`sel`), `2` = secondary prism (`WY` in `topZcC`/`topV2Zv`). -/
def dProj : (t : DyadTile) → Fin (dCard t) → Fin 3 × Fin 3
  | .topRail       => fun v => (if (topRailProj v).1 then 1 else 0, (topRailProj v).2)
  | .topW2E0       => fun v => (if (topW2E0Proj v).1 then 1 else 0, (topW2E0Proj v).2)
  | .topS2E0       => fun v => (if (topS2E0Proj v).1 then 1 else 0, (topS2E0Proj v).2)
  | .topW1S0       => fun v => (if (topW1S0Proj v).1 then 1 else 0, (topW1S0Proj v).2)
  | .topW1E0       => fun v => (if (topW1E0Proj v).1 then 1 else 0, (topW1E0Proj v).2)
  | .topSel        => fun v => (if (topSelProj v).1 then 1 else 0, (topSelProj v).2)
  | .topW0S1       => fun v => (if (topW0S1Proj v).1 then 1 else 0, (topW0S1Proj v).2)
  | .topEndPin     => fun v => (if (topEndPinProj v).1 then 1 else 0, (topEndPinProj v).2)
  | .topW0E2       => fun v => (if (topW0E2Proj v).1 then 1 else 0, (topW0E2Proj v).2)
  | .topS0E2       => fun v => (if (topS0E2Proj v).1 then 1 else 0, (topS0E2Proj v).2)
  | .topShW1S2E2   => fun v => (if (topShW1S2E2Proj v).1 then 1 else 0, (topShW1S2E2Proj v).2)
  | .topW1S1E1     => fun v => (if (topW1S1E1Proj v).1 then 1 else 0, (topW1S1E1Proj v).2)
  | .topW0S0E1     => fun v => (if (topW0S0E1Proj v).1 then 1 else 0, (topW0S0E1Proj v).2)
  | .topW1E1       => fun v => (if (topW1E1Proj v).1 then 1 else 0, (topW1E1Proj v).2)
  | .dyadTopU0     => fun v => (if (dyadTopU0Proj v).1 then 1 else 0, (dyadTopU0Proj v).2)
  | .dyadBotCenter => fun v => (if (dyadBotCenterProj v).1 then 1 else 0, (dyadBotCenterProj v).2)
  | .dyadTopLink   => fun v => (if (dyadTopLinkProj v).1 then 1 else 0, (dyadTopLinkProj v).2)
  | .dyadBotLink   => fun v => (if (dyadBotLinkProj v).1 then 1 else 0, (dyadBotLinkProj v).2)
  | .topZcC        => topZcCProj
  | .topV2Zv       => topV2ZvProj

lemma d_embed (t : DyadTile) :
    IsStraightLineEmbedding (dGraph t) (fun v => intToReal (dCoordsRaw t v)) := by
  cases t
  · exact topRail_embed
  · exact topW2E0_embed
  · exact topS2E0_embed
  · exact topW1S0_embed
  · exact topW1E0_embed
  · exact topSel_embed
  · exact topW0S1_embed
  · exact topEndPin_embed
  · exact topW0E2_embed
  · exact topS0E2_embed
  · exact topShW1S2E2_embed
  · exact topW1S1E1_embed
  · exact topW0S0E1_embed
  · exact topW1E1_embed
  · exact dyadTopU0_embed
  · exact dyadBotCenter_embed
  · exact dyadTopLink_embed
  · exact dyadBotLink_embed
  · exact topZcC_embed
  · exact topV2Zv_embed

lemma d_box (t : DyadTile) (v : Fin (dCard t)) :
    100 ≤ (dCoordsRaw t v).1 ∧ (dCoordsRaw t v).1 ≤ 900 ∧
    100 ≤ (dCoordsRaw t v).2 ∧ (dCoordsRaw t v).2 ≤ 900 := by
  cases t
  · exact topRail_box v
  · exact topW2E0_box v
  · exact topS2E0_box v
  · exact topW1S0_box v
  · exact topW1E0_box v
  · exact topSel_box v
  · exact topW0S1_box v
  · exact topEndPin_box v
  · exact topW0E2_box v
  · exact topS0E2_box v
  · exact topShW1S2E2_box v
  · exact topW1S1E1_box v
  · exact topW0S0E1_box v
  · exact topW1E1_box v
  · exact dyadTopU0_box v
  · exact dyadBotCenter_box v
  · exact dyadTopLink_box v
  · exact dyadBotLink_box v
  · exact topZcC_box v
  · exact topV2Zv_box v

/-- West rail ports (`y = 850, 750, 650` unreflected; `150, 250, 350` for `dyadBotLink`). -/
def dW0 : (t : DyadTile) → Fin (dCard t)
  | .topRail => topRail_W0 | .topW2E0 => topW2E0_W0 | .topS2E0 => topS2E0_W0
  | .topW1S0 => topW1S0_W0 | .topW1E0 => topW1E0_W0 | .topSel => topSel_W0
  | .topW0S1 => topW0S1_W0 | .topEndPin => topEndPin_W0 | .topW0E2 => topW0E2_W0
  | .topS0E2 => topS0E2_W0 | .topShW1S2E2 => topShW1S2E2_W0 | .topW1S1E1 => topW1S1E1_W0
  | .topW0S0E1 => topW0S0E1_W0 | .topW1E1 => topW1E1_W0 | .dyadTopU0 => dyadTopU0_WL0
  | .dyadBotCenter => dyadBotCenter_WL0 | .dyadTopLink => dyadTopLink_W0
  | .dyadBotLink => dyadBotLink_W0 | .topZcC => topZcC_W0 | .topV2Zv => topV2Zv_W0

def dW1 : (t : DyadTile) → Fin (dCard t)
  | .topRail => topRail_W1 | .topW2E0 => topW2E0_W1 | .topS2E0 => topS2E0_W1
  | .topW1S0 => topW1S0_W1 | .topW1E0 => topW1E0_W1 | .topSel => topSel_W1
  | .topW0S1 => topW0S1_W1 | .topEndPin => topEndPin_W1 | .topW0E2 => topW0E2_W1
  | .topS0E2 => topS0E2_W1 | .topShW1S2E2 => topShW1S2E2_W1 | .topW1S1E1 => topW1S1E1_W1
  | .topW0S0E1 => topW0S0E1_W1 | .topW1E1 => topW1E1_W1 | .dyadTopU0 => dyadTopU0_WL1
  | .dyadBotCenter => dyadBotCenter_WL1 | .dyadTopLink => dyadTopLink_W1
  | .dyadBotLink => dyadBotLink_W1 | .topZcC => topZcC_W1 | .topV2Zv => topV2Zv_W1

def dW2 : (t : DyadTile) → Fin (dCard t)
  | .topRail => topRail_R00 | .topW2E0 => topW2E0_R00 | .topS2E0 => topS2E0_R00
  | .topW1S0 => topW1S0_R00 | .topW1E0 => topW1E0_R00 | .topSel => topSel_R00
  | .topW0S1 => topW0S1_R00 | .topEndPin => topEndPin_R00 | .topW0E2 => topW0E2_W2
  | .topS0E2 => topS0E2_W2 | .topShW1S2E2 => topShW1S2E2_W2 | .topW1S1E1 => topW1S1E1_W2
  | .topW0S0E1 => topW0S0E1_W2 | .topW1E1 => topW1E1_W2 | .dyadTopU0 => dyadTopU0_WL2
  | .dyadBotCenter => dyadBotCenter_WL2 | .dyadTopLink => dyadTopLink_W2
  | .dyadBotLink => dyadBotLink_W2 | .topZcC => topZcC_W2 | .topV2Zv => topV2Zv_W2

/-- East rail ports (`y = 850, 750, 650` unreflected; unused on link tiles). -/
def dE0 : (t : DyadTile) → Fin (dCard t)
  | .topRail => topRail_E0 | .topW2E0 => topW2E0_E0 | .topS2E0 => topS2E0_E0
  | .topW1S0 => topW1S0_E0 | .topW1E0 => topW1E0_E0 | .topSel => topSel_E0
  | .topW0S1 => topW0S1_E0 | .topEndPin => topEndPin_E0 | .topW0E2 => topW0E2_E0
  | .topS0E2 => topS0E2_E0 | .topShW1S2E2 => topShW1S2E2_E0 | .topW1S1E1 => topW1S1E1_E0
  | .topW0S0E1 => topW0S0E1_E0 | .topW1E1 => topW1E1_E0 | .dyadTopU0 => dyadTopU0_E0
  | .dyadBotCenter => dyadBotCenter_E0 | .dyadTopLink => ⟨0, by decide⟩
  | .dyadBotLink => ⟨0, by decide⟩ | .topZcC => topZcC_E0 | .topV2Zv => topV2Zv_E0

def dE1 : (t : DyadTile) → Fin (dCard t)
  | .topRail => topRail_R11 | .topW2E0 => topW2E0_R11 | .topS2E0 => topS2E0_R11
  | .topW1S0 => topW1S0_R11 | .topW1E0 => topW1E0_R11 | .topSel => topSel_R11
  | .topW0S1 => topW0S1_R11 | .topEndPin => topEndPin_R11 | .topW0E2 => topW0E2_E1
  | .topS0E2 => topS0E2_E1 | .topShW1S2E2 => topShW1S2E2_E1 | .topW1S1E1 => topW1S1E1_E1
  | .topW0S0E1 => topW0S0E1_E1 | .topW1E1 => topW1E1_E1 | .dyadTopU0 => dyadTopU0_E1
  | .dyadBotCenter => dyadBotCenter_E1 | .dyadTopLink => ⟨0, by decide⟩
  | .dyadBotLink => ⟨0, by decide⟩ | .topZcC => topZcC_E1 | .topV2Zv => topV2Zv_E1

def dE2 : (t : DyadTile) → Fin (dCard t)
  | .topRail => topRail_E2 | .topW2E0 => topW2E0_E2 | .topS2E0 => topS2E0_E2
  | .topW1S0 => topW1S0_E2 | .topW1E0 => topW1E0_E2 | .topSel => topSel_E2
  | .topW0S1 => topW0S1_E2 | .topEndPin => topEndPin_E2 | .topW0E2 => topW0E2_E2
  | .topS0E2 => topS0E2_E2 | .topShW1S2E2 => topShW1S2E2_E2 | .topW1S1E1 => topW1S1E1_E2
  | .topW0S0E1 => topW0S0E1_E2 | .topW1E1 => topW1E1_E2 | .dyadTopU0 => dyadTopU0_E2
  | .dyadBotCenter => dyadBotCenter_E2 | .dyadTopLink => ⟨0, by decide⟩
  | .dyadBotLink => ⟨0, by decide⟩ | .topZcC => topZcC_E2 | .topV2Zv => topV2Zv_E2

/-- Raw West/East/South signal ports (before any `reflectX`/`reflectY`). -/
def dPW? : (t : DyadTile) → Option (Fin (dCard t))
  | .topW2E0     => some topW2E0_X2
  | .topW1S0     => some topW1S0_X1
  | .topW1E0     => some topW1E0_X1
  | .topSel      => some topSel_S1
  | .topW0S1     => some topW0S1_X0
  | .topEndPin   => some topEndPin_X1
  | .topW0E2     => some topW0E2_PW
  | .topShW1S2E2 => some topShW1S2E2_PW
  | .topW1S1E1   => some topW1S1E1_PW
  | .topW0S0E1   => some topW0S0E1_PW
  | .topW1E1     => some topW1E1_PW
  | .dyadTopU0   => some dyadTopU0_PW
  | .topZcC      => some topZcC_PW
  | _            => none

def dPE? : (t : DyadTile) → Option (Fin (dCard t))
  | .topW2E0     => some topW2E0_X0
  | .topS2E0     => some topS2E0_X0
  | .topW1E0     => some topW1E0_X0
  | .topSel      => some topSel_S2
  | .topW0E2     => some topW0E2_PE
  | .topS0E2     => some topS0E2_PE
  | .topShW1S2E2 => some topShW1S2E2_PE
  | .topW1S1E1   => some topW1S1E1_PE
  | .topW0S0E1   => some topW0S0E1_PE
  | .topW1E1     => some topW1E1_PE
  | .dyadTopU0   => some dyadTopU0_PE
  | .topZcC      => some topZcC_PE
  | .topV2Zv     => some topV2Zv_PE
  | _            => none

def dPS? : (t : DyadTile) → Option (Fin (dCard t))
  | .topS2E0     => some topS2E0_X2
  | .topW1S0     => some topW1S0_X0
  | .topSel      => some topSel_S0
  | .topW0S1     => some topW0S1_X1
  | .topS0E2     => some topS0E2_PS
  | .topShW1S2E2 => some topShW1S2E2_PS
  | .topW1S1E1   => some topW1S1E1_PS
  | .topW0S0E1   => some topW0S0E1_PS
  | .topZcC      => some topZcC_PS
  | .topV2Zv     => some topV2Zv_PS
  | _            => none

/-- Rail triangles `R0` (West-side) and `R1` (East-side) of every tile. -/
def dR0 : (t : DyadTile) → Fin 3 → Fin (dCard t)
  | .topRail => topRail_R0 | .topW2E0 => topW2E0_R0 | .topS2E0 => topS2E0_R0
  | .topW1S0 => topW1S0_R0 | .topW1E0 => topW1E0_R0 | .topSel => topSel_R0
  | .topW0S1 => topW0S1_R0 | .topEndPin => topEndPin_R0 | .topW0E2 => topW0E2_R0
  | .topS0E2 => topS0E2_R0 | .topShW1S2E2 => topShW1S2E2_R0 | .topW1S1E1 => topW1S1E1_R0
  | .topW0S0E1 => topW0S0E1_R0 | .topW1E1 => topW1E1_R0 | .dyadTopU0 => dyadTopU0_R0
  | .dyadBotCenter => dyadBotCenter_R0 | .dyadTopLink => dyadTopLink_R0
  | .dyadBotLink => dyadBotLink_R0 | .topZcC => topZcC_R0 | .topV2Zv => topV2Zv_R0

def dR1 : (t : DyadTile) → Fin 3 → Fin (dCard t)
  | .topRail => topRail_R1 | .topW2E0 => topW2E0_R1 | .topS2E0 => topS2E0_R1
  | .topW1S0 => topW1S0_R1 | .topW1E0 => topW1E0_R1 | .topSel => topSel_R1
  | .topW0S1 => topW0S1_R1 | .topEndPin => topEndPin_R1 | .topW0E2 => topW0E2_R1
  | .topS0E2 => topS0E2_R1 | .topShW1S2E2 => topShW1S2E2_R1 | .topW1S1E1 => topW1S1E1_R1
  | .topW0S0E1 => topW0S0E1_R1 | .topW1E1 => topW1E1_R1 | .dyadTopU0 => dyadTopU0_R1
  | .dyadBotCenter => dyadBotCenter_R1 | .dyadTopLink => dyadTopLink_R1
  | .dyadBotLink => dyadBotLink_R1 | .topZcC => topZcC_R1 | .topV2Zv => topV2Zv_R1

/-- Decidable veto-edge indicator inside `dyadTopU0`. -/
def dIsVetoPair (t : DyadTile) (u v : Fin (dCard t)) : Bool :=
  match t with
  | .dyadTopU0 =>
      (u == dyadTopU0_vetoU && v == dyadTopU0_vetoV) ||
      (u == dyadTopU0_vetoV && v == dyadTopU0_vetoU)
  | _ => false

lemma dW_coords (t : DyadTile) (h : t ≠ .dyadBotLink) :
    dCoordsRaw t (dW0 t) = (100, 850) ∧
    dCoordsRaw t (dW1 t) = (100, 750) ∧
    dCoordsRaw t (dW2 t) = (100, 650) := by
  cases t <;> first | exact absurd rfl h | decide

lemma dBotLink_W_coords :
    dCoordsRaw .dyadBotLink (dW0 .dyadBotLink) = (100, 150) ∧
    dCoordsRaw .dyadBotLink (dW1 .dyadBotLink) = (100, 250) ∧
    dCoordsRaw .dyadBotLink (dW2 .dyadBotLink) = (100, 350) := by decide

lemma dE_coords (t : DyadTile) (h1 : t ≠ .dyadTopLink) (h2 : t ≠ .dyadBotLink) :
    dCoordsRaw t (dE0 t) = (900, 850) ∧
    dCoordsRaw t (dE1 t) = (900, 750) ∧
    dCoordsRaw t (dE2 t) = (900, 650) := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide

lemma dPW_coords (t : DyadTile) (v : Fin (dCard t)) (h : dPW? t = some v) :
    dCoordsRaw t v = (100, 350) := by
  cases t <;> simp [dPW?] at h <;> cases h <;> decide

lemma dPE_coords (t : DyadTile) (v : Fin (dCard t)) (h : dPE? t = some v) :
    dCoordsRaw t v = (900, 350) := by
  cases t <;> simp [dPE?] at h <;> cases h <;> decide

lemma dPS_coords (t : DyadTile) (v : Fin (dCard t)) (h : dPS? t = some v) :
    dCoordsRaw t v = (500, 100) := by
  cases t <;> simp [dPS?] at h <;> cases h <;> decide

lemma dLink_vert_coords :
    dCoordsRaw .dyadBotLink dyadBotLink_N0 = (350, 900) ∧
    dCoordsRaw .dyadBotLink dyadBotLink_N1 = (500, 900) ∧
    dCoordsRaw .dyadBotLink dyadBotLink_N2 = (650, 900) ∧
    dCoordsRaw .dyadTopLink dyadTopLink_S2 = (350, 100) ∧
    dCoordsRaw .dyadTopLink dyadTopLink_S1 = (500, 100) ∧
    dCoordsRaw .dyadTopLink dyadTopLink_S0 = (650, 100) := by decide

/-! ### Part 3: The `(12 * k + 4) × 2` stride-6 planar tile grid & `ℝ²` straight-line planarity -/

/-- Complement parameter `q = 2 ^ k - p` (also odd and `< 2 ^ k`). -/
def dyadQ (p k : ℕ) : ℕ := 2 ^ k - p

/-- Grid cell `(col, top)` with `12 * k + 4` columns and `2` rows (`false` = Bot, `true` = Top). -/
abbrev DyadCell (k : ℕ) := Fin (12 * k + 4) × Bool

/-- 4-column `COVER` tile at offset `s ∈ {0, 1, 2, 3}`, row `top`. -/
def coverTile (s : ℕ) (top : Bool) : DyadTile :=
  if top then
    if s = 0 then .topW1S1E1
    else if s = 1 then .topW2E0
    else if s = 2 then .topW1S0
    else .topV2Zv
  else
    if s = 0 then .topS2E0
    else if s = 1 then .topW1E0
    else if s = 2 then .topSel
    else .topW0S1

/-- 4-column `DISJ` tile at offset `s ∈ {0, 1, 2, 3}`, row `top`. -/
def disjTile (s : ℕ) (top : Bool) : DyadTile :=
  if top then
    if s = 0 then .topW1S1E1
    else if s = 1 then .topZcC
    else if s = 2 then .topW0S0E1
    else .topW0E2
  else
    if s = 0 then .topS0E2
    else if s = 1 then .topShW1S2E2
    else if s = 2 then .topW1S0
    else .topRail

/-- 6-column step tile at offset `s ∈ {0, 1, 2, 3, 4, 5}`:
- `isLeft = true, bit = 0`: `COVER(0..3) → NEG(4) → NEG(5)`
- `isLeft = true, bit = 1`: `NEG(0) → DISJ(1..4) → NEG(5)`
- `isLeft = false, bit = 0`: `DISJ(0..3) → NEG(4) → NEG(5)`
- `isLeft = false, bit = 1`: `NEG(0) → COVER(1..4) → NEG(5)` -/
def stepTile (isLeft : Bool) (bit s : ℕ) (top : Bool) : DyadTile :=
  if bit = 0 then
    if s < 4 then (if isLeft then coverTile s top else disjTile s top)
    else (if top then .topW1E1 else .topRail)
  else
    if s = 0 ∨ s = 5 then (if top then .topW1E1 else .topRail)
    else (if isLeft then disjTile (s - 1) top else coverTile (s - 1) top)

/-- Tile kind placed at cell `(col, top)` of the `(12 * k + 4) × 2` exact-dyadic grid. -/
def dyadKind (p k : ℕ) (c : DyadCell k) : DyadTile :=
  let col := c.1.val
  let top := c.2
  if col = 0 then
    if top then .topEndPin else .topRail
  else if col < 6 * k + 1 then
    let dist := 6 * k - col
    let i := dist / 6
    let s := dist % 6
    stepTile true (dyadicStepBit (dyadQ p k) k i) s top
  else if col = 6 * k + 1 then
    if top then .dyadTopU0 else .dyadBotCenter
  else if col < 12 * k + 2 then
    let dist := col - (6 * k + 2)
    let i := dist / 6
    let s := dist % 6
    stepTile false (dyadicStepBit (dyadQ p k) k i) s top
  else if col = 12 * k + 2 then
    if top then .topW1E1 else .topRail
  else
    if top then .dyadTopLink else .dyadBotLink

/-- Horizontal reflection flag (`true` on the Left branch `col < 6 * k + 1`). -/
def dyadRX (k : ℕ) (c : DyadCell k) : Bool := decide (c.1.val < 6 * k + 1)

/-- Vertical reflection flag (`true` on Bottom row except `dyadBotLink` at `12 * k + 3`). -/
def dyadRY (k : ℕ) (c : DyadCell k) : Bool := !c.2 && decide (c.1.val < 12 * k + 3)

/-- Vertex type of the planar exact-dyadic graph for `(p, k)`. -/
abbrev DyadVert (p k : ℕ) := Σ c : DyadCell k, Fin (dCard (dyadKind p k c))

/-- Oriented West/East rail & signal ports of cell `c` (accounting for `dyadRX`). -/
def cellWestR0 (p k : ℕ) (c : DyadCell k) : Fin (dCard (dyadKind p k c)) :=
  if dyadRX k c then dE0 (dyadKind p k c) else dW0 (dyadKind p k c)

def cellWestR1 (p k : ℕ) (c : DyadCell k) : Fin (dCard (dyadKind p k c)) :=
  if dyadRX k c then dE1 (dyadKind p k c) else dW1 (dyadKind p k c)

def cellWestR2 (p k : ℕ) (c : DyadCell k) : Fin (dCard (dyadKind p k c)) :=
  if dyadRX k c then dE2 (dyadKind p k c) else dW2 (dyadKind p k c)

def cellEastR0 (p k : ℕ) (c : DyadCell k) : Fin (dCard (dyadKind p k c)) :=
  if dyadRX k c then dW0 (dyadKind p k c) else dE0 (dyadKind p k c)

def cellEastR1 (p k : ℕ) (c : DyadCell k) : Fin (dCard (dyadKind p k c)) :=
  if dyadRX k c then dW1 (dyadKind p k c) else dE1 (dyadKind p k c)

def cellEastR2 (p k : ℕ) (c : DyadCell k) : Fin (dCard (dyadKind p k c)) :=
  if dyadRX k c then dW2 (dyadKind p k c) else dE2 (dyadKind p k c)

def cellWestSig? (p k : ℕ) (c : DyadCell k) : Option (Fin (dCard (dyadKind p k c))) :=
  if dyadRX k c then dPE? (dyadKind p k c) else dPW? (dyadKind p k c)

def cellEastSig? (p k : ℕ) (c : DyadCell k) : Option (Fin (dCard (dyadKind p k c))) :=
  if dyadRX k c then dPW? (dyadKind p k c) else dPE? (dyadKind p k c)

/-- Directed horizontal bridge from `(col, top)` to `(col + 1, top)` (`3` rail edges + optional signal edge). -/
def dyadHBridge (p k : ℕ) (a b : DyadVert p k) : Prop :=
  a.1.2 = b.1.2 ∧ a.1.1.val + 1 = b.1.1.val ∧
  ((a.2 = cellEastR0 p k a.1 ∧ b.2 = cellWestR0 p k b.1) ∨
   (a.2 = cellEastR1 p k a.1 ∧ b.2 = cellWestR1 p k b.1) ∨
   (a.2 = cellEastR2 p k a.1 ∧ b.2 = cellWestR2 p k b.1) ∨
   (cellEastSig? p k a.1 = some a.2 ∧ cellWestSig? p k b.1 = some b.2))

/-- Directed vertical bridge from `(col, false)` to `(col, true)` (`3` rail-link edges at `12*k+3`,
or `1` signal edge at `x = 500` when both tiles have `dPS?`). -/
def dyadVBridge (p k : ℕ) (a b : DyadVert p k) : Prop :=
  a.1.1 = b.1.1 ∧ a.1.2 = false ∧ b.1.2 = true ∧
  ((a.1.1.val = 12 * k + 3 ∧
      ((HEq a.2 dyadBotLink_N0 ∧ HEq b.2 dyadTopLink_S2) ∨
       (HEq a.2 dyadBotLink_N1 ∧ HEq b.2 dyadTopLink_S1) ∨
       (HEq a.2 dyadBotLink_N2 ∧ HEq b.2 dyadTopLink_S0))) ∨
   (a.1.1.val < 12 * k + 3 ∧
      dPS? (dyadKind p k a.1) = some a.2 ∧
      dPS? (dyadKind p k b.1) = some b.2))

/-- The planar exact-dyadic graph **with** the marked veto edge included (as `TileGrid.graph`). -/
def planarDyadicGraphPlus (p k : ℕ) : SimpleGraph (DyadVert p k) where
  Adj x y := x ≠ y ∧
    ((∃ h : x.1 = y.1, (dGraph (dyadKind p k y.1)).Adj (h ▸ x.2) y.2) ∨
     dyadHBridge p k x y ∨ dyadHBridge p k y x ∨
     dyadVBridge p k x y ∨ dyadVBridge p k y x)
  symm := ⟨fun x y ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hcell, hadj⟩ | hb | hb | vb | vb
    · left; rcases x with ⟨cx, vx⟩; rcases y with ⟨cy, vy⟩
      dsimp at hcell; subst hcell; exact ⟨rfl, (dGraph _).symm.symm _ _ hadj⟩
    · right; right; left; exact hb
    · right; left; exact hb
    · right; right; right; right; exact vb
    · right; right; right; left; exact vb⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Center cell `(6 * k + 1, true)` carrying `dyadTopU0` and the marked veto edge. -/
def dyadVetoCell (k : ℕ) : DyadCell k := (⟨6 * k + 1, by omega⟩, true)

lemma dyadKind_vetoCell (p k : ℕ) : dyadKind p k (dyadVetoCell k) = .dyadTopU0 := by
  unfold dyadKind dyadVetoCell; dsimp; simp

def dyadVetoU (p k : ℕ) : DyadVert p k :=
  ⟨dyadVetoCell k, (dyadKind_vetoCell p k).symm ▸ dyadTopU0_vetoU⟩

def dyadVetoV (p k : ℕ) : DyadVert p k :=
  ⟨dyadVetoCell k, (dyadKind_vetoCell p k).symm ▸ dyadTopU0_vetoV⟩

/-- The planar exact-dyadic base graph `G_{p,k}` (with the marked veto edge removed). -/
def planarDyadicGraph (p k : ℕ) : SimpleGraph (DyadVert p k) where
  Adj x y := (planarDyadicGraphPlus p k).Adj x y ∧
    ¬ ((x = dyadVetoU p k ∧ y = dyadVetoV p k) ∨ (x = dyadVetoV p k ∧ y = dyadVetoU p k))
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨(planarDyadicGraphPlus p k).symm.symm _ _ h1, fun h => h2 (by tauto)⟩⟩
  loopless := ⟨fun _ h => (planarDyadicGraphPlus p k).loopless.irrefl _ h.1⟩

lemma planarDyadicGraph_sup_veto (p k : ℕ) :
    planarDyadicGraph p k ⊔ edge (dyadVetoU p k) (dyadVetoV p k) = planarDyadicGraphPlus p k := by
  have hne : dyadVetoU p k ≠ dyadVetoV p k := by
    intro h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have hgen : ∀ (t : DyadTile) (he : t = .dyadTopU0),
        (he.symm ▸ dyadTopU0_vetoU : Fin (dCard t)) ≠ (he.symm ▸ dyadTopU0_vetoV) := fun t he => by subst he; decide
    exact hgen _ (dyadKind_vetoCell p k) h2
  have hadj_veto : (planarDyadicGraphPlus p k).Adj (dyadVetoU p k) (dyadVetoV p k) := by
    refine ⟨hne, Or.inl ⟨rfl, ?_⟩⟩
    have hgen : ∀ (t : DyadTile) (he : t = .dyadTopU0),
        (dGraph t).Adj (he.symm ▸ dyadTopU0_vetoU) (he.symm ▸ dyadTopU0_vetoV) := fun t he => by
      subst he; exact (dAdjBool_iff .dyadTopU0 _ _).1 (by decide)
    exact hgen _ (dyadKind_vetoCell p k)
  ext x y
  simp only [SimpleGraph.sup_adj, planarDyadicGraph, edge, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩)
    · exact h1
    · rw [h1, h2]; exact hadj_veto
    · rw [h1, h2]; exact (planarDyadicGraphPlus p k).symm.symm _ _ hadj_veto
  · intro h
    by_cases hv : (x = dyadVetoU p k ∧ y = dyadVetoV p k) ∨ (x = dyadVetoV p k ∧ y = dyadVetoU p k)
    · right; exact ⟨hv, (planarDyadicGraphPlus p k).ne_of_adj h⟩
    · left; exact ⟨h, hv⟩

private lemma dyadKind_ne_links {p k : ℕ} {c : DyadCell k} (hc : c.1.val < 12 * k + 3) :
    dyadKind p k c ≠ .dyadTopLink ∧ dyadKind p k c ≠ .dyadBotLink := by
  have hcov : ∀ s top, coverTile s top ≠ .dyadTopLink ∧ coverTile s top ≠ .dyadBotLink := fun s top => by
    unfold coverTile; cases top <;> simp <;> split_ifs <;> simp
  have hdisj : ∀ s top, disjTile s top ≠ .dyadTopLink ∧ disjTile s top ≠ .dyadBotLink := fun s top => by
    unfold disjTile; cases top <;> simp <;> split_ifs <;> simp
  have hstep : ∀ isL bit s top, stepTile isL bit s top ≠ .dyadTopLink ∧ stepTile isL bit s top ≠ .dyadBotLink := by
    intro isL bit s top; unfold stepTile
    split_ifs <;> first | exact hcov _ _ | exact hdisj _ _ | simp
  unfold dyadKind; dsimp
  split_ifs
  · simp
  · simp
  · exact hstep _ _ _ _
  · simp
  · simp
  · exact hstep _ _ _ _
  · simp
  · simp
  · omega
  · omega

/-- Oriented cell coordinates inside `[100, 900]²`. -/
def dyadCellCoords (p k : ℕ) (c : DyadCell k) (v : Fin (dCard (dyadKind p k c))) : ℤ × ℤ :=
  applyReflect (dyadRX k c) (dyadRY k c) (dCoordsRaw (dyadKind p k c) v)

/-- Cell position in `ℤ × ℤ`: column `0..12k+3`, row `0` (Bot) or `1` (Top). -/
def dyadCellPos (k : ℕ) (c : DyadCell k) : ℤ × ℤ :=
  (c.1.val, if c.2 then 1 else 0)

/-- `TileGrid` instance certifying straight-line planarity of `planarDyadicGraphPlus p k` in `ℝ²`! -/
def dyadTileGrid (p k : ℕ) : TileGrid (DyadCell k) (fun c => Fin (dCard (dyadKind p k c))) where
  M := 1000
  B := 100
  hB := by decide
  hBM := by decide
  cellPos := dyadCellPos k
  cellPos_inj := fun a b h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    unfold dyadCellPos at h1 h2; dsimp at h1 h2
    have hc1 : a.1 = b.1 := Fin.ext (by exact_mod_cast h1)
    have hc2 : a.2 = b.2 := by cases ha : a.2 <;> cases hb : b.2 <;> simp [ha, hb] at h2 ⊢
    exact Prod.ext hc1 hc2
  loc := dyadCellCoords p k
  loc_box c v := reflect_box (d_box (dyadKind p k c) v)
  G := planarDyadicGraphPlus p k
  cell_embed c := by
    have hemb := reflect_embed (dyadRX k c) (dyadRY k c) (d_embed (dyadKind p k c))
    have hle : (planarDyadicGraphPlus p k).comap (Sigma.mk c) ≤ dGraph (dyadKind p k c) := by
      intro u v huv
      rcases huv with ⟨_, ⟨hcell, hadj⟩ | hb | hb | vb | vb⟩
      · exact hadj
      · exfalso; have := hb.2.1; dsimp at this; omega
      · exfalso; have := hb.2.1; dsimp at this; omega
      · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
      · exfalso; have h1 := vb.2.1; have h2 := vb.2.2.1; dsimp at h1 h2; rw [h1] at h2; cases h2
    refine ⟨hemb.1, fun u v w huv hwu hwv => hemb.2.1 u v w (hle huv) hwu hwv,
      fun u v x y huv hxy hux huy hvx hvy => hemb.2.2 u v x y (hle huv) (hle hxy) hux huy hvx hvy⟩
  inter_bridge := fun {c1 c2 u v} hne hadj => by
    have hH_ok : ∀ {cL cR : DyadCell k} {uL : Fin (dCard (dyadKind p k cL))} {uR : Fin (dCard (dyadKind p k cR))},
        dyadHBridge p k ⟨cL, uL⟩ ⟨cR, uR⟩ → IsHBridge 1000 100 (dyadCellPos k) (dyadCellCoords p k) cL cR uL uR := by
      intro cL cR uL uR ⟨htop, hcol, hports⟩
      dsimp at htop hcol hports
      have hLlt : cL.1.val < 12 * k + 3 := by have := cR.1.isLt; omega
      have hLne := dyadKind_ne_links (p := p) hLlt
      have hLry : dyadRY k cL = !cL.2 := by unfold dyadRY; simp [hLlt]
      have hEast_coords :
          dyadCellCoords p k cL (cellEastR0 p k cL) = (900, if cL.2 then 850 else 150) ∧
          dyadCellCoords p k cL (cellEastR1 p k cL) = (900, if cL.2 then 750 else 250) ∧
          dyadCellCoords p k cL (cellEastR2 p k cL) = (900, if cL.2 then 650 else 350) := by
        unfold dyadCellCoords cellEastR0 cellEastR1 cellEastR2; rw [hLry]
        by_cases hrx : dyadRX k cL = true
        · simp only [hrx, ↓reduceIte]
          have hw := dW_coords (dyadKind p k cL) hLne.2
          cases cL.2 <;> simp [applyReflect, hw.1, hw.2.1, hw.2.2]
        · have hrx' : dyadRX k cL = false := Bool.eq_false_iff.2 hrx
          simp only [hrx', Bool.false_eq_true, ↓reduceIte]
          have he := dE_coords (dyadKind p k cL) hLne.1 hLne.2
          cases cL.2 <;> simp [applyReflect, he.1, he.2.1, he.2.2]
      have hWest_coords :
          dyadCellCoords p k cR (cellWestR0 p k cR) = (100, if cL.2 then 850 else 150) ∧
          dyadCellCoords p k cR (cellWestR1 p k cR) = (100, if cL.2 then 750 else 250) ∧
          dyadCellCoords p k cR (cellWestR2 p k cR) = (100, if cL.2 then 650 else 350) := by
        unfold dyadCellCoords cellWestR0 cellWestR1 cellWestR2
        by_cases hRlt : cR.1.val < 12 * k + 3
        · have hRne := dyadKind_ne_links (p := p) hRlt
          have hryR : dyadRY k cR = !cL.2 := by unfold dyadRY; simp [hRlt, ← htop]
          rw [hryR]
          by_cases hrx : dyadRX k cR = true
          · simp only [hrx, ↓reduceIte]
            have he := dE_coords (dyadKind p k cR) hRne.1 hRne.2
            cases cL.2 <;> simp [applyReflect, he.1, he.2.1, he.2.2]
          · have hrx' : dyadRX k cR = false := Bool.eq_false_iff.2 hrx
            simp only [hrx', Bool.false_eq_true, ↓reduceIte]
            have hw := dW_coords (dyadKind p k cR) hRne.2
            cases cL.2 <;> simp [applyReflect, hw.1, hw.2.1, hw.2.2]
        · have hReq : cR.1.val = 12 * k + 3 := by have := cR.1.isLt; omega
          have hrxR : dyadRX k cR = false := by unfold dyadRX; simp [hReq]; omega
          have hryR : dyadRY k cR = false := by unfold dyadRY; simp [hReq]
          rw [hrxR, hryR]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases htopL : cL.2
          · have hkR : dyadKind p k cR = .dyadBotLink := by
              unfold dyadKind; rw [hReq, ← htop, htopL]
              have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
              simp [this.1, this.2.1, this.2.2]
            have hgen : ∀ (t : DyadTile) (ht : t = .dyadBotLink),
                dCoordsRaw t (dW0 t) = (100, 150) ∧ dCoordsRaw t (dW1 t) = (100, 250) ∧
                dCoordsRaw t (dW2 t) = (100, 350) := fun t ht => by subst ht; exact dBotLink_W_coords
            have hw := hgen _ hkR
            simp [applyReflect, hw.1, hw.2.1, hw.2.2]
          · have hkR : dyadKind p k cR = .dyadTopLink := by
              unfold dyadKind; rw [hReq, ← htop, htopL]
              have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
              simp [this.1, this.2.1, this.2.2]
            have hw := dW_coords (dyadKind p k cR) (by rw [hkR]; decide)
            simp [applyReflect, hw.1, hw.2.1, hw.2.2]
      refine ⟨by unfold dyadCellPos; dsimp; exact_mod_cast hcol.symm,
              by unfold dyadCellPos; dsimp; rw [htop], ?_⟩
      rcases hports with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv⟩
      · rw [hEast_coords.1, hWest_coords.1]; cases cL.2 <;> decide
      · rw [hEast_coords.2.1, hWest_coords.2.1]; cases cL.2 <;> decide
      · rw [hEast_coords.2.2, hWest_coords.2.2]; cases cL.2 <;> decide
      · have hu_c : dyadCellCoords p k cL uL = (900, if cL.2 then 350 else 650) := by
          unfold dyadCellCoords; rw [hLry]; unfold cellEastSig? at hu
          by_cases hrx : dyadRX k cL = true
          · simp only [hrx, ↓reduceIte] at hu ⊢; rw [dPW_coords _ _ hu]; cases cL.2 <;> rfl
          · have hrx' : dyadRX k cL = false := Bool.eq_false_iff.2 hrx
            simp only [hrx', Bool.false_eq_true, ↓reduceIte] at hu ⊢; rw [dPE_coords _ _ hu]; cases cL.2 <;> rfl
        have hRlt : cR.1.val < 12 * k + 3 := by
          by_contra hge
          have hReq : cR.1.val = 12 * k + 3 := by have := cR.1.isLt; omega
          have hrxR : dyadRX k cR = false := by unfold dyadRX; simp [hReq]; omega
          unfold cellWestSig? at hv; rw [hrxR] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
          have hkR : dyadKind p k cR = .dyadTopLink ∨ dyadKind p k cR = .dyadBotLink := by
            unfold dyadKind; rw [hReq]
            have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
            cases cR.2 <;> simp [this.1, this.2.1, this.2.2]
          rcases hkR with hkR | hkR
          · have hgen : ∀ (t : DyadTile), t = .dyadTopLink → dPW? t = none := fun t ht => by subst ht; rfl
            rw [hgen _ hkR] at hv; cases hv
          · have hgen : ∀ (t : DyadTile), t = .dyadBotLink → dPW? t = none := fun t ht => by subst ht; rfl
            rw [hgen _ hkR] at hv; cases hv
        have hv_c : dyadCellCoords p k cR uR = (100, if cL.2 then 350 else 650) := by
          have hryR : dyadRY k cR = !cL.2 := by unfold dyadRY; simp [hRlt, ← htop]
          unfold dyadCellCoords; rw [hryR]; unfold cellWestSig? at hv
          by_cases hrx : dyadRX k cR = true
          · simp only [hrx, ↓reduceIte] at hv ⊢; rw [dPE_coords _ _ hv]; cases cL.2 <;> rfl
          · have hrx' : dyadRX k cR = false := Bool.eq_false_iff.2 hrx
            simp only [hrx', Bool.false_eq_true, ↓reduceIte] at hv ⊢; rw [dPW_coords _ _ hv]; cases cL.2 <;> rfl
        rw [hu_c, hv_c]; cases cL.2 <;> decide
    have hV_ok : ∀ {cB cT : DyadCell k} {uB : Fin (dCard (dyadKind p k cB))} {uT : Fin (dCard (dyadKind p k cT))},
        dyadVBridge p k ⟨cB, uB⟩ ⟨cT, uT⟩ → IsVBridge 1000 100 (dyadCellPos k) (dyadCellCoords p k) cB cT uB uT := by
      intro cB cT uB uT ⟨hcol, hBf, hTt, hcase⟩
      dsimp at hcol hBf hTt hcase
      refine ⟨by unfold dyadCellPos; dsimp; rw [hcol],
              by unfold dyadCellPos; dsimp; rw [hBf, hTt]; decide, ?_⟩
      rcases hcase with ⟨h12, hlink⟩ | ⟨hlt, hu, hv⟩
      · have hkB : dyadKind p k cB = .dyadBotLink := by
          unfold dyadKind; rw [h12, hBf]
          have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
          simp [this.1, this.2.1, this.2.2]
        have hkT : dyadKind p k cT = .dyadTopLink := by
          unfold dyadKind; rw [← hcol, h12, hTt]
          have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
          simp [this.1, this.2.1, this.2.2]
        have hrxB : dyadRX k cB = false := by unfold dyadRX; simp [h12]; omega
        have hryB : dyadRY k cB = false := by unfold dyadRY; simp [h12]
        have hrxT : dyadRX k cT = false := by unfold dyadRX; simp [← hcol, h12]; omega
        have hryT : dyadRY k cT = false := by unfold dyadRY; simp [hTt]
        have hcoord_of_heq : ∀ {t1 t2 : DyadTile} (ht : t1 = t2) {x : Fin (dCard t1)} {y : Fin (dCard t2)},
            HEq x y → dCoordsRaw t1 x = dCoordsRaw t2 y := by
          intro t1 t2 ht x y hxy; subst ht; rw [eq_of_heq hxy]
        unfold dyadCellCoords; rw [hrxB, hryB, hrxT, hryT]
        rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hcoord_of_heq hkB h1, hcoord_of_heq hkT h2, dLink_vert_coords.1, dLink_vert_coords.2.2.2.1]; decide
        · rw [hcoord_of_heq hkB h1, hcoord_of_heq hkT h2, dLink_vert_coords.2.1, dLink_vert_coords.2.2.2.2.1]; decide
        · rw [hcoord_of_heq hkB h1, hcoord_of_heq hkT h2, dLink_vert_coords.2.2.1, dLink_vert_coords.2.2.2.2.2]; decide
      · have hryB : dyadRY k cB = true := by unfold dyadRY; simp [hBf, hlt]
        have hryT : dyadRY k cT = false := by unfold dyadRY; simp [hTt]
        unfold dyadCellCoords; rw [hryB, hryT, dPS_coords _ _ hu, dPS_coords _ _ hv]
        cases dyadRX k cB <;> cases dyadRX k cT <;> decide
    rcases hadj with ⟨_, ⟨hcell, _⟩ | hb | hb | vb | vb⟩
    · exact absurd hcell hne
    · left; exact hH_ok hb
    · right; left; exact hH_ok hb
    · right; right; left; exact hV_ok vb
    · right; right; right; exact hV_ok vb

/-- **Genuine `ℝ²` straight-line planarity** of `planarDyadicGraph p k ⊔ edge vetoU vetoV`
for EVERY `k : ℕ` and `p : ℕ`! -/
theorem planarDyadicGraphPlus_isPlanar (p k : ℕ) :
    IsPlanar (planarDyadicGraph p k ⊔ edge (dyadVetoU p k) (dyadVetoV p k)) := by
  rw [planarDyadicGraph_sup_veto]
  exact (dyadTileGrid p k).isPlanar

/-- Linear vertex count: `|V(planarDyadicGraph p k)| ≤ 1050 * (k + 1)`. -/
theorem planarDyadicGraph_card_le (p k : ℕ) :
    Fintype.card (DyadVert p k) ≤ 1050 * (k + 1) := by
  rw [Fintype.card_sigma]
  calc ∑ c : DyadCell k, Fintype.card (Fin (dCard (dyadKind p k c)))
      ≤ ∑ _c : DyadCell k, 42 :=
        Finset.sum_le_sum fun c _ => by simp only [Fintype.card_fin]; exact dCard_le _
    _ = Fintype.card (DyadCell k) * 42 := by simp
    _ = ((12 * k + 4) * 2) * 42 := by simp [DyadCell]
    _ ≤ 1050 * (k + 1) := by omega

/-! ### Part 4: Rail, reference-triangle, and signal-port synchronization -/

/-- Clean dependent-type cast between tile vertex indices. -/
def dCast {t1 t2 : DyadTile} (h : t1 = t2) (v : Fin (dCard t2)) : Fin (dCard t1) :=
  cast (congrArg (fun t => Fin (dCard t)) h.symm) v

lemma dCast_rfl {t : DyadTile} (v : Fin (dCard t)) : dCast rfl v = v := rfl

lemma dCast_heq {t1 t2 : DyadTile} (h : t1 = t2) (v : Fin (dCard t2)) : HEq (dCast h v) v := by
  subst h; rfl

lemma dGraph_adj_dCast {t1 t2 : DyadTile} (h : t1 = t2) {u v : Fin (dCard t2)}
    (hadj : (dGraph t2).Adj u v) : (dGraph t1).Adj (dCast h u) (dCast h v) := by
  subst h; exact hadj

lemma dIsVetoPair_dCast {t1 t2 : DyadTile} (h : t1 = t2) (u v : Fin (dCard t2)) :
    dIsVetoPair t1 (dCast h u) (dCast h v) = dIsVetoPair t2 u v := by
  subst h; rfl

lemma dPW_dCast {t1 t2 : DyadTile} (h : t1 = t2) {v : Fin (dCard t2)}
    (hv : dPW? t2 = some v) : dPW? t1 = some (dCast h v) := by
  subst h; exact hv

lemma dPE_dCast {t1 t2 : DyadTile} (h : t1 = t2) {v : Fin (dCard t2)}
    (hv : dPE? t2 = some v) : dPE? t1 = some (dCast h v) := by
  subst h; exact hv

lemma dPS_dCast {t1 t2 : DyadTile} (h : t1 = t2) {v : Fin (dCard t2)}
    (hv : dPS? t2 = some v) : dPS? t1 = some (dCast h v) := by
  subst h; exact hv

lemma dR0_dCast {t1 t2 : DyadTile} (h : t1 = t2) (r : Fin 3) :
    dR0 t1 r = dCast h (dR0 t2 r) := by subst h; rfl

lemma dR1_dCast {t1 t2 : DyadTile} (h : t1 = t2) (r : Fin 3) :
    dR1 t1 r = dCast h (dR1 t2 r) := by subst h; rfl

lemma dW0_dCast {t1 t2 : DyadTile} (h : t1 = t2) : dW0 t1 = dCast h (dW0 t2) := by subst h; rfl
lemma dW1_dCast {t1 t2 : DyadTile} (h : t1 = t2) : dW1 t1 = dCast h (dW1 t2) := by subst h; rfl
lemma dW2_dCast {t1 t2 : DyadTile} (h : t1 = t2) : dW2 t1 = dCast h (dW2 t2) := by subst h; rfl
lemma dE0_dCast {t1 t2 : DyadTile} (h : t1 = t2) : dE0 t1 = dCast h (dE0 t2) := by subst h; rfl
lemma dE1_dCast {t1 t2 : DyadTile} (h : t1 = t2) : dE1 t1 = dCast h (dE1 t2) := by subst h; rfl
lemma dE2_dCast {t1 t2 : DyadTile} (h : t1 = t2) : dE2 t1 = dCast h (dE2 t2) := by subst h; rfl

private lemma dyadGraph_intra {p k : ℕ} {c : DyadCell k} {u v : Fin (dCard (dyadKind p k c))}
    (hadj : (dGraph (dyadKind p k c)).Adj u v)
    (hnv : dIsVetoPair (dyadKind p k c) u v = false) :
    (planarDyadicGraph p k).Adj ⟨c, u⟩ ⟨c, v⟩ := by
  have hne : (⟨c, u⟩ : DyadVert p k) ≠ ⟨c, v⟩ := fun h =>
    (dGraph _).ne_of_adj hadj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  refine ⟨⟨hne, Or.inl ⟨rfl, hadj⟩⟩, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have hc : c = dyadVetoCell k := congrArg Sigma.fst h1
    subst hc
    have h1' := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    have h2' := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    have hgen : ∀ (t : DyadTile) (ht : t = .dyadTopU0),
        dIsVetoPair t (ht.symm ▸ dyadTopU0_vetoU) (ht.symm ▸ dyadTopU0_vetoV) = true := fun t ht => by
      subst ht; decide
    rw [h1', h2', hgen _ (dyadKind_vetoCell p k)] at hnv; cases hnv
  · have hc : c = dyadVetoCell k := congrArg Sigma.fst h1
    subst hc
    have h1' := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    have h2' := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    have hgen : ∀ (t : DyadTile) (ht : t = .dyadTopU0),
        dIsVetoPair t (ht.symm ▸ dyadTopU0_vetoV) (ht.symm ▸ dyadTopU0_vetoU) = true := fun t ht => by
      subst ht; decide
    rw [h1', h2', hgen _ (dyadKind_vetoCell p k)] at hnv; cases hnv

private lemma dyadGraph_hBridge {p k : ℕ} {a b : DyadVert p k} (hb : dyadHBridge p k a b) :
    (planarDyadicGraph p k).Adj a b := by
  have hne : a ≠ b := fun h => by have := hb.2.1; rw [h] at this; omega
  refine ⟨⟨hne, Or.inr (Or.inl hb)⟩, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    (have := hb.2.1; rw [h1, h2] at this; simp [dyadVetoU, dyadVetoV] at this)

private lemma dyadGraph_vBridge {p k : ℕ} {a b : DyadVert p k} (vb : dyadVBridge p k a b) :
    (planarDyadicGraph p k).Adj a b := by
  have hne : a ≠ b := fun h => by
    have h1 := vb.2.1; have h2 := vb.2.2.1; rw [h] at h1; rw [h1] at h2; cases h2
  refine ⟨⟨hne, Or.inr (Or.inr (Or.inr (Or.inl vb)))⟩, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    (have := vb.2.1; have := vb.2.2.1; rw [h1, h2] at *; simp [dyadVetoU, dyadVetoV, dyadVetoCell] at *)

private lemma adj_disj {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)}
    {x y : DyadVert p k} (hadj : (planarDyadicGraph p k).Adj x y) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 → ¬ (x ∈ I ∧ y ∈ I) := by
  intro I hI ⟨hx, hy⟩
  have hind : (planarDyadicGraph p k).IsIndepSet (I : Set (DyadVert p k)) := by
    by_contra hn; exact hI (f.indep I hn)
  exact hind (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) ((planarDyadicGraph p k).ne_of_adj hadj) hadj

private lemma cell_tri {p k : ℕ} {c : DyadCell k} {t : DyadTile} (hkt : dyadKind p k c = t)
    (w : Fin 3 → Fin (dCard t))
    (hadj : ∀ a b : Fin 3, a ≠ b → dAdjBool t (w a) (w b) = true)
    (hnv : ∀ a b : Fin 3, dIsVetoPair t (w a) (w b) = false) :
    ∀ a b : Fin 3, a ≠ b → (planarDyadicGraph p k).Adj ⟨c, dCast hkt (w a)⟩ ⟨c, dCast hkt (w b)⟩ :=
  fun a b hab =>
    dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 (hadj a b hab)))
      (by rw [dIsVetoPair_dCast]; exact hnv a b)

private lemma cell_prop_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    {c : DyadCell k} {t : DyadTile} (hkt : dyadKind p k c = t)
    (s d : Fin 3 → Fin (dCard t)) (i j l : Fin 3)
    (hdist : i ≠ j ∧ i ≠ l ∧ j ≠ l)
    (hs : ∀ a b : Fin 3, a ≠ b → dAdjBool t (s a) (s b) = true)
    (hd : ∀ a b : Fin 3, a ≠ b → dAdjBool t (d a) (d b) = true)
    (he : dAdjBool t (d l) (s i) = true ∧ dAdjBool t (d l) (s j) = true ∧ dAdjBool t (d i) (s j) = true)
    (hnv : (∀ a b : Fin 3, dIsVetoPair t (s a) (s b) = false) ∧
           (∀ a b : Fin 3, dIsVetoPair t (d a) (d b) = false) ∧
           dIsVetoPair t (d l) (s i) = false ∧ dIsVetoPair t (d l) (s j) = false ∧ dIsVetoPair t (d i) (s j) = false) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ∀ r : Fin 3, (⟨c, dCast hkt (d r)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dCast hkt (s r)⟩ : DyadVert p k) ∈ I :=
  propEdge_sync_graph hw (cell_tri hkt s hs hnv.1) (cell_tri hkt d hd hnv.2.1)
    hdist.1 hdist.2.1 hdist.2.2
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.1)) (by rw [dIsVetoPair_dCast]; exact hnv.2.2.1))
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.2.1)) (by rw [dIsVetoPair_dCast]; exact hnv.2.2.2.1))
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.2.2)) (by rw [dIsVetoPair_dCast]; exact hnv.2.2.2.2))

private lemma cell_diam_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    {c : DyadCell k} {t : DyadTile} (hkt : dyadKind p k c = t)
    (u v w1 w2 : Fin (dCard t))
    (he : dAdjBool t u w1 = true ∧ dAdjBool t u w2 = true ∧
          dAdjBool t v w1 = true ∧ dAdjBool t v w2 = true ∧ dAdjBool t w1 w2 = true)
    (hnv : dIsVetoPair t u w1 = false ∧ dIsVetoPair t u w2 = false ∧
           dIsVetoPair t v w1 = false ∧ dIsVetoPair t v w2 = false ∧ dIsVetoPair t w1 w2 = false) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ((⟨c, dCast hkt u⟩ : DyadVert p k) ∈ I ↔ (⟨c, dCast hkt v⟩ : DyadVert p k) ∈ I) :=
  diamond_sync_graph hw
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.1)) (by rw [dIsVetoPair_dCast]; exact hnv.1))
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.2.1)) (by rw [dIsVetoPair_dCast]; exact hnv.2.1))
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.2.2.1)) (by rw [dIsVetoPair_dCast]; exact hnv.2.2.1))
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.2.2.2.1)) (by rw [dIsVetoPair_dCast]; exact hnv.2.2.2.1))
    (dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 he.2.2.2.2)) (by rw [dIsVetoPair_dCast]; exact hnv.2.2.2.2))

private lemma dR0_tri {p k : ℕ} (c : DyadCell k) :
    ∀ a b : Fin 3, a ≠ b → (planarDyadicGraph p k).Adj ⟨c, dR0 (dyadKind p k c) a⟩ ⟨c, dR0 (dyadKind p k c) b⟩ := by
  have h1 : ∀ t : DyadTile, ∀ a b : Fin 3, a ≠ b → dAdjBool t (dR0 t a) (dR0 t b) = true := by
    intro t; cases t <;> decide
  have h2 : ∀ t : DyadTile, ∀ a b : Fin 3, dIsVetoPair t (dR0 t a) (dR0 t b) = false := by
    intro t; cases t <;> decide
  exact fun a b hab => dyadGraph_intra ((dAdjBool_iff _ _ _).1 (h1 _ a b hab)) (h2 _ a b)

private lemma dR1_tri {p k : ℕ} (c : DyadCell k) :
    ∀ a b : Fin 3, a ≠ b → (planarDyadicGraph p k).Adj ⟨c, dR1 (dyadKind p k c) a⟩ ⟨c, dR1 (dyadKind p k c) b⟩ := by
  have h1 : ∀ t : DyadTile, ∀ a b : Fin 3, a ≠ b → dAdjBool t (dR1 t a) (dR1 t b) = true := by
    intro t; cases t <;> decide
  have h2 : ∀ t : DyadTile, ∀ a b : Fin 3, dIsVetoPair t (dR1 t a) (dR1 t b) = false := by
    intro t; cases t <;> decide
  exact fun a b hab => dyadGraph_intra ((dAdjBool_iff _ _ _).1 (h1 _ a b hab)) (h2 _ a b)

/-- Within EVERY cell `c`, `R1` is synchronized to `R0`. -/
private lemma tile_R0_R1_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (c : DyadCell k) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ∀ r : Fin 3, (⟨c, dR1 (dyadKind p k c) r⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR0 (dyadKind p k c) r⟩ : DyadVert p k) ∈ I := by
  by_cases hbl : dyadKind p k c = .dyadBotLink
  · have s1 := cell_prop_sync hw hbl dyadBotLink_R0 dyadBotLink_Rm 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s2 := cell_prop_sync hw hbl dyadBotLink_Rm dyadBotLink_R1 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    intro I hI r
    rw [dR1_dCast hbl, dR0_dCast hbl]
    exact (s2 I hI r).trans (s1 I hI r)
  · have hprop : ∀ t : DyadTile, t ≠ .dyadBotLink →
        dAdjBool t (dR1 t 2) (dR0 t 0) = true ∧ dAdjBool t (dR1 t 2) (dR0 t 1) = true ∧ dAdjBool t (dR1 t 0) (dR0 t 1) = true ∧
        dIsVetoPair t (dR1 t 2) (dR0 t 0) = false ∧ dIsVetoPair t (dR1 t 2) (dR0 t 1) = false ∧ dIsVetoPair t (dR1 t 0) (dR0 t 1) = false := by
      intro t ht; cases t <;> first | exact absurd rfl ht | decide
    have hp := hprop _ hbl
    exact propEdge_sync_graph hw (dR0_tri c) (dR1_tri c) (by decide) (by decide) (by decide)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hp.1) hp.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hp.2.1) hp.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hp.2.2.1) hp.2.2.2.2.2)

/-- For every non-center cell `c`, `W0 ↔ R0 2`, `W1 ↔ R0 2`, `W2 = R0 0`. -/
private lemma tile_W_ports_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (c : DyadCell k) (h1 : dyadKind p k c ≠ .dyadTopU0) (h2 : dyadKind p k c ≠ .dyadBotCenter) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ((⟨c, dW0 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR0 (dyadKind p k c) 2⟩ : DyadVert p k) ∈ I) ∧
      ((⟨c, dW1 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR0 (dyadKind p k c) 2⟩ : DyadVert p k) ∈ I) ∧
      ((⟨c, dW2 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR0 (dyadKind p k c) 0⟩ : DyadVert p k) ∈ I) := by
  have hw2_eq : ∀ t : DyadTile, t ≠ .dyadTopU0 → t ≠ .dyadBotCenter → dW2 t = dR0 t 0 := by
    intro t ha hb; cases t <;> first | exact absurd rfl ha | exact absurd rfl hb | rfl
  have hex : ∀ t : DyadTile, t ≠ .dyadTopU0 → t ≠ .dyadBotCenter →
      (∃ w1 w2 : Fin (dCard t),
        dAdjBool t (dW0 t) w1 = true ∧ dAdjBool t (dW0 t) w2 = true ∧
        dAdjBool t (dR0 t 2) w1 = true ∧ dAdjBool t (dR0 t 2) w2 = true ∧ dAdjBool t w1 w2 = true ∧
        dIsVetoPair t (dW0 t) w1 = false ∧ dIsVetoPair t (dW0 t) w2 = false ∧
        dIsVetoPair t (dR0 t 2) w1 = false ∧ dIsVetoPair t (dR0 t 2) w2 = false ∧ dIsVetoPair t w1 w2 = false) ∧
      (∃ w1 w2 : Fin (dCard t),
        dAdjBool t (dW1 t) w1 = true ∧ dAdjBool t (dW1 t) w2 = true ∧
        dAdjBool t (dR0 t 2) w1 = true ∧ dAdjBool t (dR0 t 2) w2 = true ∧ dAdjBool t w1 w2 = true ∧
        dIsVetoPair t (dW1 t) w1 = false ∧ dIsVetoPair t (dW1 t) w2 = false ∧
        dIsVetoPair t (dR0 t 2) w1 = false ∧ dIsVetoPair t (dR0 t 2) w2 = false ∧ dIsVetoPair t w1 w2 = false) := by
    intro t ha hb; cases t <;> first | exact absurd rfl ha | exact absurd rfl hb | decide
  obtain ⟨⟨a1, a2, ha⟩, ⟨b1, b2, hb⟩⟩ := hex _ h1 h2
  intro I hI
  refine ⟨?_, ?_, by rw [hw2_eq _ h1 h2]⟩
  · exact diamond_sync_graph hw
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.1) ha.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.1) ha.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.2.1) ha.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.2.2.1) ha.2.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.2.2.2.1) ha.2.2.2.2.2.2.2.2.2) I hI
  · exact diamond_sync_graph hw
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.1) hb.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.1) hb.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.2.1) hb.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.2.2.1) hb.2.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2) I hI

/-- For every non-link cell `c`, `E0 ↔ R1 0`, `E1 = R1 1`, `E2 ↔ R1 1`. -/
private lemma tile_E_ports_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (c : DyadCell k) (h1 : dyadKind p k c ≠ .dyadTopLink) (h2 : dyadKind p k c ≠ .dyadBotLink) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ((⟨c, dE0 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR1 (dyadKind p k c) 0⟩ : DyadVert p k) ∈ I) ∧
      ((⟨c, dE1 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR1 (dyadKind p k c) 1⟩ : DyadVert p k) ∈ I) ∧
      ((⟨c, dE2 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR1 (dyadKind p k c) 1⟩ : DyadVert p k) ∈ I) := by
  have he1_eq : ∀ t : DyadTile, t ≠ .dyadTopLink → t ≠ .dyadBotLink → dE1 t = dR1 t 1 := by
    intro t ha hb; cases t <;> first | exact absurd rfl ha | exact absurd rfl hb | rfl
  have hex : ∀ t : DyadTile, t ≠ .dyadTopLink → t ≠ .dyadBotLink →
      (∃ w1 w2 : Fin (dCard t),
        dAdjBool t (dE0 t) w1 = true ∧ dAdjBool t (dE0 t) w2 = true ∧
        dAdjBool t (dR1 t 0) w1 = true ∧ dAdjBool t (dR1 t 0) w2 = true ∧ dAdjBool t w1 w2 = true ∧
        dIsVetoPair t (dE0 t) w1 = false ∧ dIsVetoPair t (dE0 t) w2 = false ∧
        dIsVetoPair t (dR1 t 0) w1 = false ∧ dIsVetoPair t (dR1 t 0) w2 = false ∧ dIsVetoPair t w1 w2 = false) ∧
      (∃ w1 w2 : Fin (dCard t),
        dAdjBool t (dE2 t) w1 = true ∧ dAdjBool t (dE2 t) w2 = true ∧
        dAdjBool t (dR1 t 1) w1 = true ∧ dAdjBool t (dR1 t 1) w2 = true ∧ dAdjBool t w1 w2 = true ∧
        dIsVetoPair t (dE2 t) w1 = false ∧ dIsVetoPair t (dE2 t) w2 = false ∧
        dIsVetoPair t (dR1 t 1) w1 = false ∧ dIsVetoPair t (dR1 t 1) w2 = false ∧ dIsVetoPair t w1 w2 = false) := by
    intro t ha hb; cases t <;> first | exact absurd rfl ha | exact absurd rfl hb | decide
  obtain ⟨⟨a1, a2, ha⟩, ⟨b1, b2, hb⟩⟩ := hex _ h1 h2
  intro I hI
  refine ⟨?_, by rw [he1_eq _ h1 h2], ?_⟩
  · exact diamond_sync_graph hw
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.1) ha.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.1) ha.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.2.1) ha.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.2.2.1) ha.2.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 ha.2.2.2.2.1) ha.2.2.2.2.2.2.2.2.2) I hI
  · exact diamond_sync_graph hw
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.1) hb.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.1) hb.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.2.1) hb.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.2.2.1) hb.2.2.2.2.2.2.2.2.1)
      (dyadGraph_intra ((dAdjBool_iff _ _ _).1 hb.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2) I hI

/-- Center cells (`dyadTopU0` and `dyadBotCenter`) have West ports synced to `R0 0, R0 1, R0 1`. -/
private lemma tile_center_W_ports_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (c : DyadCell k) (hc : dyadKind p k c = .dyadTopU0 ∨ dyadKind p k c = .dyadBotCenter) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ((⟨c, dW0 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR0 (dyadKind p k c) 0⟩ : DyadVert p k) ∈ I) ∧
      ((⟨c, dW1 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR0 (dyadKind p k c) 1⟩ : DyadVert p k) ∈ I) ∧
      ((⟨c, dW2 (dyadKind p k c)⟩ : DyadVert p k) ∈ I ↔ (⟨c, dR0 (dyadKind p k c) 1⟩ : DyadVert p k) ∈ I) := by
  rcases hc with h | h
  · have sRL := cell_prop_sync hw h dyadTopU0_R0 dyadTopU0_RL 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have sW0 := cell_diam_sync hw h dyadTopU0_WL0 (dyadTopU0_RL 0) ⟨28, by decide⟩ ⟨29, by decide⟩ (by decide) (by decide)
    have sW2 := cell_diam_sync hw h dyadTopU0_WL2 (dyadTopU0_RL 1) ⟨30, by decide⟩ ⟨31, by decide⟩ (by decide) (by decide)
    intro I hI
    rw [dW0_dCast h, dW1_dCast h, dW2_dCast h, dR0_dCast h, dR0_dCast h]
    exact ⟨(sW0 I hI).trans (sRL I hI 0), sRL I hI 1, (sW2 I hI).trans (sRL I hI 1)⟩
  · have sRL := cell_prop_sync hw h dyadBotCenter_R0 dyadBotCenter_RL 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have sW0 := cell_diam_sync hw h dyadBotCenter_WL0 (dyadBotCenter_RL 0) ⟨17, by decide⟩ ⟨18, by decide⟩ (by decide) (by decide)
    have sW2 := cell_diam_sync hw h dyadBotCenter_WL2 (dyadBotCenter_RL 1) ⟨19, by decide⟩ ⟨20, by decide⟩ (by decide) (by decide)
    intro I hI
    rw [dW0_dCast h, dW1_dCast h, dW2_dCast h, dR0_dCast h, dR0_dCast h]
    exact ⟨(sW0 I hI).trans (sRL I hI 0), sRL I hI 1, (sW2 I hI).trans (sRL I hI 1)⟩

private lemma dyadKind_ne_centers {p k : ℕ} {c : DyadCell k} (hc : c.1.val ≠ 6 * k + 1) :
    dyadKind p k c ≠ .dyadTopU0 ∧ dyadKind p k c ≠ .dyadBotCenter := by
  have hcov : ∀ s top, coverTile s top ≠ .dyadTopU0 ∧ coverTile s top ≠ .dyadBotCenter := fun s top => by
    unfold coverTile; cases top <;> simp <;> split_ifs <;> simp
  have hdisj : ∀ s top, disjTile s top ≠ .dyadTopU0 ∧ disjTile s top ≠ .dyadBotCenter := fun s top => by
    unfold disjTile; cases top <;> simp <;> split_ifs <;> simp
  have hstep : ∀ isL bit s top, stepTile isL bit s top ≠ .dyadTopU0 ∧ stepTile isL bit s top ≠ .dyadBotCenter := by
    intro isL bit s top; unfold stepTile
    split_ifs <;> first | exact hcov _ _ | exact hdisj _ _ | simp
  unfold dyadKind; dsimp
  by_cases h0 : c.1.val = 0
  · simp [h0]; cases c.2 <;> simp
  · by_cases h1 : c.1.val < 6 * k + 1
    · simp only [h0, h1, ↓reduceIte]; exact hstep _ _ _ _
    · by_cases h2 : c.1.val = 6 * k + 1
      · exact absurd h2 hc
      · by_cases h3 : c.1.val < 12 * k + 2
        · simp only [h0, h1, h2, h3, ↓reduceIte]; exact hstep _ _ _ _
        · by_cases h4 : c.1.val = 12 * k + 2
          · simp only [h0, h1, h2, h3, ↓reduceIte]; simp only [h4, ↓reduceIte]; cases c.2 <;> simp
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]; cases c.2 <;> simp

/-- Horizontal rail bridge synchronizes `R0` between `(col, top)` and `(col + 1, top)` for ALL `col < 12*k + 3`. -/
private lemma hBridge_rail_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (col : ℕ) (hcol : col < 12 * k + 3) (top : Bool) :
    let cL : DyadCell k := (⟨col, by omega⟩, top)
    let cR : DyadCell k := (⟨col + 1, by omega⟩, top)
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ∀ r : Fin 3, (⟨cR, dR0 (dyadKind p k cR) r⟩ : DyadVert p k) ∈ I ↔ (⟨cL, dR0 (dyadKind p k cL) r⟩ : DyadVert p k) ∈ I := by
  intro cL cR
  have hL_nl := dyadKind_ne_links (p := p) (c := cL) (by dsimp [cL]; exact hcol)
  have hb0 : (planarDyadicGraph p k).Adj ⟨cL, cellEastR0 p k cL⟩ ⟨cR, cellWestR0 p k cR⟩ :=
    dyadGraph_hBridge ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hb1 : (planarDyadicGraph p k).Adj ⟨cL, cellEastR1 p k cL⟩ ⟨cR, cellWestR1 p k cR⟩ :=
    dyadGraph_hBridge ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hb2 : (planarDyadicGraph p k).Adj ⟨cL, cellEastR2 p k cL⟩ ⟨cR, cellWestR2 p k cR⟩ :=
    dyadGraph_hBridge ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  by_cases hltC : col + 1 < 6 * k + 1
  · -- Both Left (`rx = true`): cL East = W0/W1/W2 ~ R0(2,2,0), cR West = E0/E1/E2 ~ R1(0,1,1)
    have hrxL : dyadRX k cL = true := by unfold dyadRX; simp [cL]; omega
    have hrxR : dyadRX k cR = true := by unfold dyadRX; simp [cR]; omega
    have hL_nc := dyadKind_ne_centers (p := p) (c := cL) (by dsimp [cL]; omega)
    have hR_nl := dyadKind_ne_links (p := p) (c := cR) (by dsimp [cR]; omega)
    have sW := tile_W_ports_sync hw cL hL_nc.1 hL_nc.2
    have sE := tile_E_ports_sync hw cR hR_nl.1 hR_nl.2
    have sR1 := tile_R0_R1_sync hw cR
    have he1 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cL, dR0 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cR, dR0 _ 0⟩ : DyadVert p k) ∈ I) := by
      intro I hI ⟨h1, h2⟩
      have h1' : (⟨cL, cellEastR0 p k cL⟩ : DyadVert p k) ∈ I := by
        unfold cellEastR0; rw [hrxL]; simp only [↓reduceIte]; exact (sW I hI).1.2 h1
      have h2' : (⟨cR, cellWestR0 p k cR⟩ : DyadVert p k) ∈ I := by
        unfold cellWestR0; rw [hrxR]; simp only [↓reduceIte]; exact (sE I hI).1.2 ((sR1 I hI 0).2 h2)
      exact adj_disj hb0 I hI ⟨h1', h2'⟩
    have he2 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cL, dR0 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cR, dR0 _ 1⟩ : DyadVert p k) ∈ I) := by
      intro I hI ⟨h1, h2⟩
      have h1' : (⟨cL, cellEastR1 p k cL⟩ : DyadVert p k) ∈ I := by
        unfold cellEastR1; rw [hrxL]; simp only [↓reduceIte]; exact (sW I hI).2.1.2 h1
      have h2' : (⟨cR, cellWestR1 p k cR⟩ : DyadVert p k) ∈ I := by
        unfold cellWestR1; rw [hrxR]; simp only [↓reduceIte]; exact (sE I hI).2.1.2 ((sR1 I hI 1).2 h2)
      exact adj_disj hb1 I hI ⟨h1', h2'⟩
    have he3 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cL, dR0 _ 0⟩ : DyadVert p k) ∈ I ∧ (⟨cR, dR0 _ 1⟩ : DyadVert p k) ∈ I) := by
      intro I hI ⟨h1, h2⟩
      have h1' : (⟨cL, cellEastR2 p k cL⟩ : DyadVert p k) ∈ I := by
        unfold cellEastR2; rw [hrxL]; simp only [↓reduceIte]; exact (sW I hI).2.2.2 h1
      have h2' : (⟨cR, cellWestR2 p k cR⟩ : DyadVert p k) ∈ I := by
        unfold cellWestR2; rw [hrxR]; simp only [↓reduceIte]; exact (sE I hI).2.2.2 ((sR1 I hI 1).2 h2)
      exact adj_disj hb2 I hI ⟨h1', h2'⟩
    have sp := propEdge_sync_disj hw (dR0_tri cR) (dR0_tri cL) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) he1 he2 he3
    exact fun I hI r => (sp I hI r).symm
  · by_cases heqC : col + 1 = 6 * k + 1
    · -- cL is `C - 1` (`rx = true`), cR is `C` (`rx = false`, center)
      have hrxL : dyadRX k cL = true := by unfold dyadRX; simp [cL]; omega
      have hrxR : dyadRX k cR = false := by unfold dyadRX; simp [cR]; omega
      have hL_nc := dyadKind_ne_centers (p := p) (c := cL) (by dsimp [cL]; omega)
      have hR_c : dyadKind p k cR = .dyadTopU0 ∨ dyadKind p k cR = .dyadBotCenter := by
        unfold dyadKind; dsimp [cR]; rw [heqC]; cases top <;> simp
      have sW := tile_W_ports_sync hw cL hL_nc.1 hL_nc.2
      have sC := tile_center_W_ports_sync hw cR hR_c
      have he1 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cL, dR0 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cR, dR0 _ 0⟩ : DyadVert p k) ∈ I) := by
        intro I hI ⟨h1, h2⟩
        have h1' : (⟨cL, cellEastR0 p k cL⟩ : DyadVert p k) ∈ I := by
          unfold cellEastR0; rw [hrxL]; simp only [↓reduceIte]; exact (sW I hI).1.2 h1
        have h2' : (⟨cR, cellWestR0 p k cR⟩ : DyadVert p k) ∈ I := by
          unfold cellWestR0; rw [hrxR]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sC I hI).1.2 h2
        exact adj_disj hb0 I hI ⟨h1', h2'⟩
      have he2 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cL, dR0 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cR, dR0 _ 1⟩ : DyadVert p k) ∈ I) := by
        intro I hI ⟨h1, h2⟩
        have h1' : (⟨cL, cellEastR1 p k cL⟩ : DyadVert p k) ∈ I := by
          unfold cellEastR1; rw [hrxL]; simp only [↓reduceIte]; exact (sW I hI).2.1.2 h1
        have h2' : (⟨cR, cellWestR1 p k cR⟩ : DyadVert p k) ∈ I := by
          unfold cellWestR1; rw [hrxR]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sC I hI).2.1.2 h2
        exact adj_disj hb1 I hI ⟨h1', h2'⟩
      have he3 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cL, dR0 _ 0⟩ : DyadVert p k) ∈ I ∧ (⟨cR, dR0 _ 1⟩ : DyadVert p k) ∈ I) := by
        intro I hI ⟨h1, h2⟩
        have h1' : (⟨cL, cellEastR2 p k cL⟩ : DyadVert p k) ∈ I := by
          unfold cellEastR2; rw [hrxL]; simp only [↓reduceIte]; exact (sW I hI).2.2.2 h1
        have h2' : (⟨cR, cellWestR2 p k cR⟩ : DyadVert p k) ∈ I := by
          unfold cellWestR2; rw [hrxR]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sC I hI).2.2.2 h2
        exact adj_disj hb2 I hI ⟨h1', h2'⟩
      have sp := propEdge_sync_disj hw (dR0_tri cR) (dR0_tri cL) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) he1 he2 he3
      exact fun I hI r => (sp I hI r).symm
    · -- Both `col ≥ C` (`rx = false`): cL East = E0/E1/E2 ~ R1(0,1,1), cR West = W0/W1/W2 ~ R0(2,2,0)
      have hrxL : dyadRX k cL = false := by unfold dyadRX; simp [cL]; omega
      have hrxR : dyadRX k cR = false := by unfold dyadRX; simp [cR]; omega
      have hR_nc := dyadKind_ne_centers (p := p) (c := cR) (by dsimp [cR]; omega)
      have sE := tile_E_ports_sync hw cL hL_nl.1 hL_nl.2
      have sR1 := tile_R0_R1_sync hw cL
      have sW := tile_W_ports_sync hw cR hR_nc.1 hR_nc.2
      have he1 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cR, dR0 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cL, dR0 _ 0⟩ : DyadVert p k) ∈ I) := by
        intro I hI ⟨h1, h2⟩
        have h1' : (⟨cR, cellWestR0 p k cR⟩ : DyadVert p k) ∈ I := by
          unfold cellWestR0; rw [hrxR]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sW I hI).1.2 h1
        have h2' : (⟨cL, cellEastR0 p k cL⟩ : DyadVert p k) ∈ I := by
          unfold cellEastR0; rw [hrxL]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sE I hI).1.2 ((sR1 I hI 0).2 h2)
        exact adj_disj hb0 I hI ⟨h2', h1'⟩
      have he2 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cR, dR0 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cL, dR0 _ 1⟩ : DyadVert p k) ∈ I) := by
        intro I hI ⟨h1, h2⟩
        have h1' : (⟨cR, cellWestR1 p k cR⟩ : DyadVert p k) ∈ I := by
          unfold cellWestR1; rw [hrxR]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sW I hI).2.1.2 h1
        have h2' : (⟨cL, cellEastR1 p k cL⟩ : DyadVert p k) ∈ I := by
          unfold cellEastR1; rw [hrxL]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sE I hI).2.1.2 ((sR1 I hI 1).2 h2)
        exact adj_disj hb1 I hI ⟨h2', h1'⟩
      have he3 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cR, dR0 _ 0⟩ : DyadVert p k) ∈ I ∧ (⟨cL, dR0 _ 1⟩ : DyadVert p k) ∈ I) := by
        intro I hI ⟨h1, h2⟩
        have h1' : (⟨cR, cellWestR2 p k cR⟩ : DyadVert p k) ∈ I := by
          unfold cellWestR2; rw [hrxR]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sW I hI).2.2.2 h1
        have h2' : (⟨cL, cellEastR2 p k cL⟩ : DyadVert p k) ∈ I := by
          unfold cellEastR2; rw [hrxL]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (sE I hI).2.2.2 ((sR1 I hI 1).2 h2)
        exact adj_disj hb2 I hI ⟨h2', h1'⟩
      exact propEdge_sync_disj hw (dR0_tri cL) (dR0_tri cR) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) he1 he2 he3

/-- Vertical rail link at column `12 * k + 3` synchronizes Bottom rail to Top rail! -/
private lemma vBridge_link_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3) :
    let cB : DyadCell k := (⟨12 * k + 3, by omega⟩, false)
    let cT : DyadCell k := (⟨12 * k + 3, by omega⟩, true)
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ∀ r : Fin 3, (⟨cB, dR0 (dyadKind p k cB) r⟩ : DyadVert p k) ∈ I ↔ (⟨cT, dR0 (dyadKind p k cT) r⟩ : DyadVert p k) ∈ I := by
  intro cB cT
  have hkB : dyadKind p k cB = .dyadBotLink := by
    unfold dyadKind; dsimp [cB]
    have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
    simp [this.1, this.2.1, this.2.2]
  have hkT : dyadKind p k cT = .dyadTopLink := by
    unfold dyadKind; dsimp [cT]
    have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
    simp [this.1, this.2.1, this.2.2]
  have vb0 : (planarDyadicGraph p k).Adj ⟨cB, dCast hkB dyadBotLink_N0⟩ ⟨cT, dCast hkT dyadTopLink_S2⟩ :=
    dyadGraph_vBridge ⟨rfl, rfl, rfl, Or.inl ⟨rfl, Or.inl ⟨dCast_heq hkB _, dCast_heq hkT _⟩⟩⟩
  have vb1 : (planarDyadicGraph p k).Adj ⟨cB, dCast hkB dyadBotLink_N1⟩ ⟨cT, dCast hkT dyadTopLink_S1⟩ :=
    dyadGraph_vBridge ⟨rfl, rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨dCast_heq hkB _, dCast_heq hkT _⟩)⟩⟩
  have vb2 : (planarDyadicGraph p k).Adj ⟨cB, dCast hkB dyadBotLink_N2⟩ ⟨cT, dCast hkT dyadTopLink_S0⟩ :=
    dyadGraph_vBridge ⟨rfl, rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨dCast_heq hkB _, dCast_heq hkT _⟩)⟩⟩
  have sN1 := cell_diam_sync hw hkB dyadBotLink_N1 (dyadBotLink_R1 2) ⟨13, by decide⟩ ⟨14, by decide⟩ (by decide) (by decide)
  have sN2 := cell_diam_sync hw hkB dyadBotLink_N2 (dyadBotLink_R1 2) ⟨15, by decide⟩ ⟨16, by decide⟩ (by decide) (by decide)
  have sS0 := cell_diam_sync hw hkT dyadTopLink_S0 (dyadTopLink_R1 0) ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide) (by decide)
  have sS2 := cell_diam_sync hw hkT dyadTopLink_S2 (dyadTopLink_R1 1) ⟨12, by decide⟩ ⟨13, by decide⟩ (by decide) (by decide)
  have sRB := tile_R0_R1_sync hw cB
  have sRT := tile_R0_R1_sync hw cT
  -- N2 (~R1_B[2]) -- S0 (~R1_T[0]), N1 (~R1_B[2]) -- S1 (=R1_T[1]), N0 (=R1_B[0]) -- S2 (~R1_T[1])
  have he1 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cB, dR1 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cT, dR1 _ 0⟩ : DyadVert p k) ∈ I) := by
    intro I hI ⟨h1, h2⟩
    rw [dR1_dCast hkB] at h1; rw [dR1_dCast hkT] at h2
    exact adj_disj vb2 I hI ⟨(sN2 I hI).2 h1, (sS0 I hI).2 h2⟩
  have he2 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cB, dR1 _ 2⟩ : DyadVert p k) ∈ I ∧ (⟨cT, dR1 _ 1⟩ : DyadVert p k) ∈ I) := by
    intro I hI ⟨h1, h2⟩
    rw [dR1_dCast hkB] at h1; rw [dR1_dCast hkT] at h2
    exact adj_disj vb1 I hI ⟨(sN1 I hI).2 h1, h2⟩
  have he3 : ∀ I, f.w I ≠ 0 → ¬ ((⟨cB, dR1 _ 0⟩ : DyadVert p k) ∈ I ∧ (⟨cT, dR1 _ 1⟩ : DyadVert p k) ∈ I) := by
    intro I hI ⟨h1, h2⟩
    rw [dR1_dCast hkB] at h1; rw [dR1_dCast hkT] at h2
    exact adj_disj vb0 I hI ⟨h1, (sS2 I hI).2 h2⟩
  have sp := propEdge_sync_disj hw (dR1_tri cT) (dR1_tri cB) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) he1 he2 he3
  intro I hI r
  exact (sRB I hI r).symm.trans ((sp I hI r).trans (sRT I hI r))

/-- Global reference triangle `R = (dyadVetoCell k, dyadTopU0_L1)` (note `globalR 0 = dyadVetoU`). -/
def globalR (p k : ℕ) (r : Fin 3) : DyadVert p k :=
  ⟨dyadVetoCell k, dCast (dyadKind_vetoCell p k) (dyadTopU0_L1 r)⟩

private lemma globalR_tri (p k : ℕ) :
    ∀ a b : Fin 3, a ≠ b → (planarDyadicGraph p k).Adj (globalR p k a) (globalR p k b) :=
  cell_tri (dyadKind_vetoCell p k) dyadTopU0_L1 (by decide) (by decide)

/-- Every cell's `R0` and `R1` across the entire `(12 * k + 4) × 2` grid are synchronized to `globalR p k`! -/
private lemma dyad_all_rail_sync {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (c : DyadCell k) :
    ∀ I : Finset (DyadVert p k), f.w I ≠ 0 →
      ∀ r : Fin 3,
        ((⟨c, dR0 (dyadKind p k c) r⟩ : DyadVert p k) ∈ I ↔ globalR p k r ∈ I) ∧
        ((⟨c, dR1 (dyadKind p k c) r⟩ : DyadVert p k) ∈ I ↔ globalR p k r ∈ I) := by
  -- Step 1: any two columns on the same row are synced by induction on `col`.
  have hrow_zero : ∀ (top : Bool) (col : ℕ) (hcol : col < 12 * k + 4) (I : Finset (DyadVert p k)),
      f.w I ≠ 0 → ∀ r : Fin 3,
        (⟨(⟨col, hcol⟩, top), dR0 _ r⟩ : DyadVert p k) ∈ I ↔
        (⟨(⟨0, by omega⟩, top), dR0 _ r⟩ : DyadVert p k) ∈ I := by
    intro top col
    induction col with
    | zero => intro _ _ _ _; rfl
    | succ j ih =>
      intro hj I hI r
      exact (hBridge_rail_sync hw j (by omega) top I hI r).trans (ih (by omega) I hI r)
  -- Step 2: `(0, false) ↔ (0, true)` via column `12*k + 3`.
  have hbot_top : ∀ (I : Finset (DyadVert p k)), f.w I ≠ 0 → ∀ r : Fin 3,
      (⟨(⟨0, by omega⟩, false), dR0 _ r⟩ : DyadVert p k) ∈ I ↔
      (⟨(⟨0, by omega⟩, true), dR0 _ r⟩ : DyadVert p k) ∈ I := by
    intro I hI r
    have h1 := hrow_zero false (12 * k + 3) (by omega) I hI r
    have h2 := vBridge_link_sync hw I hI r
    have h3 := hrow_zero true (12 * k + 3) (by omega) I hI r
    exact h1.symm.trans (h2.trans h3)
  -- Step 3: `globalR p k` is synced to `(dyadVetoCell k).R0`.
  have hglob : ∀ (I : Finset (DyadVert p k)), f.w I ≠ 0 → ∀ r : Fin 3,
      globalR p k r ∈ I ↔ (⟨dyadVetoCell k, dR0 (dyadKind p k (dyadVetoCell k)) r⟩ : DyadVert p k) ∈ I := by
    have sL0 := cell_prop_sync hw (dyadKind_vetoCell p k) dyadTopU0_R1 dyadTopU0_L0 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have sL1 := cell_prop_sync hw (dyadKind_vetoCell p k) dyadTopU0_L0 dyadTopU0_L1 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have sR1 := tile_R0_R1_sync hw (dyadVetoCell k)
    intro I hI r
    have h1 : globalR p k r ∈ I ↔ (⟨dyadVetoCell k, dCast (dyadKind_vetoCell p k) (dR1 .dyadTopU0 r)⟩ : DyadVert p k) ∈ I :=
      (sL1 I hI r).trans (sL0 I hI r)
    rw [← dR1_dCast (dyadKind_vetoCell p k) r] at h1
    exact h1.trans (sR1 I hI r)
  -- Combine all 3!
  intro I hI r
  have hbase : (⟨c, dR0 (dyadKind p k c) r⟩ : DyadVert p k) ∈ I ↔ globalR p k r ∈ I := by
    rcases c with ⟨⟨col, hcol⟩, top⟩
    have hc0 := hrow_zero top col hcol I hI r
    have hv0 := hrow_zero true (6 * k + 1) (by omega) I hI r
    have hvg := hglob I hI r
    cases top
    · exact hc0.trans ((hbot_top I hI r).trans (hv0.symm.trans hvg.symm))
    · exact hc0.trans (hv0.symm.trans hvg.symm)
  exact ⟨hbase, (tile_R0_R1_sync hw c I hI r).trans hbase⟩

/-- Helper: build `IsGraphStdPrism f (globalR p k)` for a tile whose `Rf` is synced to `R1` in 2 `prop_edge` steps. -/
private lemma mk_stdPrism_2 {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    {c : DyadCell k} {t : DyadTile} (hkt : dyadKind p k c = t)
    (l0 rf w : Fin 3 → Fin (dCard t)) (i1 j1 k1 i2 j2 k2 : Fin 3)
    (hd1 : i1 ≠ j1 ∧ i1 ≠ k1 ∧ j1 ≠ k1) (hd2 : i2 ≠ j2 ∧ i2 ≠ k2 ∧ j2 ≠ k2)
    (hr1 : ∀ a b : Fin 3, a ≠ b → dAdjBool t (dR1 t a) (dR1 t b) = true)
    (hl0 : ∀ a b : Fin 3, a ≠ b → dAdjBool t (l0 a) (l0 b) = true)
    (hrf : ∀ a b : Fin 3, a ≠ b → dAdjBool t (rf a) (rf b) = true)
    (hw_tri : ∀ a b : Fin 3, a ≠ b → dAdjBool t (w a) (w b) = true)
    (he1 : dAdjBool t (l0 k1) (dR1 t i1) = true ∧ dAdjBool t (l0 k1) (dR1 t j1) = true ∧ dAdjBool t (l0 i1) (dR1 t j1) = true)
    (he2 : dAdjBool t (rf k2) (l0 i2) = true ∧ dAdjBool t (rf k2) (l0 j2) = true ∧ dAdjBool t (rf i2) (l0 j2) = true)
    (hpr : ∀ r : Fin 3, dAdjBool t (rf r) (w (r + 2)) = true)
    (hnv : (∀ a b : Fin 3, dIsVetoPair t (dR1 t a) (dR1 t b) = false) ∧
           (∀ a b : Fin 3, dIsVetoPair t (l0 a) (l0 b) = false) ∧
           (∀ a b : Fin 3, dIsVetoPair t (rf a) (rf b) = false) ∧
           (∀ a b : Fin 3, dIsVetoPair t (w a) (w b) = false) ∧
           dIsVetoPair t (l0 k1) (dR1 t i1) = false ∧ dIsVetoPair t (l0 k1) (dR1 t j1) = false ∧ dIsVetoPair t (l0 i1) (dR1 t j1) = false ∧
           dIsVetoPair t (rf k2) (l0 i2) = false ∧ dIsVetoPair t (rf k2) (l0 j2) = false ∧ dIsVetoPair t (rf i2) (l0 j2) = false ∧
           (∀ r : Fin 3, dIsVetoPair t (rf r) (w (r + 2)) = false)) :
    IsGraphStdPrism f (globalR p k) (fun r => ⟨c, dCast hkt (w r)⟩) := by
  have s1 := cell_prop_sync hw hkt (dR1 t) l0 i1 j1 k1 hd1 hr1 hl0 he1
    ⟨hnv.1, hnv.2.1, hnv.2.2.2.2.1, hnv.2.2.2.2.2.1, hnv.2.2.2.2.2.2.1⟩
  have s2 := cell_prop_sync hw hkt l0 rf i2 j2 k2 hd2 hl0 hrf he2
    ⟨hnv.2.1, hnv.2.2.1, hnv.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.1, hnv.2.2.2.2.2.2.2.2.2.1⟩
  refine ⟨cell_tri hkt w hw_tri hnv.2.2.2.1, fun I hI r hR hW => ?_⟩
  have hr1m : (⟨c, dCast hkt (dR1 t r)⟩ : DyadVert p k) ∈ I := by
    rw [← dR1_dCast hkt r]; exact ((dyad_all_rail_sync hw c I hI r).2).2 hR
  have hrfm : (⟨c, dCast hkt (rf r)⟩ : DyadVert p k) ∈ I := (s2 I hI r).2 ((s1 I hI r).2 hr1m)
  have hadj : (planarDyadicGraph p k).Adj ⟨c, dCast hkt (rf r)⟩ ⟨c, dCast hkt (w (r + 2))⟩ :=
    dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 (hpr r)))
      (by rw [dIsVetoPair_dCast]; exact hnv.2.2.2.2.2.2.2.2.2.2 r)
  exact adj_disj hadj I hI ⟨hrfm, hW⟩

/-- Helper: build `IsGraphStdPrism f (globalR p k)` for a tile whose `Rf` is synced to `R1` in 3 `prop_edge` steps. -/
private lemma mk_stdPrism_3 {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    {c : DyadCell k} {t : DyadTile} (hkt : dyadKind p k c = t)
    (l0 l1 rf w : Fin 3 → Fin (dCard t)) (i1 j1 k1 i2 j2 k2 i3 j3 k3 : Fin 3)
    (hd1 : i1 ≠ j1 ∧ i1 ≠ k1 ∧ j1 ≠ k1) (hd2 : i2 ≠ j2 ∧ i2 ≠ k2 ∧ j2 ≠ k2) (hd3 : i3 ≠ j3 ∧ i3 ≠ k3 ∧ j3 ≠ k3)
    (hr1 : ∀ a b : Fin 3, a ≠ b → dAdjBool t (dR1 t a) (dR1 t b) = true)
    (hl0 : ∀ a b : Fin 3, a ≠ b → dAdjBool t (l0 a) (l0 b) = true)
    (hl1 : ∀ a b : Fin 3, a ≠ b → dAdjBool t (l1 a) (l1 b) = true)
    (hrf : ∀ a b : Fin 3, a ≠ b → dAdjBool t (rf a) (rf b) = true)
    (hw_tri : ∀ a b : Fin 3, a ≠ b → dAdjBool t (w a) (w b) = true)
    (he1 : dAdjBool t (l0 k1) (dR1 t i1) = true ∧ dAdjBool t (l0 k1) (dR1 t j1) = true ∧ dAdjBool t (l0 i1) (dR1 t j1) = true)
    (he2 : dAdjBool t (l1 k2) (l0 i2) = true ∧ dAdjBool t (l1 k2) (l0 j2) = true ∧ dAdjBool t (l1 i2) (l0 j2) = true)
    (he3 : dAdjBool t (rf k3) (l1 i3) = true ∧ dAdjBool t (rf k3) (l1 j3) = true ∧ dAdjBool t (rf i3) (l1 j3) = true)
    (hpr : ∀ r : Fin 3, dAdjBool t (rf r) (w (r + 2)) = true)
    (hnv : (∀ u v : Fin (dCard t), dIsVetoPair t u v = false)) :
    IsGraphStdPrism f (globalR p k) (fun r => ⟨c, dCast hkt (w r)⟩) := by
  have s1 := cell_prop_sync hw hkt (dR1 t) l0 i1 j1 k1 hd1 hr1 hl0 he1 ⟨fun _ _ => hnv _ _, fun _ _ => hnv _ _, hnv _ _, hnv _ _, hnv _ _⟩
  have s2 := cell_prop_sync hw hkt l0 l1 i2 j2 k2 hd2 hl0 hl1 he2 ⟨fun _ _ => hnv _ _, fun _ _ => hnv _ _, hnv _ _, hnv _ _, hnv _ _⟩
  have s3 := cell_prop_sync hw hkt l1 rf i3 j3 k3 hd3 hl1 hrf he3 ⟨fun _ _ => hnv _ _, fun _ _ => hnv _ _, hnv _ _, hnv _ _, hnv _ _⟩
  refine ⟨cell_tri hkt w hw_tri (fun _ _ => hnv _ _), fun I hI r hR hW => ?_⟩
  have hr1m : (⟨c, dCast hkt (dR1 t r)⟩ : DyadVert p k) ∈ I := by
    rw [← dR1_dCast hkt r]; exact ((dyad_all_rail_sync hw c I hI r).2).2 hR
  have hrfm : (⟨c, dCast hkt (rf r)⟩ : DyadVert p k) ∈ I := (s3 I hI r).2 ((s2 I hI r).2 ((s1 I hI r).2 hr1m))
  have hadj : (planarDyadicGraph p k).Adj ⟨c, dCast hkt (rf r)⟩ ⟨c, dCast hkt (w (r + 2))⟩ :=
    dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff t _ _).1 (hpr r)))
      (by rw [dIsVetoPair_dCast]; exact hnv _ _)
  exact adj_disj hadj I hI ⟨hrfm, hW⟩

/-- Helper: build `IsGraphShPrism f (globalR p k)` for `topShW1S2E2`. -/
private lemma mk_shPrism_topSh {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    {c : DyadCell k} (hkt : dyadKind p k c = .topShW1S2E2) :
    IsGraphShPrism f (globalR p k) (fun r => ⟨c, dCast hkt (topShW1S2E2_W r)⟩) := by
  have s1 := cell_prop_sync hw hkt (dR1 .topShW1S2E2) topShW1S2E2_L0 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := cell_prop_sync hw hkt topShW1S2E2_L0 topShW1S2E2_Rf 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpr : ∀ r : Fin 3, dAdjBool .topShW1S2E2 (topShW1S2E2_Rf r) (topShW1S2E2_W (r + 1)) = true := by decide
  refine ⟨cell_tri hkt topShW1S2E2_W (by decide) (by decide), fun I hI r hR hD => ?_⟩
  have hr1m : (⟨c, dCast hkt (dR1 .topShW1S2E2 r)⟩ : DyadVert p k) ∈ I := by
    rw [← dR1_dCast hkt r]; exact ((dyad_all_rail_sync hw c I hI r).2).2 hR
  have hrfm : (⟨c, dCast hkt (topShW1S2E2_Rf r)⟩ : DyadVert p k) ∈ I := (s2 I hI r).2 ((s1 I hI r).2 hr1m)
  have hadj : (planarDyadicGraph p k).Adj ⟨c, dCast hkt (topShW1S2E2_Rf r)⟩ ⟨c, dCast hkt (topShW1S2E2_W (r + 1))⟩ :=
    dyadGraph_intra (dGraph_adj_dCast hkt ((dAdjBool_iff .topShW1S2E2 _ _).1 (hpr r)))
      (dIsVetoPair_dCast hkt (topShW1S2E2_Rf r) (topShW1S2E2_W (r + 1)))
  exact adj_disj hadj I hI ⟨hrfm, hD⟩

/-! ### Part 5: Exact dyadic optimal-face soundness (`eventMass = p / 2^k`) -/

/-- Helper for connecting two adjacent cells' signal ports along the logical flow direction
(`dir = false` means `c1` is West of `c2` on Right branch; `dir = true` means `c1` is East of `c2` on Left branch). -/
private lemma sig_hBridge_adj {p k : ℕ} {c1 c2 : DyadCell k}
    {t1 t2 : DyadTile} (hk1 : dyadKind p k c1 = t1) (hk2 : dyadKind p k c2 = t2)
    {v1 : Fin (dCard t1)} {v2 : Fin (dCard t2)}
    (htop : c1.2 = c2.2)
    (hcase :
      (c1.1.val + 1 = c2.1.val ∧ dyadRX k c1 = false ∧ dyadRX k c2 = false ∧ dPE? t1 = some v1 ∧ dPW? t2 = some v2) ∨
      (c2.1.val + 1 = c1.1.val ∧ dyadRX k c1 = true ∧ dyadRX k c2 = true ∧ dPE? t1 = some v1 ∧ dPW? t2 = some v2)) :
    (planarDyadicGraph p k).Adj ⟨c1, dCast hk1 v1⟩ ⟨c2, dCast hk2 v2⟩ := by
  rcases hcase with ⟨hcol, hrx1, hrx2, hp1, hp2⟩ | ⟨hcol, hrx1, hrx2, hp1, hp2⟩
  · apply dyadGraph_hBridge
    refine ⟨htop, hcol, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
    · unfold cellEastSig?; rw [hrx1]; simp only [Bool.false_eq_true, ↓reduceIte]; exact dPE_dCast hk1 hp1
    · unfold cellWestSig?; rw [hrx2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact dPW_dCast hk2 hp2
  · apply SimpleGraph.Adj.symm
    apply dyadGraph_hBridge
    refine ⟨htop.symm, hcol, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
    · unfold cellEastSig?; rw [hrx2]; simp only [↓reduceIte]; exact dPW_dCast hk2 hp2
    · unfold cellWestSig?; rw [hrx1]; simp only [↓reduceIte]; exact dPE_dCast hk1 hp1

/-- Helper for vertical signal bridge `(col, false) -- (col, true)`. -/
private lemma sig_vBridge_adj {p k : ℕ} {col : Fin (12 * k + 4)} (hlt : col.val < 12 * k + 3)
    {tB tT : DyadTile} (hkB : dyadKind p k (col, false) = tB) (hkT : dyadKind p k (col, true) = tT)
    {vB : Fin (dCard tB)} {vT : Fin (dCard tT)}
    (hpB : dPS? tB = some vB) (hpT : dPS? tT = some vT) :
    (planarDyadicGraph p k).Adj ⟨(col, false), dCast hkB vB⟩ ⟨(col, true), dCast hkT vT⟩ :=
  dyadGraph_vBridge ⟨rfl, rfl, rfl, Or.inr ⟨hlt, dPS_dCast hkB hpB, dPS_dCast hkT hpT⟩⟩

/-- **4-column `COVER` block soundness** (works identically on Left branch `isLeft = true` and Right branch `isLeft = false`!):
given 4 consecutive columns `col0, col1, col2, col3` carrying `coverTile 0..3` and an output prism `y` at `col4`
whose `PW` port is synced to `y 1`, we get `gStdMass f R y 0 ≤ 2 * gStdMass f R x 0`! -/
private lemma coverBlock_sound {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (isLeft : Bool) (c0 c1 c2 c3 c4 : Fin (12 * k + 4))
    (hc0_lt : c0.val < 12 * k + 3) (hc2_lt : c2.val < 12 * k + 3) (hc3_lt : c3.val < 12 * k + 3)
    (hadj01 : if isLeft then c1.val + 1 = c0.val else c0.val + 1 = c1.val)
    (hadj12 : if isLeft then c2.val + 1 = c1.val else c1.val + 1 = c2.val)
    (hadj23 : if isLeft then c3.val + 1 = c2.val else c2.val + 1 = c3.val)
    (hadj34 : if isLeft then c4.val + 1 = c3.val else c3.val + 1 = c4.val)
    (hrx0 : dyadRX k (c0, true) = isLeft) (hrx1 : dyadRX k (c1, true) = isLeft)
    (hrx2 : dyadRX k (c2, true) = isLeft) (hrx3 : dyadRX k (c3, true) = isLeft)
    (hrx4 : dyadRX k (c4, true) = isLeft)
    (hrx0b : dyadRX k (c0, false) = isLeft) (hrx1b : dyadRX k (c1, false) = isLeft)
    (hrx2b : dyadRX k (c2, false) = isLeft) (hrx3b : dyadRX k (c3, false) = isLeft)
    (hk0T : dyadKind p k (c0, true) = .topW1S1E1) (hk0B : dyadKind p k (c0, false) = .topS2E0)
    (hk1T : dyadKind p k (c1, true) = .topW2E0)   (hk1B : dyadKind p k (c1, false) = .topW1E0)
    (hk2T : dyadKind p k (c2, true) = .topW1S0)   (hk2B : dyadKind p k (c2, false) = .topSel)
    (hk3T : dyadKind p k (c3, true) = .topV2Zv)   (hk3B : dyadKind p k (c3, false) = .topW0S1)
    {t4 : DyadTile} (hk4T : dyadKind p k (c4, true) = t4)
    {y : Fin 3 → DyadVert p k} {v4 : Fin (dCard t4)}
    (hp4 : dPW? t4 = some v4)
    (hy_sync : ∀ I, f.w I ≠ 0 → ((⟨(c4, true), dCast hk4T v4⟩ : DyadVert p k) ∈ I ↔ y 1 ∈ I)) :
    gStdMass f (globalR p k) y 0 ≤ 2 * gStdMass f (globalR p k) (fun r => ⟨(c0, true), dCast hk0T (topW1S1E1_W r)⟩) 0 := by
  let x : Fin 3 → DyadVert p k := fun r => ⟨(c0, true), dCast hk0T (topW1S1E1_W r)⟩
  let zb : Fin 3 → DyadVert p k := fun r => ⟨(c0, false), dCast hk0B (topS2E0_W r)⟩
  let za : Fin 3 → DyadVert p k := fun r => ⟨(c1, true), dCast hk1T (topW2E0_W r)⟩
  let b : Fin 3 → DyadVert p k := fun r => ⟨(c1, false), dCast hk1B (topW1E0_W r)⟩
  let a : Fin 3 → DyadVert p k := fun r => ⟨(c2, true), dCast hk2T (topW1S0_W r)⟩
  let sel : Fin 3 → DyadVert p k := fun r => ⟨(c2, false), dCast hk2B (topSel_S r)⟩
  let v2 : Fin 3 → DyadVert p k := fun r => ⟨(c3, true), dCast hk3T (topV2Zv_WX r)⟩
  let zv : Fin 3 → DyadVert p k := fun r => ⟨(c3, true), dCast hk3T (topV2Zv_WY r)⟩
  let nv : Fin 3 → DyadVert p k := fun r => ⟨(c3, false), dCast hk3B (topW0S1_W r)⟩
  -- Prisms
  have hx := mk_stdPrism_2 hw hk0T topW1S1E1_L0 topW1S1E1_Rf topW1S1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hzb := mk_stdPrism_2 hw hk0B (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topS2E0_Rf topS2E0_W 1 2 0 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hza := mk_stdPrism_2 hw hk1T (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topW2E0_Rf topW2E0_W 1 2 0 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb := mk_stdPrism_3 hw hk1B (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) (fun | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩) topW1E0_Rf topW1E0_W 1 2 0 0 1 2 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ha := mk_stdPrism_3 hw hk2T (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) (fun | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩) topW1S0_Rf topW1S0_W 1 2 0 0 1 2 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsel := cell_tri hk2B topSel_S (by decide) (by decide)
  have hnv := mk_stdPrism_2 hw hk3B (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topW0S1_Rf topW0S1_W 1 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv2 := mk_stdPrism_2 hw hk3T topV2Zv_L0 topV2Zv_RfX topV2Zv_WX 1 2 0 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hzv := mk_stdPrism_2 hw hk3T topV2Zv_L0 topV2Zv_RfY topV2Zv_WY 1 2 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Port diamond syncs on `topW1S1E1` (`PE ~ W 1`, `PS ~ W 1`)
  have sxPE := cell_diam_sync hw hk0T topW1S1E1_PE (topW1S1E1_W 1) ⟨30, by decide⟩ ⟨31, by decide⟩ (by decide) (by decide)
  have sxPS := cell_diam_sync hw hk0T topW1S1E1_PS (topW1S1E1_W 1) ⟨32, by decide⟩ ⟨33, by decide⟩ (by decide) (by decide)
  -- Helper for H-bridge in `isLeft` direction
  have mkH : ∀ {ca cb : DyadCell k} {ta tb : DyadTile} (hka : dyadKind p k ca = ta) (hkb : dyadKind p k cb = tb)
      {va : Fin (dCard ta)} {vb : Fin (dCard tb)},
      ca.2 = cb.2 → (if isLeft then cb.1.val + 1 = ca.1.val else ca.1.val + 1 = cb.1.val) →
      dyadRX k ca = isLeft → dyadRX k cb = isLeft →
      dPE? ta = some va → dPW? tb = some vb →
      (planarDyadicGraph p k).Adj ⟨ca, dCast hka va⟩ ⟨cb, dCast hkb vb⟩ := by
    intro ca cb ta tb hka hkb va vb ht hc hxa hxb hpa hpb
    apply sig_hBridge_adj hka hkb ht
    cases isLeft
    · left; exact ⟨hc, hxa, hxb, hpa, hpb⟩
    · right; exact ⟨hc, hxa, hxb, hpa, hpb⟩
  -- The 10 COVER conflict edges
  have e_x_za : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ za 2 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (mkH hk0T hk1T rfl hadj01 hrx0 hrx1 rfl rfl) I hI ⟨(sxPE I hI).2 h1, h2⟩
  have e_za_a : ∀ I, f.w I ≠ 0 → ¬ (za 0 ∈ I ∧ a 1 ∈ I) :=
    adj_disj (mkH hk1T hk2T rfl hadj12 hrx1 hrx2 rfl rfl)
  have e_x_zb : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ zb 2 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (sig_vBridge_adj hc0_lt hk0B hk0T rfl rfl) I hI ⟨h2, (sxPS I hI).2 h1⟩
  have e_zb_b : ∀ I, f.w I ≠ 0 → ¬ (zb 0 ∈ I ∧ b 1 ∈ I) :=
    adj_disj (mkH hk0B hk1B rfl hadj01 hrx0b hrx1b rfl rfl)
  have e_sel_a : ∀ I, f.w I ≠ 0 → ¬ (sel 0 ∈ I ∧ a 0 ∈ I) :=
    adj_disj (sig_vBridge_adj hc2_lt hk2B hk2T rfl rfl)
  have e_sel_b : ∀ I, f.w I ≠ 0 → ¬ (sel 1 ∈ I ∧ b 0 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (mkH hk1B hk2B rfl hadj12 hrx1b hrx2b rfl rfl) I hI ⟨h2, h1⟩
  have e_sel_nv : ∀ I, f.w I ≠ 0 → ¬ (sel 2 ∈ I ∧ nv 0 ∈ I) :=
    adj_disj (mkH hk2B hk3B rfl hadj23 hrx2b hrx3b rfl rfl)
  have e_nv_v2 : ∀ I, f.w I ≠ 0 → ¬ (nv 1 ∈ I ∧ v2 1 ∈ I) :=
    adj_disj (sig_vBridge_adj hc3_lt hk3B hk3T rfl rfl)
  have e_v2_zv : ∀ I, f.w I ≠ 0 → ¬ (v2 1 ∈ I ∧ zv 2 ∈ I) :=
    adj_disj (dyadGraph_intra (dGraph_adj_dCast hk3T ((dAdjBool_iff .topV2Zv _ _).1 (by decide)))
      (dIsVetoPair_dCast hk3T (topV2Zv_WX 1) (topV2Zv_WY 2)))
  have e_zv_y : ∀ I, f.w I ≠ 0 → ¬ (zv 0 ∈ I ∧ y 1 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (mkH hk3T hk4T rfl hadj34 hrx3 hrx4 rfl hp4) I hI ⟨h1, (hy_sync I hI).2 h2⟩
  exact graph_cover_step hw (globalR_tri p k) hx hza hzb ha hb hsel hnv hv2 hzv
    e_x_za e_za_a e_x_zb e_zb_b e_sel_a e_sel_b e_sel_nv e_nv_v2 e_v2_zv e_zv_y

/-- **4-column `DISJ` block soundness** (works identically on Left branch `isLeft = true` and Right branch `isLeft = false`!):
given 4 consecutive columns `col0, col1, col2, col3` carrying `disjTile 0..3` and an output prism `y` at `col4`
whose `PW` port is synced to `y 1`, we get `2 * gStdMass f R x 0 ≤ gStdMass f R y 0`! -/
private lemma disjBlock_sound {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (isLeft : Bool) (c0 c1 c2 c3 c4 : Fin (12 * k + 4))
    (hc0_lt : c0.val < 12 * k + 3) (hc1_lt : c1.val < 12 * k + 3) (hc2_lt : c2.val < 12 * k + 3)
    (hadj01 : if isLeft then c1.val + 1 = c0.val else c0.val + 1 = c1.val)
    (hadj12 : if isLeft then c2.val + 1 = c1.val else c1.val + 1 = c2.val)
    (hadj23 : if isLeft then c3.val + 1 = c2.val else c2.val + 1 = c3.val)
    (hadj34 : if isLeft then c4.val + 1 = c3.val else c3.val + 1 = c4.val)
    (hrx0 : dyadRX k (c0, true) = isLeft) (hrx1 : dyadRX k (c1, true) = isLeft)
    (hrx2 : dyadRX k (c2, true) = isLeft) (hrx3 : dyadRX k (c3, true) = isLeft)
    (hrx4 : dyadRX k (c4, true) = isLeft)
    (hrx0b : dyadRX k (c0, false) = isLeft) (hrx1b : dyadRX k (c1, false) = isLeft)
    (hrx2b : dyadRX k (c2, false) = isLeft)
    (hk0T : dyadKind p k (c0, true) = .topW1S1E1) (hk0B : dyadKind p k (c0, false) = .topS0E2)
    (hk1T : dyadKind p k (c1, true) = .topZcC)    (hk1B : dyadKind p k (c1, false) = .topShW1S2E2)
    (hk2T : dyadKind p k (c2, true) = .topW0S0E1) (hk2B : dyadKind p k (c2, false) = .topW1S0)
    (hk3T : dyadKind p k (c3, true) = .topW0E2)
    {t4 : DyadTile} (hk4T : dyadKind p k (c4, true) = t4)
    {y : Fin 3 → DyadVert p k} (hy : IsGraphStdPrism f (globalR p k) y) {v4 : Fin (dCard t4)}
    (hp4 : dPW? t4 = some v4)
    (hy_sync : ∀ I, f.w I ≠ 0 → ((⟨(c4, true), dCast hk4T v4⟩ : DyadVert p k) ∈ I ↔ y 1 ∈ I)) :
    2 * gStdMass f (globalR p k) (fun r => ⟨(c0, true), dCast hk0T (topW1S1E1_W r)⟩) 0 ≤ gStdMass f (globalR p k) y 0 := by
  let x : Fin 3 → DyadVert p k := fun r => ⟨(c0, true), dCast hk0T (topW1S1E1_W r)⟩
  let zd : Fin 3 → DyadVert p k := fun r => ⟨(c0, false), dCast hk0B (topS0E2_W r)⟩
  let zc : Fin 3 → DyadVert p k := fun r => ⟨(c1, true), dCast hk1T (topZcC_WX r)⟩
  let c_v : Fin 3 → DyadVert p k := fun r => ⟨(c1, true), dCast hk1T (topZcC_WY r)⟩
  let d : Fin 3 → DyadVert p k := fun r => ⟨(c1, false), dCast hk1B (topShW1S2E2_W r)⟩
  let wp : Fin 3 → DyadVert p k := fun r => ⟨(c2, true), dCast hk2T (topW0S0E1_W r)⟩
  let wb : Fin 3 → DyadVert p k := fun r => ⟨(c2, false), dCast hk2B (topW1S0_W r)⟩
  let zw : Fin 3 → DyadVert p k := fun r => ⟨(c3, true), dCast hk3T (topW0E2_W r)⟩
  -- Prisms
  have hzc := mk_stdPrism_3 hw hk1T topZcC_L0 topZcC_L1 topZcC_RfX topZcC_WX 1 2 0 1 2 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc_v := mk_stdPrism_2 hw hk1T topZcC_L0 topZcC_RfY topZcC_WY 1 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hzd := mk_stdPrism_2 hw hk0B topS0E2_L0 topS0E2_Rf topS0E2_W 2 1 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := mk_shPrism_topSh hw hk1B
  have hwp := mk_stdPrism_2 hw hk2T topW0S0E1_L0 topW0S0E1_Rf topW0S0E1_W 1 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwb := mk_stdPrism_3 hw hk2B (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) (fun | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩) topW1S0_Rf topW1S0_W 1 2 0 0 1 2 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hzw := mk_stdPrism_2 hw hk3T topW0E2_L0 topW0E2_Rf topW0E2_W 2 1 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Port diamond syncs
  have sxPE := cell_diam_sync hw hk0T topW1S1E1_PE (topW1S1E1_W 1) ⟨30, by decide⟩ ⟨31, by decide⟩ (by decide) (by decide)
  have sxPS := cell_diam_sync hw hk0T topW1S1E1_PS (topW1S1E1_W 1) ⟨32, by decide⟩ ⟨33, by decide⟩ (by decide) (by decide)
  have scPE := cell_diam_sync hw hk1T topZcC_PE (topZcC_WY 1) ⟨34, by decide⟩ ⟨35, by decide⟩ (by decide) (by decide)
  have scPS := cell_diam_sync hw hk1T topZcC_PS (topZcC_WY 1) ⟨36, by decide⟩ ⟨37, by decide⟩ (by decide) (by decide)
  have sdPE := cell_diam_sync hw hk1B topShW1S2E2_PE (topShW1S2E2_W 2) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
  have sdPS := cell_diam_sync hw hk1B topShW1S2E2_PS (topShW1S2E2_W 2) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
  have swpPW := cell_diam_sync hw hk2T topW0S0E1_PW (topW0S0E1_W 0) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
  have swpPS := cell_diam_sync hw hk2T topW0S0E1_PS (topW0S0E1_W 0) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
  -- Helper for H-bridge in `isLeft` direction
  have mkH : ∀ {ca cb : DyadCell k} {ta tb : DyadTile} (hka : dyadKind p k ca = ta) (hkb : dyadKind p k cb = tb)
      {va : Fin (dCard ta)} {vb : Fin (dCard tb)},
      ca.2 = cb.2 → (if isLeft then cb.1.val + 1 = ca.1.val else ca.1.val + 1 = cb.1.val) →
      dyadRX k ca = isLeft → dyadRX k cb = isLeft →
      dPE? ta = some va → dPW? tb = some vb →
      (planarDyadicGraph p k).Adj ⟨ca, dCast hka va⟩ ⟨cb, dCast hkb vb⟩ := by
    intro ca cb ta tb hka hkb va vb ht hc hxa hxb hpa hpb
    apply sig_hBridge_adj hka hkb ht
    cases isLeft
    · left; exact ⟨hc, hxa, hxb, hpa, hpb⟩
    · right; exact ⟨hc, hxa, hxb, hpa, hpb⟩
  -- The 10 DISJ conflict edges
  have e_x_zc : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ zc 0 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (mkH hk0T hk1T rfl hadj01 hrx0 hrx1 rfl rfl) I hI ⟨(sxPE I hI).2 h1, h2⟩
  have e_zc_c : ∀ I, f.w I ≠ 0 → ¬ (zc 2 ∈ I ∧ c_v 1 ∈ I) :=
    adj_disj (dyadGraph_intra (dGraph_adj_dCast hk1T ((dAdjBool_iff .topZcC _ _).1 (by decide)))
      (dIsVetoPair_dCast hk1T (topZcC_WX 2) (topZcC_WY 1)))
  have e_x_zd : ∀ I, f.w I ≠ 0 → ¬ (x 1 ∈ I ∧ zd 0 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (sig_vBridge_adj hc0_lt hk0B hk0T rfl rfl) I hI ⟨h2, (sxPS I hI).2 h1⟩
  have e_zd_d : ∀ I, f.w I ≠ 0 → ¬ (zd 2 ∈ I ∧ d 1 ∈ I) :=
    adj_disj (mkH hk0B hk1B rfl hadj01 hrx0b hrx1b rfl rfl)
  have e_c_d : ∀ I, f.w I ≠ 0 → ¬ (c_v 1 ∈ I ∧ d 2 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (sig_vBridge_adj hc1_lt hk1B hk1T rfl rfl) I hI ⟨(sdPS I hI).2 h2, (scPS I hI).2 h1⟩
  have e_c_wp : ∀ I, f.w I ≠ 0 → ¬ (c_v 1 ∈ I ∧ wp 0 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (mkH hk1T hk2T rfl hadj12 hrx1 hrx2 rfl rfl) I hI ⟨(scPE I hI).2 h1, (swpPW I hI).2 h2⟩
  have e_wp_wb : ∀ I, f.w I ≠ 0 → ¬ (wp 0 ∈ I ∧ wb 0 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (sig_vBridge_adj hc2_lt hk2B hk2T rfl rfl) I hI ⟨h2, (swpPS I hI).2 h1⟩
  have e_d_wb : ∀ I, f.w I ≠ 0 → ¬ (d 2 ∈ I ∧ wb 1 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (mkH hk1B hk2B rfl hadj12 hrx1b hrx2b rfl rfl) I hI ⟨(sdPE I hI).2 h1, h2⟩
  have e_wp_zw : ∀ I, f.w I ≠ 0 → ¬ (wp 1 ∈ I ∧ zw 0 ∈ I) :=
    adj_disj (mkH hk2T hk3T rfl hadj23 hrx2 hrx3 rfl rfl)
  have e_zw_y : ∀ I, f.w I ≠ 0 → ¬ (zw 2 ∈ I ∧ y 1 ∈ I) := fun I hI ⟨h1, h2⟩ =>
    adj_disj (mkH hk3T hk4T rfl hadj34 hrx3 hrx4 rfl hp4) I hI ⟨h1, (hy_sync I hI).2 h2⟩
  exact graph_disj_step hw (globalR_tri p k) hzc hc_v hzd hd hwp hwb hzw hy
    e_x_zc e_zc_c e_x_zd e_zd_d e_c_d e_c_wp e_wp_wb e_d_wb e_wp_zw e_zw_y

/-- Canonical step-boundary prism on the Left (`isLeft = true`) or Right (`isLeft = false`) branch for `i ≤ k`. -/
def branchCol (k : ℕ) (isLeft : Bool) (i : ℕ) (hi : i ≤ k) : Fin (12 * k + 4) :=
  if i < k then
    if isLeft then ⟨6 * k - 6 * i, by omega⟩ else ⟨6 * k + 2 + 6 * i, by omega⟩
  else
    if isLeft then ⟨0, by omega⟩ else ⟨12 * k + 2, by omega⟩

private lemma branchKind_zero (p k : ℕ) (isLeft : Bool) (i : ℕ) (hlt : i < k)
    (hb : dyadicStepBit (dyadQ p k) k i = 0) :
    dyadKind p k (branchCol k isLeft i (le_of_lt hlt), true) = .topW1S1E1 := by
  unfold dyadKind branchCol
  simp only [hlt, ↓reduceIte]
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : ¬ (6 * k + 2 + 6 * i < 6 * k + 1) := by omega
    have h3 : 6 * k + 2 + 6 * i ≠ 6 * k + 1 := by omega
    have h4 : 6 * k + 2 + 6 * i < 12 * k + 2 := by omega
    simp [h2, h3, h4, hb, stepTile, disjTile]
  · simp only [↓reduceIte]
    have h1 : 6 * k - 6 * i ≠ 0 := by omega
    have h2 : 6 * k - 6 * i < 6 * k + 1 := by omega
    have h5 : (6 * k - (6 * k - 6 * i)) / 6 = i := by omega
    have h6 : (6 * k - (6 * k - 6 * i)) % 6 = 0 := by omega
    simp [h1, h2, h5, h6, hb, stepTile, coverTile]

private lemma branchKind_one (p k : ℕ) (isLeft : Bool) (i : ℕ) (hlt : i < k)
    (hb : dyadicStepBit (dyadQ p k) k i ≠ 0) :
    dyadKind p k (branchCol k isLeft i (le_of_lt hlt), true) = .topW1E1 := by
  unfold dyadKind branchCol
  simp only [hlt, ↓reduceIte]
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : ¬ (6 * k + 2 + 6 * i < 6 * k + 1) := by omega
    have h3 : 6 * k + 2 + 6 * i ≠ 6 * k + 1 := by omega
    have h4 : 6 * k + 2 + 6 * i < 12 * k + 2 := by omega
    simp [h2, h3, h4, hb, stepTile]
  · simp only [↓reduceIte]
    have h1 : 6 * k - 6 * i ≠ 0 := by omega
    have h2 : 6 * k - 6 * i < 6 * k + 1 := by omega
    have h5 : (6 * k - (6 * k - 6 * i)) / 6 = i := by omega
    have h6 : (6 * k - (6 * k - 6 * i)) % 6 = 0 := by omega
    simp [h1, h2, h5, h6, hb, stepTile]

private lemma branchKind_endL (p k : ℕ) (i : ℕ) (hi : i ≤ k) (hlt : ¬ (i < k)) :
    dyadKind p k (branchCol k true i hi, true) = .topEndPin := by
  unfold dyadKind branchCol; simp [hlt]

private lemma branchKind_endR (p k : ℕ) (i : ℕ) (hi : i ≤ k) (hlt : ¬ (i < k)) :
    dyadKind p k (branchCol k false i hi, true) = .topW1E1 := by
  unfold dyadKind branchCol
  simp only [hlt, Bool.false_eq_true, ↓reduceIte]
  have h1 : ¬ (12 * k + 2 < 6 * k + 1) := by omega
  have h2 : 12 * k + 2 ≠ 6 * k + 1 := by omega
  simp [h1, h2]

def branchVar (p k : ℕ) (isLeft : Bool) (i : ℕ) (hi : i ≤ k) : Fin 3 → DyadVert p k :=
  if hlt : i < k then
    if hb : dyadicStepBit (dyadQ p k) k i = 0 then
      fun r => ⟨(branchCol k isLeft i hi, true), dCast (branchKind_zero p k isLeft i hlt hb) (topW1S1E1_W r)⟩
    else
      fun r => ⟨(branchCol k isLeft i hi, true), dCast (branchKind_one p k isLeft i hlt hb) (topW1E1_W r)⟩
  else
    match isLeft with
    | true => fun r => ⟨(branchCol k true i hi, true), dCast (branchKind_endL p k i hi hlt) (topEndPin_W r)⟩
    | false => fun r => ⟨(branchCol k false i hi, true), dCast (branchKind_endR p k i hi hlt) (topW1E1_W r)⟩

/-- Helper: every `branchVar` is a standard prism whose `PW` port is synced to `(branchVar ... ) 1`! -/
private lemma branchVar_props {p k : ℕ} {f : FracColoring (planarDyadicGraph p k)} (hw : f.weight = 3)
    (isLeft : Bool) (i : ℕ) (hi : i ≤ k) :
    IsGraphStdPrism f (globalR p k) (branchVar p k isLeft i hi) ∧
    dyadRX k (branchCol k isLeft i hi, true) = isLeft ∧
    ∃ v : Fin (dCard (dyadKind p k (branchCol k isLeft i hi, true))),
      dPW? (dyadKind p k (branchCol k isLeft i hi, true)) = some v ∧
      ∀ I, f.w I ≠ 0 → ((⟨(branchCol k isLeft i hi, true), v⟩ : DyadVert p k) ∈ I ↔ branchVar p k isLeft i hi 1 ∈ I) := by
  have hrx : dyadRX k (branchCol k isLeft i hi, true) = isLeft := by
    unfold dyadRX branchCol
    by_cases hlt : i < k
    · cases isLeft
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq]; omega
    · cases isLeft
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq]; omega
  unfold branchVar
  by_cases hlt : i < k
  · simp only [hlt, ↓reduceDIte]
    by_cases hb : dyadicStepBit (dyadQ p k) k i = 0
    · simp only [hb, ↓reduceDIte]
      have hk := branchKind_zero p k isLeft i hlt hb
      refine ⟨mk_stdPrism_2 hw hk topW1S1E1_L0 topW1S1E1_Rf topW1S1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hrx, dCast hk topW1S1E1_PW, dPW_dCast hk rfl, ?_⟩
      exact cell_diam_sync hw hk topW1S1E1_PW (topW1S1E1_W 1) ⟨34, by decide⟩ ⟨35, by decide⟩ (by decide) (by decide)
    · simp only [hb, ↓reduceDIte]
      have hk := branchKind_one p k isLeft i hlt hb
      refine ⟨mk_stdPrism_2 hw hk topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hrx, dCast hk topW1E1_PW, dPW_dCast hk rfl, ?_⟩
      exact cell_diam_sync hw hk topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
  · simp only [hlt, ↓reduceDIte]
    cases isLeft
    · dsimp only
      have hk := branchKind_endR p k i hi hlt
      refine ⟨mk_stdPrism_2 hw hk topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hrx, dCast hk topW1E1_PW, dPW_dCast hk rfl, ?_⟩
      exact cell_diam_sync hw hk topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
    · dsimp only
      have hk := branchKind_endL p k i hi hlt
      refine ⟨mk_stdPrism_2 hw hk (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topEndPin_Rf topEndPin_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hrx, dCast hk topEndPin_X1, dPW_dCast hk rfl, fun _ _ => Iff.rfl⟩

/-- **Exact dyadic planar forcing soundness** (`Proposition~\ref{planar-exact-dyadic}`):
for EVERY `k ≥ 1`, EVERY odd `p < 2 ^ k`, and EVERY weight-3 fractional coloring `f` of
`planarDyadicGraph p k`, the event mass on `{dyadVetoU p k}` and `{dyadVetoV p k}` is
IDENTICALLY equal to `(p : ℝ) / 2 ^ k`! -/
theorem planarDyadicGraph_exact_sound (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k)
    (f : FracColoring (planarDyadicGraph p k)) (hw : f.weight = 3) :
    eventMass f.w {dyadVetoU p k} {dyadVetoV p k} = (p : ℝ) / (2 : ℝ) ^ k := by
  let q := dyadQ p k
  have h2k_even : (2 ^ k) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  have hq_odd : q % 2 = 1 := by dsimp [q, dyadQ]; omega
  have hq_lt : q < 2 ^ k := by dsimp [q, dyadQ]; omega
  -- Define `a i` (Left), `b i` (Right), and `u0` (Center)
  let u0Tri : Fin 3 → DyadVert p k := fun r => ⟨dyadVetoCell k, dCast (dyadKind_vetoCell p k) (dyadTopU0_W r)⟩
  let a : ℕ → ℝ := fun i => if h : i ≤ k then gStdMass f (globalR p k) (branchVar p k true i h) 0 else 0
  let b : ℕ → ℝ := fun i => if h : i ≤ k then gStdMass f (globalR p k) (branchVar p k false i h) 0 else 0
  have hu0_pr : IsGraphStdPrism f (globalR p k) u0Tri :=
    mk_stdPrism_2 hw (dyadKind_vetoCell p k) dyadTopU0_L0 dyadTopU0_Rf dyadTopU0_W 1 2 0 0 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Helper for 1-column `NEG` (`topW1E1`) negation between two adjacent columns in `isLeft` direction
  have neg_step : ∀ (isLeft : Bool) (ca cb : Fin (12 * k + 4))
      (hadj : if isLeft then cb.val + 1 = ca.val else ca.val + 1 = cb.val)
      (hxa : dyadRX k (ca, true) = isLeft) (hxb : dyadRX k (cb, true) = isLeft)
      {ta tb : DyadTile} (hka : dyadKind p k (ca, true) = ta) (hkb : dyadKind p k (cb, true) = tb)
      {X Y : Fin 3 → DyadVert p k} (hX : IsGraphStdPrism f (globalR p k) X) (hY : IsGraphStdPrism f (globalR p k) Y)
      {va : Fin (dCard ta)} {vb : Fin (dCard tb)}
      (hpa : dPE? ta = some va) (hpb : dPW? tb = some vb)
      (hsa : ∀ I, f.w I ≠ 0 → ((⟨(ca, true), dCast hka va⟩ : DyadVert p k) ∈ I ↔ X 1 ∈ I))
      (hsb : ∀ I, f.w I ≠ 0 → ((⟨(cb, true), dCast hkb vb⟩ : DyadVert p k) ∈ I ↔ Y 1 ∈ I)),
      gStdMass f (globalR p k) Y 0 = 1 - gStdMass f (globalR p k) X 0 := by
    intro isLeft ca cb hadj hxa hxb ta tb hka hkb X Y hX hY va vb hpa hpb hsa hsb
    have hbridge : (planarDyadicGraph p k).Adj ⟨(ca, true), dCast hka va⟩ ⟨(cb, true), dCast hkb vb⟩ := by
      apply sig_hBridge_adj hka hkb rfl
      cases isLeft
      · left; exact ⟨hadj, hxa, hxb, hpa, hpb⟩
      · right; exact ⟨hadj, hxa, hxb, hpa, hpb⟩
    exact graph_negEdge1_exact hw (globalR_tri p k) hX hY fun I hI ⟨h1, h2⟩ =>
      adj_disj hbridge I hI ⟨(hsa I hI).2 h1, (hsb I hI).2 h2⟩
  have hmk_eq : ∀ {c1 c2 : DyadCell k} {t : DyadTile} (h1 : dyadKind p k c1 = t) (h2 : dyadKind p k c2 = t)
      (v : Fin (dCard t)), c1 = c2 → (⟨c1, dCast h1 v⟩ : DyadVert p k) = ⟨c2, dCast h2 v⟩ := by
    intro c1 c2 t h1 h2 v hc; subst hc; rfl
  -- Glue at `i = 0`: `a 0 = 1 - u0` and `b 0 = 1 - u0`!
  have hrxT : ∀ {c : DyadCell k}, c.1.val < 6 * k + 1 → dyadRX k c = true := fun h => by
    unfold dyadRX; exact decide_eq_true h
  have hrxF : ∀ {c : DyadCell k}, ¬ (c.1.val < 6 * k + 1) → dyadRX k c = false := fun h => by
    unfold dyadRX; exact decide_eq_false h
  have ha0 : a 0 = 1 - gStdMass f (globalR p k) u0Tri 0 := by
    change gStdMass f (globalR p k) (branchVar p k true 0 (Nat.zero_le k)) 0 = 1 - gStdMass f (globalR p k) u0Tri 0
    obtain ⟨hpr, hrx, v, hpv, hsv⟩ := branchVar_props hw true 0 (Nat.zero_le k)
    have hcol0 : (branchCol k true 0 (Nat.zero_le k)).val = 6 * k := by
      unfold branchCol; simp [show 0 < k by omega]
    have suPW := cell_diam_sync hw (dyadKind_vetoCell p k) dyadTopU0_PW (dyadTopU0_W 1) ⟨34, by decide⟩ ⟨35, by decide⟩ (by decide) (by decide)
    have hbr : (planarDyadicGraph p k).Adj ⟨(branchCol k true 0 (Nat.zero_le k), true), v⟩ ⟨dyadVetoCell k, dCast (dyadKind_vetoCell p k) dyadTopU0_PW⟩ := by
      apply dyadGraph_hBridge
      refine ⟨rfl, by simp [dyadVetoCell, hcol0], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
      · unfold cellEastSig?; rw [hrx]; simp only [↓reduceIte]; exact hpv
      · unfold cellWestSig? dyadRX dyadVetoCell; simp; exact dPW_dCast (dyadKind_vetoCell p k) rfl
    exact graph_negEdge1_exact hw (globalR_tri p k) hu0_pr hpr fun I hI ⟨h1, h2⟩ =>
      adj_disj hbr I hI ⟨(hsv I hI).2 h2, (suPW I hI).2 h1⟩
  have hb0 : b 0 = 1 - gStdMass f (globalR p k) u0Tri 0 := by
    change gStdMass f (globalR p k) (branchVar p k false 0 (Nat.zero_le k)) 0 = 1 - gStdMass f (globalR p k) u0Tri 0
    obtain ⟨hpr, hrx, v, hpv, hsv⟩ := branchVar_props hw false 0 (Nat.zero_le k)
    have hcol0 : (branchCol k false 0 (Nat.zero_le k)).val = 6 * k + 2 := by
      unfold branchCol; simp [show 0 < k by omega]
    have suPE := cell_diam_sync hw (dyadKind_vetoCell p k) dyadTopU0_PE (dyadTopU0_W 1) ⟨32, by decide⟩ ⟨33, by decide⟩ (by decide) (by decide)
    have hbr : (planarDyadicGraph p k).Adj ⟨dyadVetoCell k, dCast (dyadKind_vetoCell p k) dyadTopU0_PE⟩ ⟨(branchCol k false 0 (Nat.zero_le k), true), v⟩ := by
      apply dyadGraph_hBridge
      refine ⟨rfl, by simp [dyadVetoCell, hcol0], Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
      · unfold cellEastSig? dyadRX dyadVetoCell; simp; exact dPE_dCast (dyadKind_vetoCell p k) rfl
      · unfold cellWestSig?; rw [hrx]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hpv
    exact graph_negEdge1_exact hw (globalR_tri p k) hu0_pr hpr fun I hI ⟨h1, h2⟩ =>
      adj_disj hbr I hI ⟨(suPE I hI).2 h1, (hsv I hI).2 h2⟩
  have hglue : a 0 = b 0 := ha0.trans hb0.symm
  -- Helper: tile kind inside step `i < k`, offset `s < 6` on Left/Right branch
  have hstepKind : ∀ (isLeft : Bool) (i s : ℕ) (hi : i < k) (hs : s < 6) (top : Bool),
      let col : Fin (12 * k + 4) := if isLeft then ⟨6 * k - 6 * i - s, by omega⟩ else ⟨6 * k + 2 + 6 * i + s, by omega⟩
      dyadKind p k (col, top) = stepTile isLeft (dyadicStepBit q k i) s top := by
    intro isLeft i s hi hs top col
    unfold dyadKind; dsimp [col]
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 : ¬ (6 * k + 2 + 6 * i + s < 6 * k + 1) := by omega
      have h3 : 6 * k + 2 + 6 * i + s ≠ 6 * k + 1 := by omega
      have h4 : 6 * k + 2 + 6 * i + s < 12 * k + 2 := by omega
      have h5 : (6 * k + 2 + 6 * i + s - (6 * k + 2)) / 6 = i := by omega
      have h6 : (6 * k + 2 + 6 * i + s - (6 * k + 2)) % 6 = s := by omega
      simp [h2, h3, h4, h5, h6, q]
    · simp only [↓reduceIte]
      have h1 : 6 * k - 6 * i - s ≠ 0 := by omega
      have h2 : 6 * k - 6 * i - s < 6 * k + 1 := by omega
      have h5 : (6 * k - (6 * k - 6 * i - s)) / 6 = i := by omega
      have h6 : (6 * k - (6 * k - 6 * i - s)) % 6 = s := by omega
      simp [h1, h2, h5, h6, q]
  -- Left recurrence `hL`: `a (i + 1) ≤ 2 * a i - bit_i`
  have hL : ∀ i < k, a (i + 1) ≤ 2 * a i - (dyadicStepBit q k i : ℝ) := by
    intro i hi
    have hi_le : i ≤ k := by omega
    have hi1_le : i + 1 ≤ k := by omega
    dsimp [a]; simp only [hi_le, hi1_le, ↓reduceDIte]
    obtain ⟨hy_pr, hy_rx, vy, hpy, hsy⟩ := branchVar_props hw true (i + 1) hi1_le
    let cnext : Fin (12 * k + 4) := branchCol k true (i + 1) hi1_le
    have hcnext_eq : cnext.val = 6 * k - 6 * i - 6 := by
      dsimp only [cnext]; unfold branchCol
      by_cases hlt : i + 1 < k
      · simp only [hlt, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte]; omega
    have hy_rx' : dyadRX k (cnext, true) = true := hy_rx
    have hpy' : dPW? (dyadKind p k (cnext, true)) = some vy := hpy
    have hsy' : ∀ I, f.w I ≠ 0 → ((⟨(cnext, true), dCast (rfl : dyadKind p k (cnext, true) = dyadKind p k (cnext, true)) vy⟩ : DyadVert p k) ∈ I ↔ branchVar p k true (i + 1) hi1_le 1 ∈ I) := hsy
    let c0 : Fin (12 * k + 4) := ⟨6 * k - 6 * i, by omega⟩
    let c1 : Fin (12 * k + 4) := ⟨6 * k - 6 * i - 1, by omega⟩
    let c2 : Fin (12 * k + 4) := ⟨6 * k - 6 * i - 2, by omega⟩
    let c3 : Fin (12 * k + 4) := ⟨6 * k - 6 * i - 3, by omega⟩
    let c4 : Fin (12 * k + 4) := ⟨6 * k - 6 * i - 4, by omega⟩
    let c5 : Fin (12 * k + 4) := ⟨6 * k - 6 * i - 5, by omega⟩
    have hbit01 : dyadicStepBit q k i = 0 ∨ dyadicStepBit q k i = 1 := by
      unfold dyadicStepBit; split_ifs <;> omega
    rcases hbit01 with hb0' | hb1'
    · -- `bit = 0`: COVER(0..3) → NEG(4) → NEG(5) → cnext
      rw [hb0', Nat.cast_zero, sub_zero]
      have hk0T : dyadKind p k (c0, true) = .topW1S1E1 := by simpa [c0, hb0', stepTile, coverTile] using hstepKind true i 0 hi (by omega) true
      have hk0B : dyadKind p k (c0, false) = .topS2E0 := by simpa [c0, hb0', stepTile, coverTile] using hstepKind true i 0 hi (by omega) false
      have hk1T : dyadKind p k (c1, true) = .topW2E0 := by simpa [c1, hb0', stepTile, coverTile] using hstepKind true i 1 hi (by omega) true
      have hk1B : dyadKind p k (c1, false) = .topW1E0 := by simpa [c1, hb0', stepTile, coverTile] using hstepKind true i 1 hi (by omega) false
      have hk2T : dyadKind p k (c2, true) = .topW1S0 := by simpa [c2, hb0', stepTile, coverTile] using hstepKind true i 2 hi (by omega) true
      have hk2B : dyadKind p k (c2, false) = .topSel := by simpa [c2, hb0', stepTile, coverTile] using hstepKind true i 2 hi (by omega) false
      have hk3T : dyadKind p k (c3, true) = .topV2Zv := by simpa [c3, hb0', stepTile, coverTile] using hstepKind true i 3 hi (by omega) true
      have hk3B : dyadKind p k (c3, false) = .topW0S1 := by simpa [c3, hb0', stepTile, coverTile] using hstepKind true i 3 hi (by omega) false
      have hk4T : dyadKind p k (c4, true) = .topW1E1 := by simpa [c4, hb0', stepTile] using hstepKind true i 4 hi (by omega) true
      have hk5T : dyadKind p k (c5, true) = .topW1E1 := by simpa [c5, hb0', stepTile] using hstepKind true i 5 hi (by omega) true
      let mTri : Fin 3 → DyadVert p k := fun r => ⟨(c4, true), dCast hk4T (topW1E1_W r)⟩
      let nTri : Fin 3 → DyadVert p k := fun r => ⟨(c5, true), dCast hk5T (topW1E1_W r)⟩
      have hm_pr := mk_stdPrism_2 hw hk4T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hn_pr := mk_stdPrism_2 hw hk5T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have smPW := cell_diam_sync hw hk4T topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
      have smPE := cell_diam_sync hw hk4T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have snPW := cell_diam_sync hw hk5T topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
      have snPE := cell_diam_sync hw hk5T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have hcov := coverBlock_sound hw true c0 c1 c2 c3 c4 (by dsimp [c0]; omega) (by dsimp [c2]; omega) (by dsimp [c3]; omega)
        (by dsimp [c0, c1]; omega) (by dsimp [c1, c2]; omega) (by dsimp [c2, c3]; omega) (by dsimp [c3, c4]; omega)
        (hrxT (by dsimp [c0]; omega)) (hrxT (by dsimp [c1]; omega))
        (hrxT (by dsimp [c2]; omega)) (hrxT (by dsimp [c3]; omega))
        (hrxT (by dsimp [c4]; omega))
        (hrxT (by dsimp [c0]; omega)) (hrxT (by dsimp [c1]; omega))
        (hrxT (by dsimp [c2]; omega)) (hrxT (by dsimp [c3]; omega))
        hk0T hk0B hk1T hk1B hk2T hk2B hk3T hk3B hk4T (y := mTri) rfl smPW
      have hneg1 := neg_step true c4 c5 (by dsimp [c4, c5]; omega)
        (hrxT (by dsimp [c4]; omega)) (hrxT (by dsimp [c5]; omega))
        hk4T hk5T hm_pr hn_pr rfl rfl smPE snPW
      have hneg2 := neg_step true c5 cnext (by dsimp [c5]; omega)
        (hrxT (by dsimp [c5]; omega)) hy_rx'
        hk5T rfl hn_pr hy_pr rfl hpy' snPE hsy'
      have hbv0 : branchVar p k true i hi_le = fun r => ⟨(c0, true), dCast hk0T (topW1S1E1_W r)⟩ := by
        funext r; unfold branchVar
        have hb0q : dyadicStepBit (dyadQ p k) k i = 0 := hb0'
        simp only [hi, hb0q, ↓reduceDIte]
        exact hmk_eq _ hk0T _ (Prod.ext (by unfold branchCol; simp [hi, c0]) rfl)
      rw [hbv0]; linarith
    · -- `bit = 1`: NEG(0) → DISJ(1..4) → NEG(5) → cnext
      rw [hb1', Nat.cast_one]
      have hk0T : dyadKind p k (c0, true) = .topW1E1 := by simpa [c0, hb1', stepTile] using hstepKind true i 0 hi (by omega) true
      have hk1T : dyadKind p k (c1, true) = .topW1S1E1 := by simpa [c1, hb1', stepTile, disjTile] using hstepKind true i 1 hi (by omega) true
      have hk1B : dyadKind p k (c1, false) = .topS0E2 := by simpa [c1, hb1', stepTile, disjTile] using hstepKind true i 1 hi (by omega) false
      have hk2T : dyadKind p k (c2, true) = .topZcC := by simpa [c2, hb1', stepTile, disjTile] using hstepKind true i 2 hi (by omega) true
      have hk2B : dyadKind p k (c2, false) = .topShW1S2E2 := by simpa [c2, hb1', stepTile, disjTile] using hstepKind true i 2 hi (by omega) false
      have hk3T : dyadKind p k (c3, true) = .topW0S0E1 := by simpa [c3, hb1', stepTile, disjTile] using hstepKind true i 3 hi (by omega) true
      have hk3B : dyadKind p k (c3, false) = .topW1S0 := by simpa [c3, hb1', stepTile, disjTile] using hstepKind true i 3 hi (by omega) false
      have hk4T : dyadKind p k (c4, true) = .topW0E2 := by simpa [c4, hb1', stepTile, disjTile] using hstepKind true i 4 hi (by omega) true
      have hk5T : dyadKind p k (c5, true) = .topW1E1 := by simpa [c5, hb1', stepTile] using hstepKind true i 5 hi (by omega) true
      let aTri : Fin 3 → DyadVert p k := fun r => ⟨(c0, true), dCast hk0T (topW1E1_W r)⟩
      let abTri : Fin 3 → DyadVert p k := fun r => ⟨(c1, true), dCast hk1T (topW1S1E1_W r)⟩
      let ytTri : Fin 3 → DyadVert p k := fun r => ⟨(c5, true), dCast hk5T (topW1E1_W r)⟩
      have ha_pr := mk_stdPrism_2 hw hk0T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hab_pr := mk_stdPrism_2 hw hk1T topW1S1E1_L0 topW1S1E1_Rf topW1S1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hyt_pr := mk_stdPrism_2 hw hk5T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have saPE := cell_diam_sync hw hk0T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have sabPW := cell_diam_sync hw hk1T topW1S1E1_PW (topW1S1E1_W 1) ⟨34, by decide⟩ ⟨35, by decide⟩ (by decide) (by decide)
      have sytPW := cell_diam_sync hw hk5T topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
      have sytPE := cell_diam_sync hw hk5T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have hneg1 := neg_step true c0 c1 (by dsimp [c0, c1]; omega)
        (hrxT (by dsimp [c0]; omega)) (hrxT (by dsimp [c1]; omega))
        hk0T hk1T ha_pr hab_pr rfl rfl saPE sabPW
      have hdisj := disjBlock_sound hw true c1 c2 c3 c4 c5 (by dsimp [c1]; omega) (by dsimp [c2]; omega) (by dsimp [c3]; omega)
        (by dsimp [c1, c2]; omega) (by dsimp [c2, c3]; omega) (by dsimp [c3, c4]; omega) (by dsimp [c4, c5]; omega)
        (hrxT (by dsimp [c1]; omega)) (hrxT (by dsimp [c2]; omega))
        (hrxT (by dsimp [c3]; omega)) (hrxT (by dsimp [c4]; omega))
        (hrxT (by dsimp [c5]; omega))
        (hrxT (by dsimp [c1]; omega)) (hrxT (by dsimp [c2]; omega)) (hrxT (by dsimp [c3]; omega))
        hk1T hk1B hk2T hk2B hk3T hk3B hk4T hk5T hyt_pr rfl sytPW
      have hneg2 := neg_step true c5 cnext (by dsimp [c5]; omega)
        (hrxT (by dsimp [c5]; omega)) hy_rx'
        hk5T rfl hyt_pr hy_pr rfl hpy' sytPE hsy'
      have hbv0 : branchVar p k true i hi_le = aTri := by
        funext r; unfold branchVar
        have hb1q : dyadicStepBit (dyadQ p k) k i ≠ 0 := by dsimp [q] at hb1'; omega
        simp only [hi, hb1q, ↓reduceDIte]
        exact hmk_eq _ hk0T _ (Prod.ext (by unfold branchCol; simp [hi, c0]) rfl)
      rw [hbv0]; linarith
  -- Right recurrence `hR`: `2 * b i - bit_i ≤ b (i + 1)`
  have hR : ∀ i < k, 2 * b i - (dyadicStepBit q k i : ℝ) ≤ b (i + 1) := by
    intro i hi
    have hi_le : i ≤ k := by omega
    have hi1_le : i + 1 ≤ k := by omega
    dsimp [b]; simp only [hi_le, hi1_le, ↓reduceDIte]
    obtain ⟨hy_pr, hy_rx, vy, hpy, hsy⟩ := branchVar_props hw false (i + 1) hi1_le
    let cnext : Fin (12 * k + 4) := branchCol k false (i + 1) hi1_le
    have hcnext_eq : cnext.val = 6 * k + 2 + 6 * i + 6 := by
      dsimp only [cnext]; unfold branchCol
      by_cases hlt : i + 1 < k
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; omega
    have hy_rx' : dyadRX k (cnext, true) = false := hy_rx
    have hpy' : dPW? (dyadKind p k (cnext, true)) = some vy := hpy
    have hsy' : ∀ I, f.w I ≠ 0 → ((⟨(cnext, true), dCast (rfl : dyadKind p k (cnext, true) = dyadKind p k (cnext, true)) vy⟩ : DyadVert p k) ∈ I ↔ branchVar p k false (i + 1) hi1_le 1 ∈ I) := hsy
    let c0 : Fin (12 * k + 4) := ⟨6 * k + 2 + 6 * i, by omega⟩
    let c1 : Fin (12 * k + 4) := ⟨6 * k + 2 + 6 * i + 1, by omega⟩
    let c2 : Fin (12 * k + 4) := ⟨6 * k + 2 + 6 * i + 2, by omega⟩
    let c3 : Fin (12 * k + 4) := ⟨6 * k + 2 + 6 * i + 3, by omega⟩
    let c4 : Fin (12 * k + 4) := ⟨6 * k + 2 + 6 * i + 4, by omega⟩
    let c5 : Fin (12 * k + 4) := ⟨6 * k + 2 + 6 * i + 5, by omega⟩
    have hbit01 : dyadicStepBit q k i = 0 ∨ dyadicStepBit q k i = 1 := by
      unfold dyadicStepBit; split_ifs <;> omega
    rcases hbit01 with hb0' | hb1'
    · -- `bit = 0`: DISJ(0..3) → NEG(4) → NEG(5) → cnext
      rw [hb0', Nat.cast_zero, sub_zero]
      have hk0T : dyadKind p k (c0, true) = .topW1S1E1 := by simpa [c0, hb0', stepTile, disjTile] using hstepKind false i 0 hi (by omega) true
      have hk0B : dyadKind p k (c0, false) = .topS0E2 := by simpa [c0, hb0', stepTile, disjTile] using hstepKind false i 0 hi (by omega) false
      have hk1T : dyadKind p k (c1, true) = .topZcC := by simpa [c1, hb0', stepTile, disjTile] using hstepKind false i 1 hi (by omega) true
      have hk1B : dyadKind p k (c1, false) = .topShW1S2E2 := by simpa [c1, hb0', stepTile, disjTile] using hstepKind false i 1 hi (by omega) false
      have hk2T : dyadKind p k (c2, true) = .topW0S0E1 := by simpa [c2, hb0', stepTile, disjTile] using hstepKind false i 2 hi (by omega) true
      have hk2B : dyadKind p k (c2, false) = .topW1S0 := by simpa [c2, hb0', stepTile, disjTile] using hstepKind false i 2 hi (by omega) false
      have hk3T : dyadKind p k (c3, true) = .topW0E2 := by simpa [c3, hb0', stepTile, disjTile] using hstepKind false i 3 hi (by omega) true
      have hk4T : dyadKind p k (c4, true) = .topW1E1 := by simpa [c4, hb0', stepTile] using hstepKind false i 4 hi (by omega) true
      have hk5T : dyadKind p k (c5, true) = .topW1E1 := by simpa [c5, hb0', stepTile] using hstepKind false i 5 hi (by omega) true
      let mTri : Fin 3 → DyadVert p k := fun r => ⟨(c4, true), dCast hk4T (topW1E1_W r)⟩
      let nTri : Fin 3 → DyadVert p k := fun r => ⟨(c5, true), dCast hk5T (topW1E1_W r)⟩
      have hm_pr := mk_stdPrism_2 hw hk4T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hn_pr := mk_stdPrism_2 hw hk5T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have smPW := cell_diam_sync hw hk4T topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
      have smPE := cell_diam_sync hw hk4T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have snPW := cell_diam_sync hw hk5T topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
      have snPE := cell_diam_sync hw hk5T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have hdisj := disjBlock_sound hw false c0 c1 c2 c3 c4 (by dsimp [c0]; omega) (by dsimp [c1]; omega) (by dsimp [c2]; omega)
        (by dsimp [c0, c1]) (by dsimp [c1, c2]) (by dsimp [c2, c3]) (by dsimp [c3, c4])
        (hrxF (by dsimp [c0]; omega)) (hrxF (by dsimp [c1]; omega))
        (hrxF (by dsimp [c2]; omega)) (hrxF (by dsimp [c3]; omega))
        (hrxF (by dsimp [c4]; omega))
        (hrxF (by dsimp [c0]; omega)) (hrxF (by dsimp [c1]; omega)) (hrxF (by dsimp [c2]; omega))
        hk0T hk0B hk1T hk1B hk2T hk2B hk3T hk4T hm_pr rfl smPW
      have hneg1 := neg_step false c4 c5 (by dsimp [c4, c5])
        (hrxF (by dsimp [c4]; omega)) (hrxF (by dsimp [c5]; omega))
        hk4T hk5T hm_pr hn_pr rfl rfl smPE snPW
      have hneg2 := neg_step false c5 cnext (by dsimp [c5]; omega)
        (hrxF (by dsimp [c5]; omega)) hy_rx'
        hk5T rfl hn_pr hy_pr rfl hpy' snPE hsy'
      have hbv0 : branchVar p k false i hi_le = fun r => ⟨(c0, true), dCast hk0T (topW1S1E1_W r)⟩ := by
        funext r; unfold branchVar
        have hb0q : dyadicStepBit (dyadQ p k) k i = 0 := hb0'
        simp only [hi, hb0q, ↓reduceDIte]
        exact hmk_eq _ hk0T _ (Prod.ext (by unfold branchCol; simp [hi, c0]) rfl)
      rw [hbv0]; linarith
    · -- `bit = 1`: NEG(0) → COVER(1..4) → NEG(5) → cnext
      rw [hb1', Nat.cast_one]
      have hk0T : dyadKind p k (c0, true) = .topW1E1 := by simpa [c0, hb1', stepTile] using hstepKind false i 0 hi (by omega) true
      have hk1T : dyadKind p k (c1, true) = .topW1S1E1 := by simpa [c1, hb1', stepTile, coverTile] using hstepKind false i 1 hi (by omega) true
      have hk1B : dyadKind p k (c1, false) = .topS2E0 := by simpa [c1, hb1', stepTile, coverTile] using hstepKind false i 1 hi (by omega) false
      have hk2T : dyadKind p k (c2, true) = .topW2E0 := by simpa [c2, hb1', stepTile, coverTile] using hstepKind false i 2 hi (by omega) true
      have hk2B : dyadKind p k (c2, false) = .topW1E0 := by simpa [c2, hb1', stepTile, coverTile] using hstepKind false i 2 hi (by omega) false
      have hk3T : dyadKind p k (c3, true) = .topW1S0 := by simpa [c3, hb1', stepTile, coverTile] using hstepKind false i 3 hi (by omega) true
      have hk3B : dyadKind p k (c3, false) = .topSel := by simpa [c3, hb1', stepTile, coverTile] using hstepKind false i 3 hi (by omega) false
      have hk4T : dyadKind p k (c4, true) = .topV2Zv := by simpa [c4, hb1', stepTile, coverTile] using hstepKind false i 4 hi (by omega) true
      have hk4B : dyadKind p k (c4, false) = .topW0S1 := by simpa [c4, hb1', stepTile, coverTile] using hstepKind false i 4 hi (by omega) false
      have hk5T : dyadKind p k (c5, true) = .topW1E1 := by simpa [c5, hb1', stepTile] using hstepKind false i 5 hi (by omega) true
      let bTri : Fin 3 → DyadVert p k := fun r => ⟨(c0, true), dCast hk0T (topW1E1_W r)⟩
      let bbTri : Fin 3 → DyadVert p k := fun r => ⟨(c1, true), dCast hk1T (topW1S1E1_W r)⟩
      let ytTri : Fin 3 → DyadVert p k := fun r => ⟨(c5, true), dCast hk5T (topW1E1_W r)⟩
      have hb_pr := mk_stdPrism_2 hw hk0T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hbb_pr := mk_stdPrism_2 hw hk1T topW1S1E1_L0 topW1S1E1_Rf topW1S1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hyt_pr := mk_stdPrism_2 hw hk5T topW1E1_L0 topW1E1_Rf topW1E1_W 1 2 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have sbPE := cell_diam_sync hw hk0T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have sbbPW := cell_diam_sync hw hk1T topW1S1E1_PW (topW1S1E1_W 1) ⟨34, by decide⟩ ⟨35, by decide⟩ (by decide) (by decide)
      have sytPW := cell_diam_sync hw hk5T topW1E1_PW (topW1E1_W 1) ⟨31, by decide⟩ ⟨32, by decide⟩ (by decide) (by decide)
      have sytPE := cell_diam_sync hw hk5T topW1E1_PE (topW1E1_W 1) ⟨29, by decide⟩ ⟨30, by decide⟩ (by decide) (by decide)
      have hneg1 := neg_step false c0 c1 (by dsimp [c0, c1])
        (hrxF (by dsimp [c0]; omega)) (hrxF (by dsimp [c1]; omega))
        hk0T hk1T hb_pr hbb_pr rfl rfl sbPE sbbPW
      have hcov := coverBlock_sound hw false c1 c2 c3 c4 c5 (by dsimp [c1]; omega) (by dsimp [c3]; omega) (by dsimp [c4]; omega)
        (by dsimp [c1, c2]) (by dsimp [c2, c3]) (by dsimp [c3, c4]) (by dsimp [c4, c5])
        (hrxF (by dsimp [c1]; omega)) (hrxF (by dsimp [c2]; omega))
        (hrxF (by dsimp [c3]; omega)) (hrxF (by dsimp [c4]; omega))
        (hrxF (by dsimp [c5]; omega))
        (hrxF (by dsimp [c1]; omega)) (hrxF (by dsimp [c2]; omega))
        (hrxF (by dsimp [c3]; omega)) (hrxF (by dsimp [c4]; omega))
        hk1T hk1B hk2T hk2B hk3T hk3B hk4T hk4B hk5T (y := ytTri) rfl sytPW
      have hneg2 := neg_step false c5 cnext (by dsimp [c5]; omega)
        (hrxF (by dsimp [c5]; omega)) hy_rx'
        hk5T rfl hyt_pr hy_pr rfl hpy' sytPE hsy'
      have hbv0 : branchVar p k false i hi_le = bTri := by
        funext r; unfold branchVar
        have hb1q : dyadicStepBit (dyadQ p k) k i ≠ 0 := by dsimp [q] at hb1'; omega
        simp only [hi, hb1q, ↓reduceDIte]
        exact hmk_eq _ hk0T _ (Prod.ext (by unfold branchCol; simp [hi, c0]) rfl)
      rw [hbv0]; linarith
  -- Endpoints: `1 ≤ a k` (pin in `topEndPin` at `(0, true)`) and `b k ≤ 1`!
  have hpin : 1 ≤ a k := by
    dsimp [a]; simp only [le_rfl, ↓reduceDIte]
    have hke : dyadKind p k (⟨0, by omega⟩, true) = .topEndPin := by unfold dyadKind; simp
    have hpr := (branchVar_props hw true k le_rfl).1
    apply graph_endPin hw (globalR_tri p k) hpr
    intro I hI ⟨hR0, hW0⟩
    have s1 := cell_prop_sync hw hke (dR1 .topEndPin) (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s2 := cell_prop_sync hw hke (fun | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩) topEndPin_Rf 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hr1m : (⟨(⟨0, by omega⟩, true), dCast hke (dR1 .topEndPin 0)⟩ : DyadVert p k) ∈ I := by
      rw [← dR1_dCast hke 0]; exact ((dyad_all_rail_sync hw (⟨0, by omega⟩, true) I hI 0).2).2 hR0
    have hrf0 : (⟨(⟨0, by omega⟩, true), dCast hke (topEndPin_Rf 0)⟩ : DyadVert p k) ∈ I :=
      (s2 I hI 0).2 ((s1 I hI 0).2 hr1m)
    have hadj : (planarDyadicGraph p k).Adj ⟨(⟨0, by omega⟩, true), dCast hke (topEndPin_Rf 0)⟩
        ⟨(⟨0, by omega⟩, true), dCast hke (topEndPin_W 0)⟩ :=
      dyadGraph_intra (dGraph_adj_dCast hke ((dAdjBool_iff .topEndPin _ _).1 (by decide)))
        (dIsVetoPair_dCast hke (topEndPin_Rf 0) (topEndPin_W 0))
    have hW0' : (⟨(⟨0, by omega⟩, true), dCast hke (topEndPin_W 0)⟩ : DyadVert p k) ∈ I := by
      have hbv : branchVar p k true k le_rfl 0 = ⟨(⟨0, by omega⟩, true), dCast hke (topEndPin_W 0)⟩ := by
        unfold branchVar; simp only [lt_irrefl, ↓reduceDIte]
        exact hmk_eq _ hke _ (Prod.ext (by unfold branchCol; simp) rfl)
      rwa [← hbv]
    exact adj_disj hadj I hI ⟨hrf0, hW0'⟩
  have hcap : b k ≤ 1 := by
    dsimp [b]; simp only [le_rfl, ↓reduceDIte]
    exact graph_std_le_one hw (globalR_tri p k)
  -- Apply `exact_dyadic_forcing_sound`!
  have ha0_eq : a 0 = (q : ℝ) / (2 : ℝ) ^ k :=
    exact_dyadic_forcing_sound k q hk hq_odd hq_lt a b hglue hL hR hpin hcap
  -- Conclude `eventMass = u0 = 1 - q / 2^k = p / 2^k`!
  have hev : eventMass f.w {dyadVetoU p k} {dyadVetoV p k} = gStdMass f (globalR p k) u0Tri 0 := by
    unfold eventMass gStdMass
    congr 1; ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MeetsBoth, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_singleton, zero_add]
    have hU : dyadVetoU p k = globalR p k 0 := by
      have haux : ∀ (t : DyadTile) (h : t = .dyadTopU0),
          (h.symm ▸ dyadTopU0_vetoU : Fin (dCard t)) =
          cast (congrArg (fun x => Fin (dCard x)) h.symm) (dyadTopU0_L1 0) := by
        intro t h; subst h; rfl
      unfold dyadVetoU globalR dCast
      exact congrArg (Sigma.mk (dyadVetoCell k)) (haux _ (dyadKind_vetoCell p k))
    have hV : dyadVetoV p k = u0Tri 1 := by
      have haux : ∀ (t : DyadTile) (h : t = .dyadTopU0),
          (h.symm ▸ dyadTopU0_vetoV : Fin (dCard t)) =
          cast (congrArg (fun x => Fin (dCard x)) h.symm) (dyadTopU0_W 1) := by
        intro t h; subst h; rfl
      unfold dyadVetoV u0Tri dCast
      exact congrArg (Sigma.mk (dyadVetoCell k)) (haux _ (dyadKind_vetoCell p k))
    rw [hU, hV]
    constructor
    · rintro ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  have hqR : (q : ℝ) = (2 : ℝ) ^ k - (p : ℝ) := by
    dsimp [q, dyadQ]
    have hle : p ≤ 2 ^ k := le_of_lt hp_lt
    rw [Nat.cast_sub hle]; push_cast; rfl
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [hev]
  have h1 : (q : ℝ) / (2 : ℝ) ^ k = 1 - (p : ℝ) / (2 : ℝ) ^ k := by
    rw [hqR, sub_div, div_self (ne_of_gt h2pos)]
  linarith

/-! ### Part 6: Explicit scale-`2 ^ k` integral realization (`planarDyadicInt`) & `χ_f = 3` -/

/-- Decidable local edge invariant for `dProj` on every non-veto intra-tile edge. -/
private def dLocalProjOk (t : DyadTile) (a b : Fin 3 × Fin 3) : Bool :=
  if a.1 == b.1 then a.2 != b.2
  else
    let lo := if a.1 < b.1 then a else b
    let hi := if a.1 < b.1 then b else a
    if lo.1 == 0 && hi.1 == 1 then
      if t == .topShW1S2E2 then hi.2 == lo.2 + 1
      else if t == .topEndPin then (hi.2 == lo.2 + 2) || (lo.2 == 0 && hi.2 == 0)
      else hi.2 == lo.2 + 2
    else if lo.1 == 0 && hi.1 == 2 then
      hi.2 == lo.2 + 2
    else if lo.1 == 1 && hi.1 == 2 then
      if t == .topZcC then lo.2 == 2 && hi.2 == 1
      else if t == .topV2Zv then lo.2 == 1 && hi.2 == 2
      else false
    else false

private lemma dProj_local_ok_edges (t : DyadTile) :
    (dEdges t).all (fun e =>
      dIsVetoPair t e.1 e.2 || dLocalProjOk t (dProj t e.1) (dProj t e.2)) = true := by
  cases t <;> decide

private lemma dLocalProjOk_symm (t : DyadTile) (a b : Fin 3 × Fin 3) :
    dLocalProjOk t a b = dLocalProjOk t b a := by
  cases t <;> (revert a b; decide)

private lemma dIsVetoPair_symm (t : DyadTile) (u v : Fin (dCard t)) :
    dIsVetoPair t v u = dIsVetoPair t u v := by
  cases t <;> first | rfl | (revert u v; decide)

private lemma dProj_local_ok (t : DyadTile) (u v : Fin (dCard t))
    (hadj : (dGraph t).Adj u v) (hnv : dIsVetoPair t u v = false) :
    dLocalProjOk t (dProj t u) (dProj t v) = true := by
  have hmem : (u, v) ∈ dEdges t ∨ (v, u) ∈ dEdges t := by
    have hb := (dAdjBool_iff t u v).2 hadj
    unfold dAdjBool at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hb
    exact hb.2
  have hall := List.all_eq_true.1 (dProj_local_ok_edges t)
  rcases hmem with h | h
  · have hok := hall (u, v) h
    simp only [Bool.or_eq_true] at hok
    rcases hok with hv | hres
    · rw [hnv] at hv; cases hv
    · exact hres
  · have hok := hall (v, u) h
    have hnv' : dIsVetoPair t v u = false := by rw [dIsVetoPair_symm, hnv]
    simp only [Bool.or_eq_true] at hok
    rcases hok with hv | hres
    · rw [hnv'] at hv; cases hv
    · rwa [dLocalProjOk_symm]

/-- Standard prism, shifted prism, and `sel` triangle value assignments for sector `r : Fin 3`. -/
private def stdVal (r : Fin 3) (b : Bool) : Fin 3 := if b then r + 1 else r
private def shVal (r : Fin 3) (b : Bool) : Fin 3 := if b then r + 2 else r
private def selVal (inA inB : Bool) (r : Fin 3) : Fin 3 :=
  if inA then (match r with | 0 => 0 | 1 => 2 | 2 => 1)
  else if inB then (match r with | 0 => 1 | 1 => 2 | 2 => 0)
  else (match r with | 0 => 2 | 1 => 1 | 2 => 0)

private def coverSlotVal (s : ℕ) (top : Bool) (inA inB : Bool) (r : Fin 3) (slot : Fin 3) : Fin 3 :=
  if slot = 0 then r
  else if slot = 1 then
    if top then
      if s = 0 then stdVal r inA
      else if s = 1 then stdVal r inA
      else if s = 2 then stdVal r inA
      else stdVal r (inA || inB)
    else
      if s = 0 then stdVal r (if r == 1 then inA else inB)
      else if s = 1 then stdVal r inB
      else if s = 2 then selVal inA inB r
      else stdVal r (!(inA || inB))
  else
    stdVal r (inA || inB)

private def disjSlotVal (s : ℕ) (top : Bool) (inA inB : Bool) (r : Fin 3) (slot : Fin 3) : Fin 3 :=
  if slot = 0 then r
  else if slot = 1 then
    if top then
      if s = 0 then stdVal r inA
      else if s = 1 then stdVal r inA
      else if s = 2 then stdVal r (inA || inB)
      else stdVal r (inA || inB)
    else
      if s = 0 then stdVal r (if r == 0 then inA else inB)
      else if s = 1 then shVal r inB
      else if s = 2 then stdVal r (!(inA || inB))
      else r
  else
    stdVal r inA

private def stepSlotVal (p k : ℕ) (isLeft : Bool) (i s : ℕ) (top : Bool) (r : Fin 3) (t : Fin (2 ^ k)) (slot : Fin 3) : Fin 3 :=
  if slot = 0 then r
  else
    let q := dyadQ p k
    let ci := dyadicCount q k i
    let ci1 := dyadicCount q k (i + 1)
    if dyadicStepBit q k i = 0 then
      if s < 4 then
        let inA := decide (t.val < ci)
        let inB := decide (ci ≤ t.val ∧ t.val < ci1)
        if isLeft then coverSlotVal s top inA inB r slot else disjSlotVal s top inA inB r slot
      else if s = 4 then stdVal r (decide (t.val < ci1))
      else stdVal r (decide (ci1 ≤ t.val))
    else
      if s = 0 then stdVal r (decide (t.val < ci))
      else if s = 5 then stdVal r (decide (ci1 ≤ t.val))
      else
        let inA := decide (ci ≤ t.val)
        let inB := decide (ci1 ≤ t.val ∧ t.val < ci)
        if isLeft then disjSlotVal (s - 1) top inA inB r slot else coverSlotVal (s - 1) top inA inB r slot

/-- Cell-and-slot selection in `Fin 3` for trial `(r, t) : Fin 3 × Fin (2 ^ k)`. -/
private def cellSlotVal (p k : ℕ) (c : DyadCell k) (r : Fin 3) (t : Fin (2 ^ k)) (slot : Fin 3) : Fin 3 :=
  if slot = 0 then r
  else
    let col := c.1.val
    let top := c.2
    if col = 0 then stdVal r true
    else if col < 6 * k + 1 then
      let dist := 6 * k - col
      stepSlotVal p k true (dist / 6) (dist % 6) top r t slot
    else if col = 6 * k + 1 then stdVal r (decide (dyadQ p k ≤ t.val))
    else if col < 12 * k + 2 then
      let dist := col - (6 * k + 2)
      stepSlotVal p k false (dist / 6) (dist % 6) top r t slot
    else if col = 12 * k + 2 then stdVal r true
    else r

/-- The explicit independent set `I(r, t)` of `planarDyadicGraph p k` for `(r, t) : Fin 3 × Fin (2 ^ k)`. -/
private def dyadTrialSet (p k : ℕ) (r : Fin 3) (t : Fin (2 ^ k)) : Finset (DyadVert p k) :=
  univ.filter fun x =>
    let pr := dProj (dyadKind p k x.1) x.2
    cellSlotVal p k x.1 r t pr.1 = pr.2

/-- Key cardinality helper: if `A, B ⊆ Fin n` have equal cardinality, then a sector-switching
standard prism (`r = r0 → inA`, `r ≠ r0 → inB`) hits every `idx : Fin 3` exactly `n` times! -/
private lemma switch_prism_cov {n : ℕ} (r0 : Fin 3) (inA inB : Fin n → Bool)
    (heq : (univ.filter fun t : Fin n => inA t = true).card = (univ.filter fun t : Fin n => inB t = true).card)
    (idx : Fin 3) :
    (univ.filter fun rt : Fin 3 × Fin n => stdVal rt.1 (if rt.1 == r0 then inA rt.2 else inB rt.2) = idx).card = n := by
  have hsplit : ∀ (P : Fin 3 → Fin n → Prop) [DecidablePred (fun rt : Fin 3 × Fin n => P rt.1 rt.2)]
      [∀ r, DecidablePred (P r)],
      (univ.filter fun rt : Fin 3 × Fin n => P rt.1 rt.2).card =
      ∑ r : Fin 3, (univ.filter fun t : Fin n => P r t).card := by
    intro P _ _
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_filter]
  have hcomp : ∀ (f : Fin n → Bool),
      (univ.filter fun t : Fin n => f t = false).card + (univ.filter fun t : Fin n => f t = true).card = n := by
    intro f
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ t : Fin n, ((if f t = false then 1 else 0) + (if f t = true then 1 else 0))
        = ∑ _t : Fin n, 1 := Finset.sum_congr rfl fun t _ => by cases f t <;> simp
      _ = n := by simp
  rw [hsplit (fun r t => stdVal r (if r == r0 then inA t else inB t) = idx)]
  have hcA := hcomp inA; have hcB := hcomp inB
  have h012 : ∀ (g : Fin 3 → ℕ), ∑ r : Fin 3, g r = g 0 + g 1 + g 2 := fun g => by
    rw [Fin.sum_univ_three]
  rw [h012]
  have h1 : ∀ (f : Fin n → Bool) (r idx : Fin 3),
      (univ.filter fun t : Fin n => stdVal r (f t) = idx).card =
      if idx = r + 1 then (univ.filter fun t => f t = true).card
      else if idx = r then (univ.filter fun t => f t = false).card else 0 := by
    intro f r idx
    split_ifs with h1 h2
    · subst h1; congr 1; ext t; cases f t <;> simp [stdVal, fin3_ne_add1 r]
    · subst h2; congr 1; ext t; cases f t <;> simp [stdVal, (fin3_ne_add1 idx).symm]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; cases f t <;> simp [stdVal, Ne.symm h1, Ne.symm h2]
  fin_cases r0 <;> fin_cases idx <;> simp [h1] <;> omega

/-- Bijection coverage helper: if `g t : Fin 3 → Fin 3` is bijective for every `t : Fin n`,
then `#{ (r, t) | g t r = idx } = n`! -/
private lemma bij_cov {n : ℕ} (g : Fin n → Fin 3 → Fin 3)
    (hbij : ∀ t : Fin n, ∀ idx : Fin 3, (univ.filter fun r : Fin 3 => g t r = idx).card = 1)
    (idx : Fin 3) :
    (univ.filter fun rt : Fin 3 × Fin n => g rt.2 rt.1 = idx).card = n := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc ∑ t : Fin n, ∑ r : Fin 3, (if g t r = idx then 1 else 0)
      = ∑ t : Fin n, (univ.filter fun r : Fin 3 => g t r = idx).card :=
        Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
    _ = ∑ _t : Fin n, 1 := Finset.sum_congr rfl fun t _ => hbij t idx
    _ = n := by simp

private lemma stdVal_ne_add2 (r : Fin 3) (b : Bool) : stdVal r b ≠ r + 2 := by
  revert r b; decide

private lemma shVal_ne_add1 (r : Fin 3) (b : Bool) : shVal r b ≠ r + 1 := by
  revert r b; decide

private lemma endPin_ne_zero (r : Fin 3) : ¬ (r = 0 ∧ stdVal r true = 0) := by
  revert r; decide

private lemma stdVal_ne_21 (r : Fin 3) (b : Bool) : ¬ (stdVal r b = 2 ∧ stdVal r b = 1) := by
  revert r b; decide

private lemma stdVal_ne_12 (r : Fin 3) (b : Bool) : ¬ (stdVal r b = 1 ∧ stdVal r b = 2) := by
  revert r b; decide

private lemma stdVal_neg1_ne (r : Fin 3) (b : Bool) : ¬ (stdVal r b = 1 ∧ stdVal r (!b) = 1) := by
  revert r b; decide

private lemma stdVal_covOut_ne (r : Fin 3) (b : Bool) : ¬ (stdVal r b = 0 ∧ stdVal r b = 1) := by
  revert r b; decide

private lemma fin3_ne_add2' (a : Fin 3) : a ≠ a + 2 := by
  revert a; decide

private def dPWProj : DyadTile → Fin 3 × Fin 3
  | .topW2E0 => (1, 2) | .topW1S0 => (1, 1) | .topW1E0 => (1, 1) | .topSel => (1, 1)
  | .topW0S1 => (1, 0) | .topEndPin => (1, 1) | .topW0E2 => (1, 0) | .topShW1S2E2 => (1, 1)
  | .topW1S1E1 => (1, 1) | .topW0S0E1 => (1, 0) | .topW1E1 => (1, 1) | .dyadTopU0 => (1, 1)
  | .topZcC => (1, 0) | _ => (0, 0)

private def dPEProj : DyadTile → Fin 3 × Fin 3
  | .topW2E0 => (1, 0) | .topS2E0 => (1, 0) | .topW1E0 => (1, 0) | .topSel => (1, 2)
  | .topW0E2 => (1, 2) | .topS0E2 => (1, 2) | .topShW1S2E2 => (1, 2) | .topW1S1E1 => (1, 1)
  | .topW0S0E1 => (1, 1) | .topW1E1 => (1, 1) | .dyadTopU0 => (1, 1) | .topZcC => (2, 1)
  | .topV2Zv => (2, 0) | _ => (0, 0)

private def dPSProj : DyadTile → Fin 3 × Fin 3
  | .topS2E0 => (1, 2) | .topW1S0 => (1, 0) | .topSel => (1, 0) | .topW0S1 => (1, 1)
  | .topS0E2 => (1, 0) | .topShW1S2E2 => (1, 2) | .topW1S1E1 => (1, 1) | .topW0S0E1 => (1, 0)
  | .topZcC => (2, 1) | .topV2Zv => (1, 1) | _ => (0, 0)

private lemma dPW_proj_eq (t : DyadTile) (v : Fin (dCard t)) (hv : dPW? t = some v) :
    dProj t v = dPWProj t := by
  cases t <;> simp [dPW?] at hv <;> cases hv <;> decide

private lemma dPE_proj_eq (t : DyadTile) (v : Fin (dCard t)) (hv : dPE? t = some v) :
    dProj t v = dPEProj t := by
  cases t <;> simp [dPE?] at hv <;> cases hv <;> decide

private lemma dPS_proj_eq (t : DyadTile) (v : Fin (dCard t)) (hv : dPS? t = some v) :
    dProj t v = dPSProj t := by
  cases t <;> simp [dPS?] at hv <;> cases hv <;> decide

private lemma dPW_slot_ne0 (t : DyadTile) (v : Fin (dCard t)) (hv : dPW? t = some v) :
    (dProj t v).1 ≠ 0 := by
  rw [dPW_proj_eq t v hv]; cases t <;> simp [dPW?, dPWProj] at hv ⊢

private lemma dPE_slot_ne0 (t : DyadTile) (v : Fin (dCard t)) (hv : dPE? t = some v) :
    (dProj t v).1 ≠ 0 := by
  rw [dPE_proj_eq t v hv]; cases t <;> simp [dPE?, dPEProj] at hv ⊢

private lemma dPS_slot_ne0 (t : DyadTile) (v : Fin (dCard t)) (hv : dPS? t = some v) :
    (dProj t v).1 ≠ 0 := by
  rw [dPS_proj_eq t v hv]; cases t <;> simp [dPS?, dPSProj] at hv ⊢

private lemma coverH_disj (s : ℕ) (hs : s < 3) (top : Bool) (inA inB : Bool) (r : Fin 3)
    (hdisj : !(inA && inB) = true)
    (v1 : Fin (dCard (coverTile s top))) (v2 : Fin (dCard (coverTile (s + 1) top)))
    (h1 : dPE? (coverTile s top) = some v1) (h2 : dPW? (coverTile (s + 1) top) = some v2) :
    ¬ (coverSlotVal s top inA inB r (dProj _ v1).1 = (dProj _ v1).2 ∧
       coverSlotVal (s + 1) top inA inB r (dProj _ v2).1 = (dProj _ v2).2) := by
  rintro ⟨ha1, hb1⟩
  rw [dPE_proj_eq _ _ h1] at ha1; rw [dPW_proj_eq _ _ h2] at hb1
  interval_cases s <;> cases top <;> simp [coverTile, dPE?, dPW?, dPEProj, dPWProj] at h1 h2 ha1 hb1 <;>
    (revert inA inB hdisj r ha1 hb1; decide)

private lemma disjH_disj (s : ℕ) (hs : s < 3) (top : Bool) (inA inB : Bool) (r : Fin 3)
    (hdisj : !(inA && inB) = true)
    (v1 : Fin (dCard (disjTile s top))) (v2 : Fin (dCard (disjTile (s + 1) top)))
    (h1 : dPE? (disjTile s top) = some v1) (h2 : dPW? (disjTile (s + 1) top) = some v2) :
    ¬ (disjSlotVal s top inA inB r (dProj _ v1).1 = (dProj _ v1).2 ∧
       disjSlotVal (s + 1) top inA inB r (dProj _ v2).1 = (dProj _ v2).2) := by
  rintro ⟨ha1, hb1⟩
  rw [dPE_proj_eq _ _ h1] at ha1; rw [dPW_proj_eq _ _ h2] at hb1
  interval_cases s <;> cases top <;> simp [disjTile, dPE?, dPW?, dPEProj, dPWProj] at h1 h2 ha1 hb1 <;>
    (revert inA inB hdisj r ha1 hb1; decide)

private lemma coverV_disj (s : ℕ) (hs : s < 4) (inA inB : Bool) (r : Fin 3)
    (hdisj : !(inA && inB) = true)
    (vB : Fin (dCard (coverTile s false))) (vT : Fin (dCard (coverTile s true)))
    (h1 : dPS? (coverTile s false) = some vB) (h2 : dPS? (coverTile s true) = some vT) :
    ¬ (coverSlotVal s false inA inB r (dProj _ vB).1 = (dProj _ vB).2 ∧
       coverSlotVal s true inA inB r (dProj _ vT).1 = (dProj _ vT).2) := by
  rintro ⟨ha1, hb1⟩
  rw [dPS_proj_eq _ _ h1] at ha1; rw [dPS_proj_eq _ _ h2] at hb1
  interval_cases s <;> simp [coverTile, dPS?, dPSProj] at h1 h2 ha1 hb1 <;>
    (revert inA inB hdisj r ha1 hb1; decide)

private lemma disjV_disj (s : ℕ) (hs : s < 4) (inA inB : Bool) (r : Fin 3)
    (hdisj : !(inA && inB) = true)
    (vB : Fin (dCard (disjTile s false))) (vT : Fin (dCard (disjTile s true)))
    (h1 : dPS? (disjTile s false) = some vB) (h2 : dPS? (disjTile s true) = some vT) :
    ¬ (disjSlotVal s false inA inB r (dProj _ vB).1 = (dProj _ vB).2 ∧
       disjSlotVal s true inA inB r (dProj _ vT).1 = (dProj _ vT).2) := by
  rintro ⟨ha1, hb1⟩
  rw [dPS_proj_eq _ _ h1] at ha1; rw [dPS_proj_eq _ _ h2] at hb1
  interval_cases s <;> simp [disjTile, dPS?, dPSProj] at h1 h2 ha1 hb1 <;>
    (revert inA inB hdisj r ha1 hb1; decide)

/-- Step-internal horizontal signal bridge soundness (top-level lemma so `s` is a free variable!). -/
private lemma stepAdj_disj (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k)
    (isLeft : Bool) (i s : ℕ) (hi : i < k) (hs : s < 5) (top : Bool) (r : Fin 3) (t : Fin (2 ^ k))
    (t1 t2 : DyadTile) (u1 : Fin (dCard t1)) (u2 : Fin (dCard t2))
    (ht1 : t1 = stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s top)
    (ht2 : t2 = stepTile isLeft (dyadicStepBit (dyadQ p k) k i) (s + 1) top)
    (hu1 : dPE? t1 = some u1) (hu2 : dPW? t2 = some u2)
    (ha1 : stepSlotVal p k isLeft i s top r t (dProj t1 u1).1 = (dProj t1 u1).2)
    (hb1 : stepSlotVal p k isLeft i (s + 1) top r t (dProj t2 u2).1 = (dProj t2 u2).2) : False := by
  have h2k_even : (2 ^ k) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  have hq_odd : (dyadQ p k) % 2 = 1 := by unfold dyadQ; omega
  have hq_lt : dyadQ p k < 2 ^ k := by unfold dyadQ; omega
  obtain ⟨_, _, hcle, hcstep⟩ := exact_dyadic_integral_counts k (dyadQ p k) hk hq_odd hq_lt
  have hci1 : dyadicCount (dyadQ p k) k (i + 1) =
      2 * dyadicCount (dyadQ p k) k i - dyadicStepBit (dyadQ p k) k i * 2 ^ k := rfl
  subst ht1; subst ht2
  have hs1_ne0 : (dProj _ u1).1 ≠ 0 := dPE_slot_ne0 _ u1 hu1
  have hs2_ne0 : (dProj _ u2).1 ≠ 0 := dPW_slot_ne0 _ u2 hu2
  have hbit01 : dyadicStepBit (dyadQ p k) k i = 0 ∨ dyadicStepBit (dyadQ p k) k i = 1 := by
    unfold dyadicStepBit; split_ifs <;> omega
  rcases hbit01 with hb0' | hb1'
  · have hci1_eq : dyadicCount (dyadQ p k) k (i + 1) = 2 * dyadicCount (dyadQ p k) k i := by
      rw [hci1, hb0']; simp
    by_cases hs3 : s < 3
    · have hdisj : !(decide (t.val < dyadicCount (dyadQ p k) k i) &&
          decide (dyadicCount (dyadQ p k) k i ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k (i + 1))) = true := by
        by_cases h : t.val < dyadicCount (dyadQ p k) k i <;> simp [h]
      have he1 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s top =
          if isLeft then coverTile s top else disjTile s top := by
        unfold stepTile; simp [hb0', show s < 4 by omega]
      have he2 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) (s + 1) top =
          if isLeft then coverTile (s + 1) top else disjTile (s + 1) top := by
        unfold stepTile; simp [hb0', show s + 1 < 4 by omega]
      have hcast : ∀ (a1 a2 : DyadTile) (ea1 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s top = a1)
          (ea2 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) (s + 1) top = a2),
          ∃ (v1 : Fin (dCard a1)) (v2 : Fin (dCard a2)),
            dPE? a1 = some v1 ∧ dPW? a2 = some v2 ∧
            stepSlotVal p k isLeft i s top r t (dProj a1 v1).1 = (dProj a1 v1).2 ∧
            stepSlotVal p k isLeft i (s + 1) top r t (dProj a2 v2).1 = (dProj a2 v2).2 := by
        intro a1 a2 ea1 ea2; subst ea1; subst ea2; exact ⟨u1, u2, hu1, hu2, ha1, hb1⟩
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at he1 he2
        obtain ⟨v1, v2, hv1, hv2, ha', hb'⟩ := hcast _ _ he1 he2
        have h1ne := dPE_slot_ne0 _ v1 hv1
        have h2ne := dPW_slot_ne0 _ v2 hv2
        unfold stepSlotVal at ha' hb'
        simp only [h1ne, h2ne, hb0', show s < 4 by omega, show s + 1 < 4 by omega,
          Bool.false_eq_true, ↓reduceIte] at ha' hb'
        exact disjH_disj s hs3 top _ _ r hdisj v1 v2 hv1 hv2 ⟨ha', hb'⟩
      · simp only [↓reduceIte] at he1 he2
        obtain ⟨v1, v2, hv1, hv2, ha', hb'⟩ := hcast _ _ he1 he2
        have h1ne := dPE_slot_ne0 _ v1 hv1
        have h2ne := dPW_slot_ne0 _ v2 hv2
        unfold stepSlotVal at ha' hb'
        simp only [h1ne, h2ne, hb0', show s < 4 by omega, show s + 1 < 4 by omega, ↓reduceIte] at ha' hb'
        exact coverH_disj s hs3 top _ _ r hdisj v1 v2 hv1 hv2 ⟨ha', hb'⟩
    · have hs34 : s = 3 ∨ s = 4 := by omega
      rcases hs34 with rfl | rfl
      · cases top
        · have hk2 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) 4 false = .topRail := by
            unfold stepTile; simp [hb0']
          have hbad : ∀ (a : DyadTile) (ha : a = .topRail) (u : Fin (dCard a)), dPW? a = some u → False := by
            intro a ha u hu; subst ha; cases hu
          exact hbad _ hk2 u2 hu2
        · have hor : (decide (t.val < dyadicCount (dyadQ p k) k i) ||
              decide (dyadicCount (dyadQ p k) k i ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k (i + 1))) =
              decide (t.val < dyadicCount (dyadQ p k) k (i + 1)) := by
            by_cases h1 : t.val < dyadicCount (dyadQ p k) k i
            · have : t.val < dyadicCount (dyadQ p k) k (i + 1) := by omega
              simp [h1, this]
            · simp [h1, show dyadicCount (dyadQ p k) k i ≤ t.val by omega]
          rw [dPE_proj_eq _ _ hu1] at ha1; rw [dPW_proj_eq _ _ hu2] at hb1
          cases isLeft
          · simp only [stepTile, disjTile, hb0', show 3 < 4 by omega, show ¬ (4 < 4) by omega,
              Bool.false_eq_true, ↓reduceIte, dPEProj, dPWProj] at ha1 hb1
            simp only [stepSlotVal, disjSlotVal, hb0', show 3 < 4 by omega, show ¬ (4 < 4) by omega,
              show (1 : Fin 3) ≠ 0 by decide, Bool.false_eq_true, ↓reduceIte, hor] at ha1 hb1
            exact stdVal_ne_21 r _ ⟨ha1, hb1⟩
          · simp only [stepTile, coverTile, hb0', show 3 < 4 by omega, show ¬ (4 < 4) by omega,
              ↓reduceIte, dPEProj, dPWProj] at ha1 hb1
            simp only [stepSlotVal, coverSlotVal, hb0', show 3 < 4 by omega, show ¬ (4 < 4) by omega,
              show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hor] at ha1 hb1
            exact stdVal_covOut_ne r _ ⟨ha1, hb1⟩
      · cases top
        · have hk1 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) 4 false = .topRail := by
            unfold stepTile; simp [hb0']
          have hbad : ∀ (a : DyadTile) (ha : a = .topRail) (u : Fin (dCard a)), dPE? a = some u → False := by
            intro a ha u hu; subst ha; cases hu
          exact hbad _ hk1 u1 hu1
        · rw [dPE_proj_eq _ _ hu1] at ha1; rw [dPW_proj_eq _ _ hu2] at hb1
          simp only [stepTile, hb0', show ¬ (4 < 4) by omega, show ¬ (5 < 4) by omega,
            ↓reduceIte, dPEProj, dPWProj] at ha1 hb1
          simp only [stepSlotVal, hb0', show ¬ (4 < 4) by omega, show ¬ (5 < 4) by omega,
            show (1 : Fin 3) ≠ 0 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at ha1 hb1
          have hneg_b : decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val) =
              !(decide (t.val < dyadicCount (dyadQ p k) k (i + 1))) := by
            by_cases h : t.val < dyadicCount (dyadQ p k) k (i + 1) <;> simp [h]; omega
          rw [hneg_b] at hb1
          exact stdVal_neg1_ne r _ ⟨ha1, hb1⟩
  · have hci_ge : 2 ^ k ≤ 2 * dyadicCount (dyadQ p k) k i := by
      have := hcstep i hi; rw [hb1', one_mul] at this; exact this
    have hci1_eq : dyadicCount (dyadQ p k) k (i + 1) = 2 * dyadicCount (dyadQ p k) k i - 2 ^ k := by
      rw [hci1, hb1', one_mul]
    have hci1_le_ci : dyadicCount (dyadQ p k) k (i + 1) ≤ dyadicCount (dyadQ p k) k i := by
      have := hcle i (by omega); omega
    by_cases hs0 : s = 0
    · subst hs0
      cases top
      · have hk1 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) 0 false = .topRail := by
          unfold stepTile; simp [hb1']
        have hbad : ∀ (a : DyadTile) (ha : a = .topRail) (u : Fin (dCard a)), dPE? a = some u → False := by
          intro a ha u hu; subst ha; cases hu
        exact hbad _ hk1 u1 hu1
      · have hneg_b : decide (dyadicCount (dyadQ p k) k i ≤ t.val) = !(decide (t.val < dyadicCount (dyadQ p k) k i)) := by
          by_cases h : t.val < dyadicCount (dyadQ p k) k i <;> simp [h]; omega
        rw [dPE_proj_eq _ _ hu1] at ha1; rw [dPW_proj_eq _ _ hu2] at hb1
        cases isLeft
        · simp only [stepTile, coverTile, hb1', show ¬ (1 = 0 ∨ 1 = 5) by decide,
            Bool.false_eq_true, ↓reduceIte, dPEProj, dPWProj] at ha1 hb1
          simp only [stepSlotVal, coverSlotVal, hb1', show (1 : Fin 3) ≠ 0 by decide,
            show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 5 by decide, Nat.sub_self,
            Bool.false_eq_true, ↓reduceIte, hneg_b] at ha1 hb1
          exact stdVal_neg1_ne r _ ⟨ha1, hb1⟩
        · simp only [stepTile, disjTile, hb1', show ¬ (1 = 0 ∨ 1 = 5) by decide,
            ↓reduceIte, dPEProj, dPWProj] at ha1 hb1
          simp only [stepSlotVal, disjSlotVal, hb1', show (1 : Fin 3) ≠ 0 by decide,
            show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 5 by decide, Nat.sub_self,
            ↓reduceIte, hneg_b] at ha1 hb1
          exact stdVal_neg1_ne r _ ⟨ha1, hb1⟩
    · by_cases hs4 : s < 4
      · have hdisj : !(decide (dyadicCount (dyadQ p k) k i ≤ t.val) &&
            decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k i)) = true := by
          by_cases h : dyadicCount (dyadQ p k) k i ≤ t.val <;> simp [h]
        have hsm1 : s - 1 < 3 := by omega
        have hs_sub : s + 1 - 1 = s - 1 + 1 := by omega
        have he1 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s top =
            if isLeft then disjTile (s - 1) top else coverTile (s - 1) top := by
          unfold stepTile; simp [hb1', show ¬ (s = 0 ∨ s = 5) by omega]
        have he2 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) (s + 1) top =
            if isLeft then disjTile (s - 1 + 1) top else coverTile (s - 1 + 1) top := by
          have hne5 : s + 1 ≠ 5 := by omega
          unfold stepTile; simp [hb1', hne5, hs_sub]
        have hcast : ∀ (a1 a2 : DyadTile) (ea1 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s top = a1)
            (ea2 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) (s + 1) top = a2),
            ∃ (v1 : Fin (dCard a1)) (v2 : Fin (dCard a2)),
              dPE? a1 = some v1 ∧ dPW? a2 = some v2 ∧
              stepSlotVal p k isLeft i s top r t (dProj a1 v1).1 = (dProj a1 v1).2 ∧
              stepSlotVal p k isLeft i (s + 1) top r t (dProj a2 v2).1 = (dProj a2 v2).2 := by
          intro a1 a2 ea1 ea2; subst ea1; subst ea2; exact ⟨u1, u2, hu1, hu2, ha1, hb1⟩
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at he1 he2
          obtain ⟨v1, v2, hv1, hv2, ha', hb'⟩ := hcast _ _ he1 he2
          have h1ne := dPE_slot_ne0 _ v1 hv1
          have h2ne := dPW_slot_ne0 _ v2 hv2
          unfold stepSlotVal at ha' hb'
          simp only [h1ne, h2ne, hb1', hs0, show s ≠ 5 by omega, show s + 1 ≠ 0 by omega,
            show s + 1 ≠ 5 by omega, hs_sub, Bool.false_eq_true, ↓reduceIte] at ha' hb'
          exact coverH_disj (s - 1) hsm1 top _ _ r hdisj v1 v2 hv1 hv2 ⟨ha', hb'⟩
        · simp only [↓reduceIte] at he1 he2
          obtain ⟨v1, v2, hv1, hv2, ha', hb'⟩ := hcast _ _ he1 he2
          have h1ne := dPE_slot_ne0 _ v1 hv1
          have h2ne := dPW_slot_ne0 _ v2 hv2
          unfold stepSlotVal at ha' hb'
          simp only [h1ne, h2ne, hb1', hs0, show s ≠ 5 by omega, show s + 1 ≠ 0 by omega,
            show s + 1 ≠ 5 by omega, hs_sub, ↓reduceIte] at ha' hb'
          exact disjH_disj (s - 1) hsm1 top _ _ r hdisj v1 v2 hv1 hv2 ⟨ha', hb'⟩
      · have hs4eq : s = 4 := by omega
        subst hs4eq
        cases top
        · have hk2 : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) 5 false = .topRail := by
            unfold stepTile; simp [hb1']
          have hbad : ∀ (a : DyadTile) (ha : a = .topRail) (u : Fin (dCard a)), dPW? a = some u → False := by
            intro a ha u hu; subst ha; cases hu
          exact hbad _ hk2 u2 hu2
        · have hor : (decide (dyadicCount (dyadQ p k) k i ≤ t.val) ||
              decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k i)) =
              decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val) := by
            by_cases h1 : dyadicCount (dyadQ p k) k i ≤ t.val
            · have : dyadicCount (dyadQ p k) k (i + 1) ≤ t.val := by omega
              simp [h1, this]
            · simp [h1, show t.val < dyadicCount (dyadQ p k) k i by omega]
          rw [dPE_proj_eq _ _ hu1] at ha1; rw [dPW_proj_eq _ _ hu2] at hb1
          cases isLeft
          · simp only [stepTile, coverTile, hb1', show ¬ (4 = 0 ∨ 4 = 5) by decide,
              Bool.false_eq_true, ↓reduceIte, dPEProj, dPWProj] at ha1 hb1
            simp only [stepSlotVal, coverSlotVal, hb1',
              show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 0 by decide,
              Bool.false_eq_true, ↓reduceIte, hor] at ha1 hb1
            exact stdVal_covOut_ne r _ ⟨ha1, hb1⟩
          · simp only [stepTile, disjTile, hb1', show ¬ (4 = 0 ∨ 4 = 5) by decide,
              ↓reduceIte, dPEProj, dPWProj] at ha1 hb1
            simp only [stepSlotVal, disjSlotVal, hb1',
              show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 0 by decide,
              ↓reduceIte, hor] at ha1 hb1
            exact stdVal_ne_21 r _ ⟨ha1, hb1⟩

/-- Step-internal vertical signal bridge soundness (top-level lemma!). -/
private lemma stepVert_disj (p k : ℕ) (isLeft : Bool) (i s : ℕ) (hs : s < 6) (r : Fin 3) (t : Fin (2 ^ k))
    (tB tT : DyadTile) (uB : Fin (dCard tB)) (uT : Fin (dCard tT))
    (htB : tB = stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s false)
    (htT : tT = stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s true)
    (huB : dPS? tB = some uB) (huT : dPS? tT = some uT)
    (ha1 : stepSlotVal p k isLeft i s false r t (dProj tB uB).1 = (dProj tB uB).2)
    (hb1 : stepSlotVal p k isLeft i s true r t (dProj tT uT).1 = (dProj tT uT).2) : False := by
  subst htB; subst htT
  have hbit01 : dyadicStepBit (dyadQ p k) k i = 0 ∨ dyadicStepBit (dyadQ p k) k i = 1 := by
    unfold dyadicStepBit; split_ifs <;> omega
  have hcast : ∀ (aB aT : DyadTile) (eaB : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s false = aB)
      (eaT : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s true = aT),
      ∃ (vB : Fin (dCard aB)) (vT : Fin (dCard aT)),
        dPS? aB = some vB ∧ dPS? aT = some vT ∧
        stepSlotVal p k isLeft i s false r t (dProj aB vB).1 = (dProj aB vB).2 ∧
        stepSlotVal p k isLeft i s true r t (dProj aT vT).1 = (dProj aT vT).2 := by
    intro aB aT eaB eaT; subst eaB; subst eaT; exact ⟨uB, uT, huB, huT, ha1, hb1⟩
  rcases hbit01 with hb0' | hb1'
  · by_cases hs4 : s < 4
    · have hdisj : !(decide (t.val < dyadicCount (dyadQ p k) k i) &&
          decide (dyadicCount (dyadQ p k) k i ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k (i + 1))) = true := by
        by_cases h : t.val < dyadicCount (dyadQ p k) k i <;> simp [h]
      have heB : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s false =
          if isLeft then coverTile s false else disjTile s false := by
        unfold stepTile; simp [hb0', hs4]
      have heT : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s true =
          if isLeft then coverTile s true else disjTile s true := by
        unfold stepTile; simp [hb0', hs4]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at heB heT
        obtain ⟨vB, vT, hvB, hvT, ha', hb'⟩ := hcast _ _ heB heT
        have h1ne := dPS_slot_ne0 _ vB hvB; have h2ne := dPS_slot_ne0 _ vT hvT
        unfold stepSlotVal at ha' hb'
        simp only [h1ne, h2ne, hb0', hs4, Bool.false_eq_true, ↓reduceIte] at ha' hb'
        exact disjV_disj s hs4 _ _ r hdisj vB vT hvB hvT ⟨ha', hb'⟩
      · simp only [↓reduceIte] at heB heT
        obtain ⟨vB, vT, hvB, hvT, ha', hb'⟩ := hcast _ _ heB heT
        have h1ne := dPS_slot_ne0 _ vB hvB; have h2ne := dPS_slot_ne0 _ vT hvT
        unfold stepSlotVal at ha' hb'
        simp only [h1ne, h2ne, hb0', hs4, ↓reduceIte] at ha' hb'
        exact coverV_disj s hs4 _ _ r hdisj vB vT hvB hvT ⟨ha', hb'⟩
    · have hkB : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s false = .topRail := by
        unfold stepTile; simp [hb0', hs4]
      have hbad : ∀ (a : DyadTile) (ha : a = .topRail) (u : Fin (dCard a)), dPS? a = some u → False := by
        intro a ha u hu; subst ha; cases hu
      exact hbad _ hkB uB huB
  · by_cases hs05 : s = 0 ∨ s = 5
    · have hkB : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s false = .topRail := by
        unfold stepTile; simp [hb1', hs05]
      have hbad : ∀ (a : DyadTile) (ha : a = .topRail) (u : Fin (dCard a)), dPS? a = some u → False := by
        intro a ha u hu; subst ha; cases hu
      exact hbad _ hkB uB huB
    · have hs0 : s ≠ 0 := fun h => hs05 (Or.inl h)
      have hs5' : s ≠ 5 := fun h => hs05 (Or.inr h)
      have hsm1 : s - 1 < 4 := by omega
      have hdisj : !(decide (dyadicCount (dyadQ p k) k i ≤ t.val) &&
          decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k i)) = true := by
        by_cases h : dyadicCount (dyadQ p k) k i ≤ t.val <;> simp [h]
      have heB : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s false =
          if isLeft then disjTile (s - 1) false else coverTile (s - 1) false := by
        unfold stepTile; simp [hb1', hs05]
      have heT : stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s true =
          if isLeft then disjTile (s - 1) true else coverTile (s - 1) true := by
        unfold stepTile; simp [hb1', hs05]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at heB heT
        obtain ⟨vB, vT, hvB, hvT, ha', hb'⟩ := hcast _ _ heB heT
        have h1ne := dPS_slot_ne0 _ vB hvB; have h2ne := dPS_slot_ne0 _ vT hvT
        unfold stepSlotVal at ha' hb'
        simp only [h1ne, h2ne, hb1', hs0, hs5', Bool.false_eq_true, ↓reduceIte] at ha' hb'
        exact coverV_disj (s - 1) hsm1 _ _ r hdisj vB vT hvB hvT ⟨ha', hb'⟩
      · simp only [↓reduceIte] at heB heT
        obtain ⟨vB, vT, hvB, hvT, ha', hb'⟩ := hcast _ _ heB heT
        have h1ne := dPS_slot_ne0 _ vB hvB; have h2ne := dPS_slot_ne0 _ vT hvT
        unfold stepSlotVal at ha' hb'
        simp only [h1ne, h2ne, hb1', hs0, hs5', ↓reduceIte] at ha' hb'
        exact disjV_disj (s - 1) hsm1 _ _ r hdisj vB vT hvB hvT ⟨ha', hb'⟩

/-- Unified step-adjacent horizontal signal flow check `(c1 → c2)`. -/
private lemma dyadHFlow_disj (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k)
    (r : Fin 3) (t : Fin (2 ^ k)) (isLeft : Bool) (c1 c2 : DyadCell k)
    (v1 : Fin (dCard (dyadKind p k c1))) (v2 : Fin (dCard (dyadKind p k c2)))
    (htop' : c1.2 = c2.2)
    (hp1 : dPE? (dyadKind p k c1) = some v1) (hp2 : dPW? (dyadKind p k c2) = some v2)
    (hv1 : cellSlotVal p k c1 r t (dProj _ v1).1 = (dProj _ v1).2)
    (hv2 : cellSlotVal p k c2 r t (dProj _ v2).1 = (dProj _ v2).2)
    (hpos : if isLeft then (c2.1.val + 1 = c1.1.val ∧ c1.1.val < 6 * k + 1)
            else (c1.1.val + 1 = c2.1.val ∧ 6 * k + 1 < c1.1.val ∧ c2.1.val < 12 * k + 3)) : False := by
  let q := dyadQ p k
  have h2k_even : (2 ^ k) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  have hq_odd : q % 2 = 1 := by dsimp [q, dyadQ]; omega
  have hq_lt : q < 2 ^ k := by dsimp [q, dyadQ]; omega
  obtain ⟨_, hck, _, _⟩ := exact_dyadic_integral_counts k q hk hq_odd hq_lt
  let d1 : ℕ := if isLeft then 6 * k - c1.1.val else c1.1.val - (6 * k + 2)
  have hd1_lt : d1 < 6 * k := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpos; dsimp [d1]; omega
    · simp only [↓reduceIte] at hpos; dsimp [d1]; omega
  let i := d1 / 6
  let s := d1 % 6
  have hi : i < k := by omega
  have hs : s < 6 := Nat.mod_lt _ (by omega)
  have hk1 : dyadKind p k c1 = stepTile isLeft (dyadicStepBit (dyadQ p k) k i) s c1.2 := by
    unfold dyadKind; dsimp [i, s, d1]
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      have : c1.1.val ≠ 0 ∧ ¬ (c1.1.val < 6 * k + 1) ∧ c1.1.val ≠ 6 * k + 1 ∧ c1.1.val < 12 * k + 2 := by omega
      simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
    · simp only [↓reduceIte] at hpos ⊢
      have : c1.1.val ≠ 0 := by omega
      simp [this, hpos.2]
  have hv1_eq : ∀ sl, cellSlotVal p k c1 r t sl = stepSlotVal p k isLeft i s c1.2 r t sl := by
    intro sl; unfold cellSlotVal; dsimp [i, s, d1]
    by_cases hsl : sl = 0
    · subst hsl; rfl
    · simp only [hsl, ↓reduceIte]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢
        have : c1.1.val ≠ 0 ∧ ¬ (c1.1.val < 6 * k + 1) ∧ c1.1.val ≠ 6 * k + 1 ∧ c1.1.val < 12 * k + 2 := by omega
        simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
      · simp only [↓reduceIte] at hpos ⊢
        have : c1.1.val ≠ 0 := by omega
        simp [this, hpos.2]
  by_cases hs5 : s < 5
  · have hk2 : dyadKind p k c2 = stepTile isLeft (dyadicStepBit (dyadQ p k) k i) (s + 1) c1.2 := by
      unfold dyadKind; rw [← htop']; dsimp [i, s, d1] at hs5 ⊢
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpos hs5 ⊢
        have : c2.1.val ≠ 0 ∧ ¬ (c2.1.val < 6 * k + 1) ∧ c2.1.val ≠ 6 * k + 1 ∧ c2.1.val < 12 * k + 2 ∧
              (c2.1.val - (6 * k + 2)) / 6 = (c1.1.val - (6 * k + 2)) / 6 ∧
              (c2.1.val - (6 * k + 2)) % 6 = (c1.1.val - (6 * k + 2)) % 6 + 1 := by omega
        simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
      · simp only [↓reduceIte] at hpos hs5 ⊢
        have : c2.1.val ≠ 0 ∧ c2.1.val < 6 * k + 1 ∧
              (6 * k - c2.1.val) / 6 = (6 * k - c1.1.val) / 6 ∧
              (6 * k - c2.1.val) % 6 = (6 * k - c1.1.val) % 6 + 1 := by omega
        simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
    have hv2_eq : ∀ sl, cellSlotVal p k c2 r t sl = stepSlotVal p k isLeft i (s + 1) c1.2 r t sl := by
      intro sl; unfold cellSlotVal; rw [← htop']; dsimp [i, s, d1] at hs5 ⊢
      by_cases hsl : sl = 0
      · subst hsl; rfl
      · simp only [hsl, ↓reduceIte]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpos hs5 ⊢
          have : c2.1.val ≠ 0 ∧ ¬ (c2.1.val < 6 * k + 1) ∧ c2.1.val ≠ 6 * k + 1 ∧ c2.1.val < 12 * k + 2 ∧
                (c2.1.val - (6 * k + 2)) / 6 = (c1.1.val - (6 * k + 2)) / 6 ∧
                (c2.1.val - (6 * k + 2)) % 6 = (c1.1.val - (6 * k + 2)) % 6 + 1 := by omega
          simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
        · simp only [↓reduceIte] at hpos hs5 ⊢
          have : c2.1.val ≠ 0 ∧ c2.1.val < 6 * k + 1 ∧
                (6 * k - c2.1.val) / 6 = (6 * k - c1.1.val) / 6 ∧
                (6 * k - c2.1.val) % 6 = (6 * k - c1.1.val) % 6 + 1 := by omega
          simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
    rw [hv1_eq] at hv1; rw [hv2_eq] at hv2
    exact stepAdj_disj p k hk hp_odd hp_lt isLeft i s hi hs5 c1.2 r t _ _ v1 v2 hk1 hk2 hp1 hp2 hv1 hv2
  · have hs5eq : s = 5 := by omega
    cases htopc : c1.2
    · have : dyadKind p k c1 = .topRail := by
        rw [hk1, hs5eq, htopc]; unfold stepTile
        by_cases hb0 : dyadicStepBit (dyadQ p k) k i = 0 <;> simp [hb0]
      have hgen : ∀ (t : DyadTile) (ht : t = .topRail) (u : Fin (dCard t)), dPE? t = some u → False := fun t ht u hu => by
        subst ht; cases hu
      exact hgen _ this v1 hp1
    · have hk1' : dyadKind p k c1 = .topW1E1 := by
        rw [hk1, hs5eq, htopc]; unfold stepTile
        by_cases hb0 : dyadicStepBit (dyadQ p k) k i = 0 <;> simp [hb0]
      have hv1_val : stepSlotVal p k isLeft i 5 true r t 1 = stdVal r (decide (dyadicCount q k (i + 1) ≤ t.val)) := by
        unfold stepSlotVal
        by_cases hb0 : dyadicStepBit (dyadQ p k) k i = 0 <;> simp [hb0, q]
      have hv1_1 : stdVal r (decide (dyadicCount q k (i + 1) ≤ t.val)) = 1 := by
        have hpr1 : dProj (dyadKind p k c1) v1 = (1, 1) := by
          rw [dPE_proj_eq _ _ hp1, hk1']; rfl
        rw [hpr1] at hv1; rw [hv1_eq, htopc, hs5eq, hv1_val] at hv1; exact hv1
      have hv2_1 : stdVal r (decide (t.val < dyadicCount q k (i + 1))) = 1 := by
        by_cases hi1 : i + 1 < k
        · have hk2' : dyadKind p k c2 = stepTile isLeft (dyadicStepBit (dyadQ p k) k (i + 1)) 0 true := by
            unfold dyadKind; rw [← htop', htopc]; dsimp [i, s, d1] at hs5eq hi1 ⊢
            cases isLeft
            · simp only [Bool.false_eq_true, ↓reduceIte] at hpos hs5eq hi1 ⊢
              have : c2.1.val ≠ 0 ∧ ¬ (c2.1.val < 6 * k + 1) ∧ c2.1.val ≠ 6 * k + 1 ∧ c2.1.val < 12 * k + 2 ∧
                    (c2.1.val - (6 * k + 2)) / 6 = (c1.1.val - (6 * k + 2)) / 6 + 1 ∧
                    (c2.1.val - (6 * k + 2)) % 6 = 0 := by omega
              simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
            · simp only [↓reduceIte] at hpos hs5eq hi1 ⊢
              have : c2.1.val ≠ 0 ∧ c2.1.val < 6 * k + 1 ∧
                    (6 * k - c2.1.val) / 6 = (6 * k - c1.1.val) / 6 + 1 ∧
                    (6 * k - c2.1.val) % 6 = 0 := by omega
              simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
          have hk2_t : dyadKind p k c2 = .topW1S1E1 ∨ dyadKind p k c2 = .topW1E1 := by
            rw [hk2']; unfold stepTile
            by_cases hb0 : dyadicStepBit (dyadQ p k) k (i + 1) = 0 <;> cases isLeft <;> simp [hb0, coverTile, disjTile]
          have hpr2 : dProj (dyadKind p k c2) v2 = (1, 1) := by
            rw [dPW_proj_eq _ _ hp2]; rcases hk2_t with h | h <;> (rw [h]; rfl)
          have hval2 : cellSlotVal p k c2 r t 1 = stdVal r (decide (t.val < dyadicCount q k (i + 1))) := by
            unfold cellSlotVal; rw [← htop', htopc]
            simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
            dsimp [i, s, d1] at hs5eq hi1 ⊢
            cases isLeft
            · simp only [Bool.false_eq_true, ↓reduceIte] at hpos hs5eq hi1 ⊢
              have : c2.1.val ≠ 0 ∧ ¬ (c2.1.val < 6 * k + 1) ∧ c2.1.val ≠ 6 * k + 1 ∧ c2.1.val < 12 * k + 2 ∧
                    (c2.1.val - (6 * k + 2)) / 6 = (c1.1.val - (6 * k + 2)) / 6 + 1 ∧
                    (c2.1.val - (6 * k + 2)) % 6 = 0 := by omega
              simp only [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2, ↓reduceIte]
              unfold stepSlotVal
              by_cases hb0 : dyadicStepBit (dyadQ p k) k ((c1.1.val - (6 * k + 2)) / 6 + 1) = 0 <;>
                simp [hb0, disjSlotVal, q]
            · simp only [↓reduceIte] at hpos hs5eq hi1 ⊢
              have : c2.1.val ≠ 0 ∧ c2.1.val < 6 * k + 1 ∧
                    (6 * k - c2.1.val) / 6 = (6 * k - c1.1.val) / 6 + 1 ∧
                    (6 * k - c2.1.val) % 6 = 0 := by omega
              simp only [this.1, this.2.1, this.2.2.1, this.2.2.2, ↓reduceIte]
              unfold stepSlotVal
              by_cases hb0 : dyadicStepBit (dyadQ p k) k ((6 * k - c1.1.val) / 6 + 1) = 0 <;>
                simp [hb0, coverSlotVal, q]
          rw [hpr2, hval2] at hv2; exact hv2
        · have hi1eq : i + 1 = k := by omega
          have hlt_t : decide (t.val < dyadicCount q k (i + 1)) = true := by
            rw [hi1eq, hck]; exact decide_eq_true t.isLt
          rw [hlt_t]
          cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpos
            have hc2eq : c2.1.val = 12 * k + 2 := by dsimp [i, s, d1] at hs5eq hi1eq; omega
            have hk2' : dyadKind p k c2 = .topW1E1 := by
              unfold dyadKind; rw [← htop', htopc, hc2eq]
              have : ¬ (12 * k + 2 < 6 * k + 1) ∧ 12 * k + 2 ≠ 6 * k + 1 := by omega
              simp [this.1, this.2]
            have hpr2 : dProj (dyadKind p k c2) v2 = (1, 1) := by rw [dPW_proj_eq _ _ hp2, hk2']; rfl
            have hval2 : cellSlotVal p k c2 r t 1 = stdVal r true := by
              unfold cellSlotVal; rw [hc2eq]
              have : ¬ (12 * k + 2 < 6 * k + 1) ∧ 12 * k + 2 ≠ 6 * k + 1 := by omega
              simp [this.1, this.2]
            rw [hpr2, hval2] at hv2; exact hv2
          · simp only [↓reduceIte] at hpos
            have hc2eq : c2.1.val = 0 := by dsimp [i, s, d1] at hs5eq hi1eq; omega
            have hk2' : dyadKind p k c2 = .topEndPin := by
              unfold dyadKind; rw [← htop', htopc, hc2eq]; simp
            have hpr2 : dProj (dyadKind p k c2) v2 = (1, 1) := by rw [dPW_proj_eq _ _ hp2, hk2']; rfl
            have hval2 : cellSlotVal p k c2 r t 1 = stdVal r true := by
              unfold cellSlotVal; rw [hc2eq]; simp
            rw [hpr2, hval2] at hv2; exact hv2
      have hneg_b : decide (dyadicCount q k (i + 1) ≤ t.val) = !(decide (t.val < dyadicCount q k (i + 1))) := by
        by_cases h : t.val < dyadicCount q k (i + 1) <;> simp [h]; omega
      rw [hneg_b] at hv1_1
      exact stdVal_neg1_ne r _ ⟨hv2_1, hv1_1⟩

/-- Horizontal bridge soundness for `dyadTrialSet`. -/
private lemma dyadHBridge_disj (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k)
    (r : Fin 3) (t : Fin (2 ^ k)) {a b : DyadVert p k} (hb : dyadHBridge p k a b)
    (ha : cellSlotVal p k a.1 r t (dProj (dyadKind p k a.1) a.2).1 = (dProj (dyadKind p k a.1) a.2).2)
    (hb' : cellSlotVal p k b.1 r t (dProj (dyadKind p k b.1) b.2).1 = (dProj (dyadKind p k b.1) b.2).2) : False := by
  let q := dyadQ p k
  have h2k_even : (2 ^ k) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  have hq_odd : q % 2 = 1 := by dsimp [q, dyadQ]; omega
  have hq_lt : q < 2 ^ k := by dsimp [q, dyadQ]; omega
  obtain ⟨hc0, _, _, _⟩ := exact_dyadic_integral_counts k q hk hq_odd hq_lt
  have hW_proj : ∀ t : DyadTile, t ≠ .dyadTopU0 → t ≠ .dyadBotCenter →
      dProj t (dW0 t) = (0, 2) ∧ dProj t (dW1 t) = (0, 2) ∧ dProj t (dW2 t) = (0, 0) := by
    intro t h1 h2; cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide
  have hCW_proj : ∀ t : DyadTile, (t = .dyadTopU0 ∨ t = .dyadBotCenter) →
      dProj t (dW0 t) = (0, 0) ∧ dProj t (dW1 t) = (0, 1) ∧ dProj t (dW2 t) = (0, 1) := by
    intro t h; rcases h with rfl | rfl <;> decide
  have hE_proj : ∀ t : DyadTile, t ≠ .dyadTopLink → t ≠ .dyadBotLink →
      dProj t (dE0 t) = (0, 0) ∧ dProj t (dE1 t) = (0, 1) ∧ dProj t (dE2 t) = (0, 1) := by
    intro t h1 h2; cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide
  obtain ⟨htop, hcol, hports⟩ := hb
  have hrail_ne : ∀ (c1 c2 : DyadCell k) (v1 : Fin (dCard (dyadKind p k c1))) (v2 : Fin (dCard (dyadKind p k c2))),
      (dProj (dyadKind p k c1) v1).1 = 0 → (dProj (dyadKind p k c2) v2).1 = 0 →
      (dProj (dyadKind p k c1) v1).2 ≠ (dProj (dyadKind p k c2) v2).2 →
      cellSlotVal p k c1 r t (dProj (dyadKind p k c1) v1).1 = (dProj (dyadKind p k c1) v1).2 →
      cellSlotVal p k c2 r t (dProj (dyadKind p k c2) v2).1 = (dProj (dyadKind p k c2) v2).2 → False := by
    intro c1 c2 v1 v2 h1 h2 hne ha1 hb1
    rw [h1] at ha1; rw [h2] at hb1; exact hne (ha1.symm.trans hb1)
  rcases hports with ⟨ha0, hb0⟩ | ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ | ⟨hsa, hsb⟩
  · rw [ha0] at ha; rw [hb0] at hb'
    unfold cellEastR0 at ha; unfold cellWestR0 at hb'
    by_cases hltC : b.1.1.val < 6 * k + 1
    · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
      have hrxB : dyadRX k b.1 = true := by unfold dyadRX; simp; omega
      rw [hrxA] at ha; rw [hrxB] at hb'; simp only [↓reduceIte] at ha hb'
      have hAnc := dyadKind_ne_centers (p := p) (c := a.1) (by omega)
      have hBnl := dyadKind_ne_links (p := p) (c := b.1) (by omega)
      have hpA := (hW_proj _ hAnc.1 hAnc.2).1; have hpB := (hE_proj _ hBnl.1 hBnl.2).1
      exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
    · by_cases heqC : b.1.1.val = 6 * k + 1
      · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
        have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
        rw [hrxA] at ha; rw [hrxB] at hb'; simp only [↓reduceIte, Bool.false_eq_true] at ha hb'
        have hAnc := dyadKind_ne_centers (p := p) (c := a.1) (by omega)
        have hBc : dyadKind p k b.1 = .dyadTopU0 ∨ dyadKind p k b.1 = .dyadBotCenter := by
          unfold dyadKind; rw [heqC]; cases b.1.2 <;> simp
        have hpA := (hW_proj _ hAnc.1 hAnc.2).1; have hpB := (hCW_proj _ hBc).1
        exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
      · have hrxA : dyadRX k a.1 = false := by unfold dyadRX; simp; omega
        have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
        rw [hrxA] at ha; rw [hrxB] at hb'; simp only [Bool.false_eq_true, ↓reduceIte] at ha hb'
        have hAnl := dyadKind_ne_links (p := p) (c := a.1) (by have := b.1.1.isLt; omega)
        have hBnc := dyadKind_ne_centers (p := p) (c := b.1) (by omega)
        have hpA := (hE_proj _ hAnl.1 hAnl.2).1; have hpB := (hW_proj _ hBnc.1 hBnc.2).1
        exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
  · rw [ha1] at ha; rw [hb1] at hb'
    unfold cellEastR1 at ha; unfold cellWestR1 at hb'
    by_cases hltC : b.1.1.val < 6 * k + 1
    · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
      have hrxB : dyadRX k b.1 = true := by unfold dyadRX; simp; omega
      rw [hrxA] at ha; rw [hrxB] at hb'; simp only [↓reduceIte] at ha hb'
      have hAnc := dyadKind_ne_centers (p := p) (c := a.1) (by omega)
      have hBnl := dyadKind_ne_links (p := p) (c := b.1) (by omega)
      have hpA := (hW_proj _ hAnc.1 hAnc.2).2.1; have hpB := (hE_proj _ hBnl.1 hBnl.2).2.1
      exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
    · by_cases heqC : b.1.1.val = 6 * k + 1
      · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
        have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
        rw [hrxA] at ha; rw [hrxB] at hb'; simp only [↓reduceIte, Bool.false_eq_true] at ha hb'
        have hAnc := dyadKind_ne_centers (p := p) (c := a.1) (by omega)
        have hBc : dyadKind p k b.1 = .dyadTopU0 ∨ dyadKind p k b.1 = .dyadBotCenter := by
          unfold dyadKind; rw [heqC]; cases b.1.2 <;> simp
        have hpA := (hW_proj _ hAnc.1 hAnc.2).2.1; have hpB := (hCW_proj _ hBc).2.1
        exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
      · have hrxA : dyadRX k a.1 = false := by unfold dyadRX; simp; omega
        have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
        rw [hrxA] at ha; rw [hrxB] at hb'; simp only [Bool.false_eq_true, ↓reduceIte] at ha hb'
        have hAnl := dyadKind_ne_links (p := p) (c := a.1) (by have := b.1.1.isLt; omega)
        have hBnc := dyadKind_ne_centers (p := p) (c := b.1) (by omega)
        have hpA := (hE_proj _ hAnl.1 hAnl.2).2.1; have hpB := (hW_proj _ hBnc.1 hBnc.2).2.1
        exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
  · rw [ha2] at ha; rw [hb2] at hb'
    unfold cellEastR2 at ha; unfold cellWestR2 at hb'
    by_cases hltC : b.1.1.val < 6 * k + 1
    · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
      have hrxB : dyadRX k b.1 = true := by unfold dyadRX; simp; omega
      rw [hrxA] at ha; rw [hrxB] at hb'; simp only [↓reduceIte] at ha hb'
      have hAnc := dyadKind_ne_centers (p := p) (c := a.1) (by omega)
      have hBnl := dyadKind_ne_links (p := p) (c := b.1) (by omega)
      have hpA := (hW_proj _ hAnc.1 hAnc.2).2.2; have hpB := (hE_proj _ hBnl.1 hBnl.2).2.2
      exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
    · by_cases heqC : b.1.1.val = 6 * k + 1
      · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
        have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
        rw [hrxA] at ha; rw [hrxB] at hb'; simp only [↓reduceIte, Bool.false_eq_true] at ha hb'
        have hAnc := dyadKind_ne_centers (p := p) (c := a.1) (by omega)
        have hBc : dyadKind p k b.1 = .dyadTopU0 ∨ dyadKind p k b.1 = .dyadBotCenter := by
          unfold dyadKind; rw [heqC]; cases b.1.2 <;> simp
        have hpA := (hW_proj _ hAnc.1 hAnc.2).2.2; have hpB := (hCW_proj _ hBc).2.2
        exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
      · have hrxA : dyadRX k a.1 = false := by unfold dyadRX; simp; omega
        have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
        rw [hrxA] at ha; rw [hrxB] at hb'; simp only [Bool.false_eq_true, ↓reduceIte] at ha hb'
        have hAnl := dyadKind_ne_links (p := p) (c := a.1) (by have := b.1.1.isLt; omega)
        have hBnc := dyadKind_ne_centers (p := p) (c := b.1) (by omega)
        have hpA := (hE_proj _ hAnl.1 hAnl.2).2.2; have hpB := (hW_proj _ hBnc.1 hBnc.2).2.2
        exact hrail_ne a.1 b.1 _ _ (by rw [hpA]) (by rw [hpB]) (by rw [hpA, hpB]; decide) ha hb'
  · by_cases hltC : b.1.1.val < 6 * k + 1
    · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
      have hrxB : dyadRX k b.1 = true := by unfold dyadRX; simp; omega
      unfold cellEastSig? at hsa; unfold cellWestSig? at hsb
      rw [hrxA] at hsa; rw [hrxB] at hsb; simp only [↓reduceIte] at hsa hsb
      exact dyadHFlow_disj p k hk hp_odd hp_lt r t true b.1 a.1 b.2 a.2 htop.symm hsb hsa hb' ha ⟨hcol, hltC⟩
    · by_cases heqC : b.1.1.val = 6 * k + 1
      · have haeq : a.1.1.val = 6 * k := by omega
        cases htopa : a.1.2
        · have hkb : dyadKind p k b.1 = .dyadBotCenter := by
            unfold dyadKind; rw [heqC, ← htop, htopa]; simp
          unfold cellWestSig? dyadRX at hsb; rw [heqC] at hsb; simp at hsb
          have hgen : ∀ (t : DyadTile) (ht : t = .dyadBotCenter) (u : Fin (dCard t)), dPW? t = some u → False := fun t ht u hu => by subst ht; cases hu
          exact hgen _ hkb b.2 hsb
        · have hrxA : dyadRX k a.1 = true := by unfold dyadRX; simp; omega
          have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
          unfold cellEastSig? at hsa; unfold cellWestSig? at hsb
          rw [hrxA] at hsa; rw [hrxB] at hsb; simp only [↓reduceIte, Bool.false_eq_true] at hsa hsb
          have hka_t : dyadKind p k a.1 = .topW1S1E1 ∨ dyadKind p k a.1 = .topW1E1 := by
            unfold dyadKind; rw [haeq, htopa]
            have : 6 * k ≠ 0 ∧ 6 * k < 6 * k + 1 := by omega
            simp [this.1, this.2]; unfold stepTile
            by_cases hb0 : dyadicStepBit (dyadQ p k) k 0 = 0 <;> simp [hb0, coverTile]
          have hkb : dyadKind p k b.1 = .dyadTopU0 := by
            unfold dyadKind; rw [heqC, ← htop, htopa]; simp
          have hpA : dProj (dyadKind p k a.1) a.2 = (1, 1) := by
            rw [dPW_proj_eq _ _ hsa]; rcases hka_t with h | h <;> (rw [h]; rfl)
          have hpB : dProj (dyadKind p k b.1) b.2 = (1, 1) := by rw [dPW_proj_eq _ _ hsb, hkb]; rfl
          have hvA : cellSlotVal p k a.1 r t 1 = stdVal r (decide (t.val < q)) := by
            unfold cellSlotVal; rw [haeq, htopa]
            have : 6 * k ≠ 0 ∧ 6 * k < 6 * k + 1 := by omega
            simp only [show (1 : Fin 3) ≠ 0 by decide, this.1, this.2, Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
            unfold stepSlotVal
            by_cases hb0 : dyadicStepBit (dyadQ p k) k 0 = 0 <;>
              simp [hb0, coverSlotVal, show dyadicCount (dyadQ p k) k 0 = q from hc0, q]
          have hvB : cellSlotVal p k b.1 r t 1 = stdVal r (decide (q ≤ t.val)) := by
            unfold cellSlotVal; rw [heqC]; simp [q]
          rw [hpA, hvA] at ha; rw [hpB, hvB] at hb'
          have hneg_b : decide (q ≤ t.val) = !(decide (t.val < q)) := by
            by_cases h : t.val < q <;> simp [h]; omega
          rw [hneg_b] at hb'
          exact stdVal_neg1_ne r _ ⟨ha, hb'⟩
      · by_cases haC : a.1.1.val = 6 * k + 1
        · have hbeq : b.1.1.val = 6 * k + 2 := by omega
          cases htopa : a.1.2
          · have hka : dyadKind p k a.1 = .dyadBotCenter := by
              unfold dyadKind; rw [haC, htopa]; simp
            unfold cellEastSig? dyadRX at hsa; rw [haC] at hsa; simp at hsa
            have hgen : ∀ (t : DyadTile) (ht : t = .dyadBotCenter) (u : Fin (dCard t)), dPE? t = some u → False := fun t ht u hu => by subst ht; cases hu
            exact hgen _ hka a.2 hsa
          · have hrxA : dyadRX k a.1 = false := by unfold dyadRX; simp; omega
            have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
            unfold cellEastSig? at hsa; unfold cellWestSig? at hsb
            rw [hrxA] at hsa; rw [hrxB] at hsb; simp only [Bool.false_eq_true, ↓reduceIte] at hsa hsb
            have hka : dyadKind p k a.1 = .dyadTopU0 := by
              unfold dyadKind; rw [haC, htopa]; simp
            have hkb_t : dyadKind p k b.1 = .topW1S1E1 ∨ dyadKind p k b.1 = .topW1E1 := by
              unfold dyadKind; rw [hbeq, ← htop, htopa]
              have : ¬ (6 * k + 2 < 6 * k + 1) ∧ 6 * k + 2 < 12 * k + 2 := by omega
              simp [this.1, this.2]; unfold stepTile
              by_cases hb0 : dyadicStepBit (dyadQ p k) k 0 = 0 <;> simp [hb0, disjTile]
            have hpA : dProj (dyadKind p k a.1) a.2 = (1, 1) := by rw [dPE_proj_eq _ _ hsa, hka]; rfl
            have hpB : dProj (dyadKind p k b.1) b.2 = (1, 1) := by
              rw [dPW_proj_eq _ _ hsb]; rcases hkb_t with h | h <;> (rw [h]; rfl)
            have hvA : cellSlotVal p k a.1 r t 1 = stdVal r (decide (q ≤ t.val)) := by
              unfold cellSlotVal; rw [haC]; simp [q]
            have hvB : cellSlotVal p k b.1 r t 1 = stdVal r (decide (t.val < q)) := by
              unfold cellSlotVal; rw [hbeq, ← htop, htopa]
              have : 6 * k + 2 ≠ 0 ∧ ¬ (6 * k + 2 < 6 * k + 1) ∧ 6 * k + 2 ≠ 6 * k + 1 ∧ 6 * k + 2 < 12 * k + 2 := by omega
              simp only [show (1 : Fin 3) ≠ 0 by decide, this.1, this.2.1, this.2.2.1, this.2.2.2, Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
              unfold stepSlotVal
              by_cases hb0 : dyadicStepBit (dyadQ p k) k 0 = 0 <;>
                simp [hb0, disjSlotVal, show dyadicCount (dyadQ p k) k 0 = q from hc0, q]
            rw [hpA, hvA] at ha; rw [hpB, hvB] at hb'
            have hneg_b : decide (q ≤ t.val) = !(decide (t.val < q)) := by
              by_cases h : t.val < q <;> simp [h]; omega
            rw [hneg_b] at ha
            exact stdVal_neg1_ne r _ ⟨hb', ha⟩
        · have hrxA : dyadRX k a.1 = false := by unfold dyadRX; simp; omega
          have hrxB : dyadRX k b.1 = false := by unfold dyadRX; simp; omega
          unfold cellEastSig? at hsa; unfold cellWestSig? at hsb
          rw [hrxA] at hsa; rw [hrxB] at hsb; simp only [Bool.false_eq_true, ↓reduceIte] at hsa hsb
          have hblt : b.1.1.val < 12 * k + 3 := by
            by_contra hge
            have hbeq : b.1.1.val = 12 * k + 3 := by have := b.1.1.isLt; omega
            have hkb : dyadKind p k b.1 = .dyadTopLink ∨ dyadKind p k b.1 = .dyadBotLink := by
              unfold dyadKind; rw [hbeq]
              have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
              cases b.1.2 <;> simp [this.1, this.2.1, this.2.2]
            rcases hkb with h | h
            · have hgen : ∀ (t : DyadTile), t = .dyadTopLink → ∀ u : Fin (dCard t), dPW? t = some u → False := fun t ht u hu => by subst ht; cases hu
              exact hgen _ h b.2 hsb
            · have hgen : ∀ (t : DyadTile), t = .dyadBotLink → ∀ u : Fin (dCard t), dPW? t = some u → False := fun t ht u hu => by subst ht; cases hu
              exact hgen _ h b.2 hsb
          exact dyadHFlow_disj p k hk hp_odd hp_lt r t false a.1 b.1 a.2 b.2 htop hsa hsb ha hb' ⟨hcol, by omega, hblt⟩

/-- Vertical bridge soundness for `dyadTrialSet`. -/
private lemma dyadVBridge_disj (p k : ℕ) (r : Fin 3) (t : Fin (2 ^ k)) {a b : DyadVert p k}
    (vb : dyadVBridge p k a b)
    (ha : cellSlotVal p k a.1 r t (dProj (dyadKind p k a.1) a.2).1 = (dProj (dyadKind p k a.1) a.2).2)
    (hb' : cellSlotVal p k b.1 r t (dProj (dyadKind p k b.1) b.2).1 = (dProj (dyadKind p k b.1) b.2).2) : False := by
  obtain ⟨hcol, haf, hbt, hcase⟩ := vb
  rcases hcase with ⟨h12, hlink⟩ | ⟨hlt12, hpa, hpb⟩
  · have hka : dyadKind p k a.1 = .dyadBotLink := by
      unfold dyadKind; rw [h12, haf]
      have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
      simp [this.1, this.2.1, this.2.2]
    have hkb : dyadKind p k b.1 = .dyadTopLink := by
      unfold dyadKind; rw [← hcol, h12, hbt]
      have : ¬ (12 * k + 3 < 6 * k + 1) ∧ 12 * k + 3 ≠ 6 * k + 1 ∧ ¬ (12 * k + 3 < 12 * k + 2) := by omega
      simp [this.1, this.2.1, this.2.2]
    have hproj_heq : ∀ {t1 t2 : DyadTile} (ht : t1 = t2) {u : Fin (dCard t1)} {v : Fin (dCard t2)},
        HEq u v → dProj t1 u = dProj t2 v := by
      intro t1 t2 ht u v h; subst ht; rw [eq_of_heq h]
    rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1 : dProj (dyadKind p k a.1) a.2 = (0, 0) := (hproj_heq hka h1).trans (by decide)
      have hp2 : dProj (dyadKind p k b.1) b.2 = (0, 1) := (hproj_heq hkb h2).trans (by decide)
      rw [hp1] at ha; rw [hp2] at hb'; exact (by decide : (0 : Fin 3) ≠ 1) (ha.symm.trans hb')
    · have hp1 : dProj (dyadKind p k a.1) a.2 = (0, 2) := (hproj_heq hka h1).trans (by decide)
      have hp2 : dProj (dyadKind p k b.1) b.2 = (0, 1) := (hproj_heq hkb h2).trans (by decide)
      rw [hp1] at ha; rw [hp2] at hb'; exact (by decide : (2 : Fin 3) ≠ 1) (ha.symm.trans hb')
    · have hp1 : dProj (dyadKind p k a.1) a.2 = (0, 2) := (hproj_heq hka h1).trans (by decide)
      have hp2 : dProj (dyadKind p k b.1) b.2 = (0, 0) := (hproj_heq hkb h2).trans (by decide)
      rw [hp1] at ha; rw [hp2] at hb'; exact (by decide : (2 : Fin 3) ≠ 0) (ha.symm.trans hb')
  · have hnoPS_bot : ∀ (t : DyadTile), (t = .topRail ∨ t = .dyadBotCenter) → ∀ u : Fin (dCard t), dPS? t = some u → False := by
      intro t ht u hu; rcases ht with rfl | rfl <;> cases hu
    by_cases h0 : a.1.1.val = 0
    · exact hnoPS_bot _ (Or.inl (by unfold dyadKind; simp [h0, haf])) a.2 hpa
    · by_cases hltC : a.1.1.val < 6 * k + 1
      · have hka : dyadKind p k a.1 = stepTile true (dyadicStepBit (dyadQ p k) k ((6 * k - a.1.1.val) / 6)) ((6 * k - a.1.1.val) % 6) false := by
          unfold dyadKind; simp [h0, hltC, haf]
        have hkb : dyadKind p k b.1 = stepTile true (dyadicStepBit (dyadQ p k) k ((6 * k - a.1.1.val) / 6)) ((6 * k - a.1.1.val) % 6) true := by
          unfold dyadKind; rw [← hcol, hbt]; simp [h0, hltC]
        have hva : ∀ sl, cellSlotVal p k a.1 r t sl = stepSlotVal p k true ((6 * k - a.1.1.val) / 6) ((6 * k - a.1.1.val) % 6) false r t sl := by
          intro sl; unfold cellSlotVal; by_cases hsl : sl = 0
          · subst hsl; rfl
          · simp [hsl, h0, hltC, haf]
        have hvb : ∀ sl, cellSlotVal p k b.1 r t sl = stepSlotVal p k true ((6 * k - a.1.1.val) / 6) ((6 * k - a.1.1.val) % 6) true r t sl := by
          intro sl; unfold cellSlotVal; rw [← hcol, hbt]; by_cases hsl : sl = 0
          · subst hsl; rfl
          · simp [hsl, h0, hltC]
        rw [hva] at ha; rw [hvb] at hb'
        exact stepVert_disj p k true _ _ (Nat.mod_lt _ (by omega)) r t _ _ a.2 b.2 hka hkb hpa hpb ha hb'
      · by_cases heqC : a.1.1.val = 6 * k + 1
        · exact hnoPS_bot _ (Or.inr (by unfold dyadKind; simp [heqC, haf])) a.2 hpa
        · by_cases hlt122 : a.1.1.val < 12 * k + 2
          · have hka : dyadKind p k a.1 = stepTile false (dyadicStepBit (dyadQ p k) k ((a.1.1.val - (6 * k + 2)) / 6)) ((a.1.1.val - (6 * k + 2)) % 6) false := by
              unfold dyadKind; simp [h0, hltC, heqC, hlt122, haf]
            have hkb : dyadKind p k b.1 = stepTile false (dyadicStepBit (dyadQ p k) k ((a.1.1.val - (6 * k + 2)) / 6)) ((a.1.1.val - (6 * k + 2)) % 6) true := by
              unfold dyadKind; rw [← hcol, hbt]; simp [h0, hltC, heqC, hlt122]
            have hva : ∀ sl, cellSlotVal p k a.1 r t sl = stepSlotVal p k false ((a.1.1.val - (6 * k + 2)) / 6) ((a.1.1.val - (6 * k + 2)) % 6) false r t sl := by
              intro sl; unfold cellSlotVal; by_cases hsl : sl = 0
              · subst hsl; rfl
              · simp [hsl, h0, hltC, heqC, hlt122, haf]
            have hvb : ∀ sl, cellSlotVal p k b.1 r t sl = stepSlotVal p k false ((a.1.1.val - (6 * k + 2)) / 6) ((a.1.1.val - (6 * k + 2)) % 6) true r t sl := by
              intro sl; unfold cellSlotVal; rw [← hcol, hbt]; by_cases hsl : sl = 0
              · subst hsl; rfl
              · simp [hsl, h0, hltC, heqC, hlt122]
            rw [hva] at ha; rw [hvb] at hb'
            exact stepVert_disj p k false _ _ (Nat.mod_lt _ (by omega)) r t _ _ a.2 b.2 hka hkb hpa hpb ha hb'
          · exact hnoPS_bot _ (Or.inl (by
              unfold dyadKind
              simp only [h0, hltC, heqC, hlt122, ↓reduceIte]
              simp [show a.1.1.val = 12 * k + 2 by omega, haf])) a.2 hpa

private lemma dyadTrialSet_indep (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k)
    (r : Fin 3) (t : Fin (2 ^ k)) :
    (planarDyadicGraph p k).IsIndepSet ((dyadTrialSet p k r t : Finset (DyadVert p k)) : Set (DyadVert p k)) := by
  let q := dyadQ p k
  -- Main check: for every edge `(x, y)` of `planarDyadicGraph p k`, not both in `dyadTrialSet`!
  intro x hx y hy _ hadj
  have hxm := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  have hym := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
  dsimp only at hxm hym
  obtain ⟨⟨_, hcase⟩, hnotv⟩ := hadj
  have hstd_ne2 : ∀ (b : Bool), stdVal r b ≠ r + 2 := stdVal_ne_add2 r
  have hsh_ne1 : ∀ (b : Bool), shVal r b ≠ r + 1 := shVal_ne_add1 r
  have hpin_ne0 : ¬ (r = 0 ∧ stdVal r true = 0) := endPin_ne_zero r
  have hzc_c_ne : ∀ (b : Bool), ¬ (stdVal r b = 2 ∧ stdVal r b = 1) := stdVal_ne_21 r
  have hv2_zv_ne : ∀ (b : Bool), ¬ (stdVal r b = 1 ∧ stdVal r b = 2) := stdVal_ne_12 r
  -- Helper: show `cellSlotVal p k c r t slot` is `stdVal r b` (or `shVal` for `topShW1S2E2`, `stdVal r true` for `topEndPin`)!
  -- Case 1: intra-tile edge!
  rcases hcase with ⟨hcell, hintra⟩ | hb | hb | vb | vb
  · rcases x with ⟨cx, vx⟩; rcases y with ⟨cy, vy⟩
    dsimp only at hcell; subst hcell
    have hnv : dIsVetoPair (dyadKind p k cx) vx vy = false := by
      by_cases hkt : dyadKind p k cx = .dyadTopU0
      · have hcx : cx = dyadVetoCell k := by
          by_contra hne
          have hcol : cx.1.val ≠ 6 * k + 1 ∨ cx.2 = false := by
            rcases cx with ⟨⟨col, _⟩, top⟩
            by_cases hc1 : col = 6 * k + 1
            · right; cases top
              · rfl
              · exact absurd (show (⟨col, _⟩, true) = dyadVetoCell k from Prod.ext (Fin.ext hc1) rfl) hne
            · left; exact hc1
          rcases hcol with hc1 | hc2
          · exact (dyadKind_ne_centers (p := p) hc1).1 hkt
          · have hbot_ne : ∀ c : DyadCell k, c.2 = false → dyadKind p k c ≠ .dyadTopU0 := by
              intro c hcf
              have h1 : ∀ s, coverTile s false ≠ .dyadTopU0 := fun s => by unfold coverTile; split_ifs <;> simp
              have h2 : ∀ s, disjTile s false ≠ .dyadTopU0 := fun s => by unfold disjTile; split_ifs <;> simp
              have h3 : ∀ isL b s, stepTile isL b s false ≠ .dyadTopU0 := fun isL b s => by
                unfold stepTile; split_ifs <;> first | exact h1 _ | exact h2 _ | simp
              unfold dyadKind; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> first | exact h3 _ _ _ | simp
            exact hbot_ne cx hc2 hkt
        have hgen : ∀ (t : DyadTile) (ht : t = .dyadTopU0) (u v : Fin (dCard t)),
            dIsVetoPair t u v = true →
            (u = ht.symm ▸ dyadTopU0_vetoU ∧ v = ht.symm ▸ dyadTopU0_vetoV) ∨
            (u = ht.symm ▸ dyadTopU0_vetoV ∧ v = ht.symm ▸ dyadTopU0_vetoU) := fun t ht u v hv => by
          subst ht; revert u v hv; decide
        cases hv : dIsVetoPair (dyadKind p k cx) vx vy
        · rfl
        · exfalso; apply hnotv; subst hcx
          rcases hgen _ hkt vx vy hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨Sigma.ext rfl (by rw [h1]; exact heq_of_eq rfl), Sigma.ext rfl (by rw [h2]; exact heq_of_eq rfl)⟩
          · right; exact ⟨Sigma.ext rfl (by rw [h1]; exact heq_of_eq rfl), Sigma.ext rfl (by rw [h2]; exact heq_of_eq rfl)⟩
      · have : ∀ (t : DyadTile) (u v : Fin (dCard t)), t ≠ .dyadTopU0 → dIsVetoPair t u v = false := by
          intro t u v ht; cases t <;> first | exact absurd rfl ht | rfl
        exact this _ vx vy hkt
    have hloc := dProj_local_ok (dyadKind p k cx) vx vy hintra hnv
    -- Check `dLocalProjOk`:
    -- Every `(slot 0, slot 1)` edge on a standard prism needs `cellSlotVal ... 1 ≠ r + 2`;
    -- on `topShW1S2E2` needs `cellSlotVal ... 1 ≠ r + 1`; on `topEndPin` needs `≠ r + 2` and `¬(r=0 ∧ val=0)`;
    -- on `topZcC` `(1,2)` needs `¬(val1=2 ∧ val2=1)`; on `topV2Zv` `(1,2)` needs `¬(val1=1 ∧ val2=2)`.
    have hslot_props :
        (dyadKind p k cx = .topShW1S2E2 → cellSlotVal p k cx r t 1 ≠ r + 1) ∧
        (dyadKind p k cx = .topEndPin → cellSlotVal p k cx r t 1 ≠ r + 2 ∧ ¬ (r = 0 ∧ cellSlotVal p k cx r t 1 = 0)) ∧
        (dyadKind p k cx ≠ .topShW1S2E2 → dyadKind p k cx ≠ .topSel → cellSlotVal p k cx r t 1 ≠ r + 2) ∧
        (cellSlotVal p k cx r t 2 ≠ r + 2) ∧
        (dyadKind p k cx = .topZcC → ¬ (cellSlotVal p k cx r t 1 = 2 ∧ cellSlotVal p k cx r t 2 = 1)) ∧
        (dyadKind p k cx = .topV2Zv → ¬ (cellSlotVal p k cx r t 1 = 1 ∧ cellSlotVal p k cx r t 2 = 2)) := by
      -- Prove directly by unfolding `dyadKind` and `cellSlotVal` (only ~12 cases, all immediate)!
      have hcov_ok : ∀ s top inA inB,
          (coverTile s top ≠ .topShW1S2E2 ∧ coverTile s top ≠ .topEndPin ∧ coverTile s top ≠ .topZcC) ∧
          (coverTile s top ≠ .topSel → coverSlotVal s top inA inB r 1 ≠ r + 2) ∧
          (coverSlotVal s top inA inB r 2 ≠ r + 2) ∧
          (coverTile s top = .topV2Zv → ¬ (coverSlotVal s top inA inB r 1 = 1 ∧ coverSlotVal s top inA inB r 2 = 2)) := by
        intro s top inA inB
        unfold coverTile coverSlotVal
        cases top
        · simp only [Bool.false_eq_true, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          by_cases h0 : s = 0
          · simp only [h0, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hstd_ne2 _, hstd_ne2 _, fun h => nomatch h⟩
          · by_cases h1 : s = 1
            · simp only [h1, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hstd_ne2 _, hstd_ne2 _, fun h => nomatch h⟩
            · by_cases h2 : s = 2
              · simp only [h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => absurd rfl h, hstd_ne2 _, fun h => nomatch h⟩
              · simp only [h0, h1, h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hstd_ne2 _, hstd_ne2 _, fun h => nomatch h⟩
        · simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          by_cases h0 : s = 0
          · simp only [h0, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hstd_ne2 _, hstd_ne2 _, fun h => nomatch h⟩
          · by_cases h1 : s = 1
            · simp only [h1, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hstd_ne2 _, hstd_ne2 _, fun h => nomatch h⟩
            · by_cases h2 : s = 2
              · simp only [h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hstd_ne2 _, hstd_ne2 _, fun h => nomatch h⟩
              · simp only [h0, h1, h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hstd_ne2 _, hstd_ne2 _, fun _ => hv2_zv_ne _⟩
      have hdisj_ok : ∀ s top inA inB,
          (disjTile s top ≠ .topEndPin ∧ disjTile s top ≠ .topSel ∧ disjTile s top ≠ .topV2Zv) ∧
          (disjTile s top = .topShW1S2E2 → disjSlotVal s top inA inB r 1 ≠ r + 1) ∧
          (disjTile s top ≠ .topShW1S2E2 → disjSlotVal s top inA inB r 1 ≠ r + 2) ∧
          (disjSlotVal s top inA inB r 2 ≠ r + 2) ∧
          (disjTile s top = .topZcC → ¬ (disjSlotVal s top inA inB r 1 = 2 ∧ disjSlotVal s top inA inB r 2 = 1)) := by
        intro s top inA inB
        unfold disjTile disjSlotVal
        cases top
        · simp only [Bool.false_eq_true, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          by_cases h0 : s = 0
          · simp only [h0, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => (nomatch h), fun _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h)⟩
          · by_cases h1 : s = 1
            · simp only [h1, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun _ => hsh_ne1 _, fun h => absurd rfl h, hstd_ne2 _, fun h => (nomatch h)⟩
            · by_cases h2 : s = 2
              · simp only [h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => (nomatch h), fun _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h)⟩
              · simp only [h0, h1, h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => (nomatch h), fun _ => fin3_ne_add2' r, hstd_ne2 _, fun h => (nomatch h)⟩
        · simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          by_cases h0 : s = 0
          · simp only [h0, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => (nomatch h), fun _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h)⟩
          · by_cases h1 : s = 1
            · simp only [h1, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => (nomatch h), fun _ => hstd_ne2 _, hstd_ne2 _, fun _ => hzc_c_ne _⟩
            · by_cases h2 : s = 2
              · simp only [h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => (nomatch h), fun _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h)⟩
              · simp only [h0, h1, h2, ↓reduceIte]; exact ⟨⟨by decide, by decide, by decide⟩, fun h => (nomatch h), fun _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h)⟩
      have hstep_ok : ∀ isL i s top,
          (stepTile isL (dyadicStepBit q k i) s top = .topShW1S2E2 → stepSlotVal p k isL i s top r t 1 ≠ r + 1) ∧
          (stepTile isL (dyadicStepBit q k i) s top ≠ .topEndPin) ∧
          (stepTile isL (dyadicStepBit q k i) s top ≠ .topShW1S2E2 → stepTile isL (dyadicStepBit q k i) s top ≠ .topSel →
            stepSlotVal p k isL i s top r t 1 ≠ r + 2) ∧
          (stepSlotVal p k isL i s top r t 2 ≠ r + 2) ∧
          (stepTile isL (dyadicStepBit q k i) s top = .topZcC →
            ¬ (stepSlotVal p k isL i s top r t 1 = 2 ∧ stepSlotVal p k isL i s top r t 2 = 1)) ∧
          (stepTile isL (dyadicStepBit q k i) s top = .topV2Zv →
            ¬ (stepSlotVal p k isL i s top r t 1 = 1 ∧ stepSlotVal p k isL i s top r t 2 = 2)) := by
        intro isL i s top
        unfold stepTile stepSlotVal
        simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        by_cases hb : dyadicStepBit (dyadQ p k) k i = 0
        · simp only [hb, q, ↓reduceIte]
          by_cases hs4 : s < 4
          · simp only [hs4, ↓reduceIte]
            cases isL
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hd := hdisj_ok s top (decide (t.val < dyadicCount (dyadQ p k) k i)) (decide (dyadicCount (dyadQ p k) k i ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k (i + 1)))
              exact ⟨hd.2.1, hd.1.1, fun h1 _ => hd.2.2.1 h1, hd.2.2.2.1, hd.2.2.2.2, fun h => absurd h hd.1.2.2⟩
            · simp only [↓reduceIte]
              have hc := hcov_ok s top (decide (t.val < dyadicCount (dyadQ p k) k i)) (decide (dyadicCount (dyadQ p k) k i ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k (i + 1)))
              exact ⟨fun h => absurd h hc.1.1, hc.1.2.1, fun _ h2 => hc.2.1 h2, hc.2.2.1, fun h => absurd h hc.1.2.2, hc.2.2.2⟩
          · simp only [hs4, ↓reduceIte]
            cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              (by_cases hs4e : s = 4 <;> simp only [hs4e, ↓reduceIte] <;>
                exact ⟨fun h => (nomatch h), by decide, fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩)
        · simp only [hb, q, ↓reduceIte]
          by_cases hs05 : s = 0 ∨ s = 5
          · rcases hs05 with rfl | rfl <;>
              (simp only [true_or, or_true, ↓reduceIte, show (5 : ℕ) ≠ 0 by decide];
               cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                exact ⟨fun h => (nomatch h), by decide, fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩)
          · have hs0 : s ≠ 0 := fun h => hs05 (Or.inl h)
            have hs5 : s ≠ 5 := fun h => hs05 (Or.inr h)
            simp only [hs0, hs5, ↓reduceIte]
            cases isL
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hc := hcov_ok (s - 1) top (decide (dyadicCount (dyadQ p k) k i ≤ t.val)) (decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k i))
              exact ⟨fun h => absurd h hc.1.1, hc.1.2.1, fun _ h2 => hc.2.1 h2, hc.2.2.1, fun h => absurd h hc.1.2.2, hc.2.2.2⟩
            · simp only [↓reduceIte]
              have hd := hdisj_ok (s - 1) top (decide (dyadicCount (dyadQ p k) k i ≤ t.val)) (decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k i))
              exact ⟨hd.2.1, hd.1.1, fun h1 _ => hd.2.2.1 h1, hd.2.2.2.1, hd.2.2.2.2, fun h => absurd h hd.1.2.2⟩
      unfold dyadKind cellSlotVal
      simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      split_ifs
      · exact ⟨fun h => (nomatch h), fun _ => ⟨hstd_ne2 _, hpin_ne0⟩, fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩
      · have hs := hstep_ok true ((6 * k - cx.1.val) / 6) ((6 * k - cx.1.val) % 6) cx.2
        exact ⟨hs.1, fun h => absurd h hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩
      · have hs := hstep_ok false ((cx.1.val - (6 * k + 2)) / 6) ((cx.1.val - (6 * k + 2)) % 6) cx.2
        exact ⟨hs.1, fun h => absurd h hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ => hstd_ne2 _, hstd_ne2 _, fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ => fin3_ne_add2' r,
          fin3_ne_add2' r, fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ _ => fin3_ne_add2' r,
          fin3_ne_add2' r, fun h => (nomatch h), fun h => (nomatch h)⟩
    -- Notice `topSel` has NO edges between `slot 0` and `slot 1`!
    have hsel_no01 : dyadKind p k cx = .topSel →
        ¬ ((dProj (dyadKind p k cx) vx).1 = 0 ∧ (dProj (dyadKind p k cx) vy).1 = 1) ∧
        ¬ ((dProj (dyadKind p k cx) vx).1 = 1 ∧ (dProj (dyadKind p k cx) vy).1 = 0) := by
      intro hs
      have hgen : ∀ (t : DyadTile) (ht : t = .topSel) (u v : Fin (dCard t)),
          (dGraph t).Adj u v → ¬ ((dProj t u).1 = 0 ∧ (dProj t v).1 = 1) ∧ ¬ ((dProj t u).1 = 1 ∧ (dProj t v).1 = 0) := by
        intro t ht u v huv; subst ht
        have hb := (dAdjBool_iff .topSel u v).2 huv
        clear huv; revert u v hb; decide
      exact hgen _ hs vx vy hintra
    -- Now discharge `hloc` by finite case split on `(sx, sy) : Fin 3 × Fin 3`!
    rcases hx_p : dProj (dyadKind p k cx) vx with ⟨sx, ix⟩
    rcases hy_p : dProj (dyadKind p k cx) vy with ⟨sy, iy⟩
    rw [hx_p] at hxm; rw [hy_p] at hym
    simp only [hx_p, hy_p] at hloc
    dsimp only at hxm hym
    fin_cases sx <;> fin_cases sy <;> dsimp only at hxm hym
    · -- (0, 0)
      have hne : ix ≠ iy := by simpa [dLocalProjOk] using hloc
      exact hne (hxm.symm.trans hym)
    · -- (0, 1)
      change r = ix at hxm; subst hxm
      by_cases hsh : dyadKind p k cx = .topShW1S2E2
      · have h1 : iy = r + 1 := by simpa [dLocalProjOk, hsh] using hloc
        exact hslot_props.1 hsh (hym.trans h1)
      · by_cases hpin : dyadKind p k cx = .topEndPin
        · have h1 : iy = r + 2 ∨ (r = 0 ∧ iy = 0) := by simpa [dLocalProjOk, hpin] using hloc
          rcases h1 with h1 | ⟨h1, h2⟩
          · exact (hslot_props.2.1 hpin).1 (hym.trans h1)
          · exact (hslot_props.2.1 hpin).2 ⟨h1, hym.trans h2⟩
        · by_cases hsel : dyadKind p k cx = .topSel
          · exact (hsel_no01 hsel).1 ⟨by rw [hx_p]; rfl, by rw [hy_p]; rfl⟩
          · have h1 : iy = r + 2 := by simpa [dLocalProjOk, hsh, hpin] using hloc
            exact hslot_props.2.2.1 hsh hsel (hym.trans h1)
    · -- (0, 2)
      change r = ix at hxm; subst hxm
      have h1 : iy = r + 2 := by simpa [dLocalProjOk] using hloc
      exact hslot_props.2.2.2.1 (hym.trans h1)
    · -- (1, 0)
      change r = iy at hym; subst hym
      by_cases hsh : dyadKind p k cx = .topShW1S2E2
      · have h1 : ix = r + 1 := by simpa [dLocalProjOk, hsh] using hloc
        exact hslot_props.1 hsh (hxm.trans h1)
      · by_cases hpin : dyadKind p k cx = .topEndPin
        · have h1 : ix = r + 2 ∨ (r = 0 ∧ ix = 0) := by simpa [dLocalProjOk, hpin] using hloc
          rcases h1 with h1 | ⟨h1, h2⟩
          · exact (hslot_props.2.1 hpin).1 (hxm.trans h1)
          · exact (hslot_props.2.1 hpin).2 ⟨h1, hxm.trans h2⟩
        · by_cases hsel : dyadKind p k cx = .topSel
          · exact (hsel_no01 hsel).2 ⟨by rw [hx_p]; rfl, by rw [hy_p]; rfl⟩
          · have h1 : ix = r + 2 := by simpa [dLocalProjOk, hsh, hpin] using hloc
            exact hslot_props.2.2.1 hsh hsel (hxm.trans h1)
    · -- (1, 1)
      have hne : ix ≠ iy := by simpa [dLocalProjOk] using hloc
      exact hne (hxm.symm.trans hym)
    · -- (1, 2)
      by_cases hzc : dyadKind p k cx = .topZcC
      · have h1 : ix = 2 ∧ iy = 1 := by simpa [dLocalProjOk, hzc] using hloc
        exact hslot_props.2.2.2.2.1 hzc ⟨hxm.trans h1.1, hym.trans h1.2⟩
      · by_cases hv2 : dyadKind p k cx = .topV2Zv
        · have h1 : ix = 1 ∧ iy = 2 := by simpa [dLocalProjOk, hzc, hv2] using hloc
          exact hslot_props.2.2.2.2.2 hv2 ⟨hxm.trans h1.1, hym.trans h1.2⟩
        · simp [dLocalProjOk, hzc, hv2] at hloc
    · -- (2, 0)
      change r = iy at hym; subst hym
      have h1 : ix = r + 2 := by simpa [dLocalProjOk] using hloc
      exact hslot_props.2.2.2.1 (hxm.trans h1)
    · -- (2, 1)
      by_cases hzc : dyadKind p k cx = .topZcC
      · have h1 : iy = 2 ∧ ix = 1 := by simpa [dLocalProjOk, hzc] using hloc
        exact hslot_props.2.2.2.2.1 hzc ⟨hym.trans h1.1, hxm.trans h1.2⟩
      · by_cases hv2 : dyadKind p k cx = .topV2Zv
        · have h1 : iy = 1 ∧ ix = 2 := by simpa [dLocalProjOk, hzc, hv2] using hloc
          exact hslot_props.2.2.2.2.2 hv2 ⟨hym.trans h1.1, hxm.trans h1.2⟩
        · simp [dLocalProjOk, hzc, hv2] at hloc
    · -- (2, 2)
      have hne : ix ≠ iy := by simpa [dLocalProjOk] using hloc
      exact hne (hxm.symm.trans hym)
  · exact dyadHBridge_disj p k hk hp_odd hp_lt r t hb hxm hym
  · exact dyadHBridge_disj p k hk hp_odd hp_lt r t hb hym hxm
  · exact dyadVBridge_disj p k r t vb hxm hym
  · exact dyadVBridge_disj p k r t vb hym hxm

private lemma coverSlotVal_card {k : ℕ} (s : ℕ) (top : Bool) (inA inB : Fin (2 ^ k) → Bool)
    (heq : (univ.filter fun t => inA t = true).card = (univ.filter fun t => inB t = true).card)
    (slot idx : Fin 3) :
    (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => coverSlotVal s top (inA rt.2) (inB rt.2) rt.1 slot = idx).card = 2 ^ k := by
  have hbij_id : ∀ t : Fin (2 ^ k), ∀ a : Fin 3, (univ.filter fun r : Fin 3 => r = a).card = 1 := fun _ a => by revert a; decide
  have hbij_std : ∀ (P : Fin (2 ^ k) → Bool) (t : Fin (2 ^ k)) (a : Fin 3),
      (univ.filter fun r : Fin 3 => stdVal r (P t) = a).card = 1 := fun P t a => by generalize P t = b; revert b a; decide
  have hbij_sel : ∀ (t : Fin (2 ^ k)) (a : Fin 3),
      (univ.filter fun r : Fin 3 => selVal (inA t) (inB t) r = a).card = 1 := fun t a => by
    generalize inA t = b1; generalize inB t = b2; revert b1 b2 a; decide
  unfold coverSlotVal
  split_ifs
  · exact bij_cov (fun _ r => r) hbij_id idx
  · exact bij_cov (fun t r => stdVal r (inA t)) (hbij_std inA) idx
  · exact bij_cov (fun t r => stdVal r (inA t)) (hbij_std inA) idx
  · exact bij_cov (fun t r => stdVal r (inA t)) (hbij_std inA) idx
  · exact bij_cov (fun t r => stdVal r (inA t || inB t)) (hbij_std _) idx
  · exact switch_prism_cov 1 inA inB heq idx
  · exact bij_cov (fun t r => stdVal r (inB t)) (hbij_std inB) idx
  · exact bij_cov (fun t r => selVal (inA t) (inB t) r) hbij_sel idx
  · exact bij_cov (fun t r => stdVal r (!(inA t || inB t))) (hbij_std _) idx
  · exact bij_cov (fun t r => stdVal r (inA t || inB t)) (hbij_std _) idx

private lemma disjSlotVal_card {k : ℕ} (s : ℕ) (top : Bool) (inA inB : Fin (2 ^ k) → Bool)
    (heq : (univ.filter fun t => inA t = true).card = (univ.filter fun t => inB t = true).card)
    (slot idx : Fin 3) :
    (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => disjSlotVal s top (inA rt.2) (inB rt.2) rt.1 slot = idx).card = 2 ^ k := by
  have hbij_id : ∀ t : Fin (2 ^ k), ∀ a : Fin 3, (univ.filter fun r : Fin 3 => r = a).card = 1 := fun _ a => by revert a; decide
  have hbij_std : ∀ (P : Fin (2 ^ k) → Bool) (t : Fin (2 ^ k)) (a : Fin 3),
      (univ.filter fun r : Fin 3 => stdVal r (P t) = a).card = 1 := fun P t a => by generalize P t = b; revert b a; decide
  have hbij_sh : ∀ (P : Fin (2 ^ k) → Bool) (t : Fin (2 ^ k)) (a : Fin 3),
      (univ.filter fun r : Fin 3 => shVal r (P t) = a).card = 1 := fun P t a => by generalize P t = b; revert b a; decide
  unfold disjSlotVal
  split_ifs
  · exact bij_cov (fun _ r => r) hbij_id idx
  · exact bij_cov (fun t r => stdVal r (inA t)) (hbij_std inA) idx
  · exact bij_cov (fun t r => stdVal r (inA t)) (hbij_std inA) idx
  · exact bij_cov (fun t r => stdVal r (inA t || inB t)) (hbij_std _) idx
  · exact bij_cov (fun t r => stdVal r (inA t || inB t)) (hbij_std _) idx
  · exact switch_prism_cov 0 inA inB heq idx
  · exact bij_cov (fun t r => shVal r (inB t)) (hbij_sh inB) idx
  · exact bij_cov (fun t r => stdVal r (!(inA t || inB t))) (hbij_std _) idx
  · exact bij_cov (fun _ r => r) hbij_id idx
  · exact bij_cov (fun t r => stdVal r (inA t)) (hbij_std inA) idx

private lemma stepSlotVal_card (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k)
    (isLeft : Bool) (i s : ℕ) (hi : i < k) (top : Bool) (slot idx : Fin 3) :
    (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => stepSlotVal p k isLeft i s top rt.1 rt.2 slot = idx).card = 2 ^ k := by
  let q := dyadQ p k
  have h2k_even : (2 ^ k) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  have hq_odd : q % 2 = 1 := by dsimp [q, dyadQ]; omega
  have hq_lt : q < 2 ^ k := by dsimp [q, dyadQ]; omega
  obtain ⟨_, _, hcle, hcstep⟩ := exact_dyadic_integral_counts k q hk hq_odd hq_lt
  have hbij_id : ∀ t : Fin (2 ^ k), ∀ a : Fin 3, (univ.filter fun r : Fin 3 => r = a).card = 1 := fun _ a => by revert a; decide
  have hbij_std : ∀ (P : Fin (2 ^ k) → Bool) (t : Fin (2 ^ k)) (a : Fin 3),
      (univ.filter fun r : Fin 3 => stdVal r (P t) = a).card = 1 := fun P t a => by generalize P t = b; revert b a; decide
  have hcard_lt : ∀ m ≤ 2 ^ k, (univ.filter fun t : Fin (2 ^ k) => decide (t.val < m) = true).card = m := by
    intro m hm
    have heq : (univ.filter fun t : Fin (2 ^ k) => decide (t.val < m) = true) =
        (Finset.range m).attach.map ⟨fun ⟨a, ha⟩ => ⟨a, lt_of_lt_of_le (Finset.mem_range.1 ha) hm⟩,
          fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext ⟨t, ht⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map, Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨t, h, rfl⟩, fun ⟨a, ha, h⟩ => by have : a = t := congrArg Fin.val h; omega⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard_Ico : ∀ a b, a ≤ b → b ≤ 2 ^ k →
      (univ.filter fun t : Fin (2 ^ k) => decide (a ≤ t.val ∧ t.val < b) = true).card = b - a := by
    intro a b hab hb
    have hdisj : Disjoint
        (univ.filter fun t : Fin (2 ^ k) => decide (t.val < a) = true)
        (univ.filter fun t : Fin (2 ^ k) => decide (a ≤ t.val ∧ t.val < b) = true) := by
      rw [Finset.disjoint_filter]; intro t _ h1 h2; simp only [decide_eq_true_eq] at h1 h2; omega
    have hunion : (univ.filter fun t : Fin (2 ^ k) => decide (t.val < a) = true) ∪
        (univ.filter fun t : Fin (2 ^ k) => decide (a ≤ t.val ∧ t.val < b) = true) =
        (univ.filter fun t : Fin (2 ^ k) => decide (t.val < b) = true) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; omega
    have h1 := hcard_lt a (le_trans hab hb)
    have h2 := hcard_lt b hb
    have h3 := Finset.card_union_of_disjoint hdisj
    rw [hunion, h1, h2] at h3; omega
  have hcard_ge : ∀ a ≤ 2 ^ k,
      (univ.filter fun t : Fin (2 ^ k) => decide (a ≤ t.val) = true).card = 2 ^ k - a := by
    intro a ha
    have h := hcard_Ico a (2 ^ k) ha le_rfl
    convert h using 2; ext t; simp
  unfold stepSlotVal
  by_cases hsl : slot = 0
  · simp only [hsl, ↓reduceIte]; exact bij_cov (fun _ r => r) hbij_id idx
  · simp only [hsl, ↓reduceIte]
    by_cases hb : dyadicStepBit (dyadQ p k) k i = 0
    · simp only [hb, ↓reduceIte]
      have hci1 : dyadicCount q k (i + 1) = 2 * dyadicCount q k i := by
        change 2 * dyadicCount q k i - dyadicStepBit (dyadQ p k) k i * 2 ^ k = _; rw [hb]; simp
      have hci1_le : dyadicCount q k (i + 1) ≤ 2 ^ k := hcle (i + 1) (by omega)
      have hci_le : dyadicCount q k i ≤ 2 ^ k := hcle i (by omega)
      have heqAB : (univ.filter fun t : Fin (2 ^ k) => decide (t.val < dyadicCount (dyadQ p k) k i) = true).card =
          (univ.filter fun t : Fin (2 ^ k) => decide (dyadicCount (dyadQ p k) k i ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k (i + 1)) = true).card := by
        dsimp [q] at hci1 hci1_le hci_le
        rw [hcard_lt _ hci_le, hcard_Ico _ _ (by omega) hci1_le]; omega
      by_cases hs4 : s < 4
      · cases isLeft
        · simp only [hs4, Bool.false_eq_true, ↓reduceIte]
          exact disjSlotVal_card s top _ _ heqAB slot idx
        · simp only [hs4, ↓reduceIte]
          exact coverSlotVal_card s top _ _ heqAB slot idx
      · by_cases hs4e : s = 4
        · simp only [hs4e, ↓reduceIte]
          exact bij_cov (fun t r => stdVal r (decide (t.val < dyadicCount (dyadQ p k) k (i + 1)))) (hbij_std _) idx
        · simp only [hs4, hs4e, ↓reduceIte]
          exact bij_cov (fun t r => stdVal r (decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val))) (hbij_std _) idx
    · simp only [hb, ↓reduceIte]
      have hb1 : dyadicStepBit (dyadQ p k) k i = 1 := by
        have : dyadicStepBit (dyadQ p k) k i = 0 ∨ dyadicStepBit (dyadQ p k) k i = 1 := by unfold dyadicStepBit; split_ifs <;> omega
        omega
      have hci1 : dyadicCount q k (i + 1) = 2 * dyadicCount q k i - 2 ^ k := by
        change 2 * dyadicCount q k i - dyadicStepBit (dyadQ p k) k i * 2 ^ k = _; rw [hb1, one_mul]
      have hci_ge : 2 ^ k ≤ 2 * dyadicCount q k i := by have := hcstep i hi; dsimp [q] at this; rw [hb1, one_mul] at this; exact this
      have hci_le : dyadicCount q k i ≤ 2 ^ k := hcle i (by omega)
      have heqAB : (univ.filter fun t : Fin (2 ^ k) => decide (dyadicCount (dyadQ p k) k i ≤ t.val) = true).card =
          (univ.filter fun t : Fin (2 ^ k) => decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val ∧ t.val < dyadicCount (dyadQ p k) k i) = true).card := by
        dsimp [q] at hci1 hci_ge hci_le
        rw [hcard_ge _ hci_le, hcard_Ico _ _ (by omega) hci_le]; omega
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte]
        exact bij_cov (fun t r => stdVal r (decide (t.val < dyadicCount (dyadQ p k) k i))) (hbij_std _) idx
      · by_cases hs5 : s = 5
        · simp only [hs5, ↓reduceIte]
          exact bij_cov (fun t r => stdVal r (decide (dyadicCount (dyadQ p k) k (i + 1) ≤ t.val))) (hbij_std _) idx
        · cases isLeft
          · simp only [hs0, hs5, Bool.false_eq_true, ↓reduceIte]
            exact coverSlotVal_card (s - 1) top _ _ heqAB slot idx
          · simp only [hs0, hs5, ↓reduceIte]
            exact disjSlotVal_card (s - 1) top _ _ heqAB slot idx

/-- **Explicit scale-`2 ^ k` integral optimal coloring** of `planarDyadicGraph p k`! -/
def planarDyadicInt (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k) :
    IntColoring (planarDyadicGraph p k) 3 (2 ^ k) where
  w I := (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => dyadTrialSet p k rt.1 rt.2 = I).card
  indep I hI := by
    obtain ⟨rt, hrt⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hI)
    exact (Finset.mem_filter.1 hrt).2 ▸ dyadTrialSet_indep p k hk hp_odd hp_lt rt.1 rt.2
  total := by
    have hsum : ∑ I : Finset (DyadVert p k),
        (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => dyadTrialSet p k rt.1 rt.2 = I).card =
        (univ : Finset (Fin 3 × Fin (2 ^ k))).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext rt; simp
      · intro I1 _ I2 _ hne; exact Finset.disjoint_filter.2 fun rt _ h1 h2 => hne (h1.symm.trans h2)
    rw [hsum]; simp
  cover x := by
    have hsum : ∑ I ∈ univ.filter (fun I : Finset (DyadVert p k) => x ∈ I),
        (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => dyadTrialSet p k rt.1 rt.2 = I).card =
        (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => x ∈ dyadTrialSet p k rt.1 rt.2).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext rt
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h1, h2⟩ => h2.symm ▸ h1, fun h => ⟨dyadTrialSet p k rt.1 rt.2, h, rfl⟩⟩
      · intro I1 _ I2 _ hne; exact Finset.disjoint_filter.2 fun rt _ h1 h2 => hne (h1.symm.trans h2)
    rw [hsum]
    have hmem_iff : ∀ rt : Fin 3 × Fin (2 ^ k),
        x ∈ dyadTrialSet p k rt.1 rt.2 ↔
        cellSlotVal p k x.1 rt.1 rt.2 (dProj (dyadKind p k x.1) x.2).1 = (dProj (dyadKind p k x.1) x.2).2 := by
      intro rt; simp [dyadTrialSet]
    simp_rw [hmem_iff]
    apply le_of_eq; symm
    set slot := (dProj (dyadKind p k x.1) x.2).1
    set idx := (dProj (dyadKind p k x.1) x.2).2
    have hbij_id : ∀ t : Fin (2 ^ k), ∀ a : Fin 3, (univ.filter fun r : Fin 3 => r = a).card = 1 := fun _ a => by revert a; decide
    have hbij_std : ∀ (P : Fin (2 ^ k) → Bool) (t : Fin (2 ^ k)) (a : Fin 3),
        (univ.filter fun r : Fin 3 => stdVal r (P t) = a).card = 1 := fun P t a => by generalize P t = b; revert b a; decide
    unfold cellSlotVal
    by_cases hsl : slot = 0
    · simp only [hsl, ↓reduceIte]; exact bij_cov (fun _ r => r) hbij_id idx
    · simp only [hsl, ↓reduceIte]
      by_cases h0 : x.1.1.val = 0
      · simp only [h0, ↓reduceIte]; exact bij_cov (fun _ r => stdVal r true) (hbij_std _) idx
      · by_cases hltC : x.1.1.val < 6 * k + 1
        · simp only [h0, hltC, ↓reduceIte]; exact stepSlotVal_card p k hk hp_odd hp_lt true _ _ (by omega) x.1.2 slot idx
        · by_cases heqC : x.1.1.val = 6 * k + 1
          · simp only [h0, hltC, ↓reduceIte]; simp only [heqC, ↓reduceIte]
            exact bij_cov (fun t r => stdVal r (decide (dyadQ p k ≤ t.val))) (hbij_std _) idx
          · by_cases hlt122 : x.1.1.val < 12 * k + 2
            · simp only [h0, hltC, heqC, hlt122, ↓reduceIte]; exact stepSlotVal_card p k hk hp_odd hp_lt false _ _ (by omega) x.1.2 slot idx
            · by_cases heq122 : x.1.1.val = 12 * k + 2
              · simp only [h0, hltC, heqC, hlt122, ↓reduceIte]; simp only [heq122, ↓reduceIte]
                exact bij_cov (fun _ r => stdVal r true) (hbij_std _) idx
              · simp only [h0, hltC, heqC, hlt122, heq122, ↓reduceIte]; exact bij_cov (fun _ r => r) hbij_id idx

/-- Exact event count of `planarDyadicInt`: `intEvent = p`! -/
theorem planarDyadicInt_event (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k) :
    intEvent (planarDyadicInt p k hk hp_odd hp_lt).w {dyadVetoU p k} {dyadVetoV p k} = p := by
  unfold intEvent planarDyadicInt
  dsimp only
  have hsum : ∑ I ∈ univ.filter (fun I : Finset (DyadVert p k) => MeetsBoth {dyadVetoU p k} {dyadVetoV p k} I),
      (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => dyadTrialSet p k rt.1 rt.2 = I).card =
      (univ.filter fun rt : Fin 3 × Fin (2 ^ k) => MeetsBoth {dyadVetoU p k} {dyadVetoV p k} (dyadTrialSet p k rt.1 rt.2)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext rt
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h1, h2⟩ => h2.symm ▸ h1, fun h => ⟨dyadTrialSet p k rt.1 rt.2, h, rfl⟩⟩
    · intro I1 _ I2 _ hne; exact Finset.disjoint_filter.2 fun rt _ h1 h2 => hne (h1.symm.trans h2)
  rw [hsum]
  have hU_proj : dProj (dyadKind p k (dyadVetoU p k).1) (dyadVetoU p k).2 = (0, 0) := by
    have hgen : ∀ (t : DyadTile) (ht : t = .dyadTopU0), dProj t (ht.symm ▸ dyadTopU0_vetoU) = (0, 0) := fun t ht => by
      subst ht; decide
    exact hgen _ (dyadKind_vetoCell p k)
  have hV_proj : dProj (dyadKind p k (dyadVetoV p k).1) (dyadVetoV p k).2 = (1, 1) := by
    have hgen : ∀ (t : DyadTile) (ht : t = .dyadTopU0), dProj t (ht.symm ▸ dyadTopU0_vetoV) = (1, 1) := fun t ht => by
      subst ht; decide
    exact hgen _ (dyadKind_vetoCell p k)
  have hV_val : ∀ r t, cellSlotVal p k (dyadVetoV p k).1 r t 1 = stdVal r (decide (dyadQ p k ≤ t.val)) := by
    intro r t; unfold cellSlotVal dyadVetoV dyadVetoCell; simp
  have hfilt : (univ.filter fun rt : Fin 3 × Fin (2 ^ k) =>
        MeetsBoth {dyadVetoU p k} {dyadVetoV p k} (dyadTrialSet p k rt.1 rt.2)) =
      (Finset.range p).attach.map
        ⟨fun ⟨a, ha⟩ => (0, ⟨dyadQ p k + a, by have := Finset.mem_range.1 ha; dsimp [dyadQ]; omega⟩),
          fun ⟨a, _⟩ ⟨b, _⟩ h => by
            have hval : dyadQ p k + a = dyadQ p k + b :=
              congrArg (fun x : Fin 3 × Fin (2 ^ k) => x.2.val) h
            exact Subtype.ext (Nat.add_left_cancel hval)⟩ := by
    ext ⟨r, t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MeetsBoth, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_singleton, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    have hiffU : (∃ x, x ∈ dyadTrialSet p k r t ∧ x = dyadVetoU p k) ↔ r = 0 := by
      simp only [exists_eq_right, dyadTrialSet, Finset.mem_filter, Finset.mem_univ, true_and, hU_proj]
      rfl
    have hiffV : (∃ x, x ∈ dyadTrialSet p k r t ∧ x = dyadVetoV p k) ↔ stdVal r (decide (dyadQ p k ≤ t.val)) = 1 := by
      simp only [exists_eq_right, dyadTrialSet, Finset.mem_filter, Finset.mem_univ, true_and, hV_proj, hV_val]
    rw [hiffU, hiffV]
    constructor
    · rintro ⟨hr0, hst⟩
      subst hr0
      have hge : dyadQ p k ≤ t.val := by
        by_contra hlt; simp [hlt, stdVal] at hst
      refine ⟨t.val - dyadQ p k, ?_, ?_⟩
      · have := t.isLt; dsimp [dyadQ] at hge ⊢; omega
      · exact Prod.ext rfl (Fin.ext (show dyadQ p k + (t.val - dyadQ p k) = t.val by omega))
    · rintro ⟨a, _, h⟩
      have hr0 : r = 0 := (congrArg Prod.fst h).symm
      have ht : t.val = dyadQ p k + a := (congrArg (fun x : Fin 3 × Fin (2 ^ k) => x.2.val) h).symm
      subst hr0
      refine ⟨rfl, ?_⟩
      have hge : dyadQ p k ≤ t.val := by omega
      simp [hge, stdVal]
  rw [hfilt, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- `χ_f(planarDyadicGraph p k) = 3`. -/
theorem planarDyadicGraph_chi_eq_three (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k) :
    fracChromaticNumber (planarDyadicGraph p k) = 3 := by
  have hs : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : fracChromaticNumber (planarDyadicGraph p k) ≤ 3 := by
    have := fracChromaticNumber_le (IntColoring.toFrac hs (planarDyadicInt p k hk hp_odd hp_lt))
    rwa [IntColoring.toFrac_weight] at this
  have hge : (3 : ℝ) ≤ fracChromaticNumber (planarDyadicGraph p k) := by
    let emb : Fin 3 ↪ DyadVert p k :=
      ⟨globalR p k, fun a b h => by
        by_contra hne
        exact (planarDyadicGraph p k).ne_of_adj (globalR_tri p k a b hne) h⟩
    let S : Finset (DyadVert p k) := univ.map emb
    have hcl : (planarDyadicGraph p k).IsClique (S : Set (DyadVert p k)) := by
      intro x hx y hy hxy
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hy) with ⟨b, _, rfl⟩
      exact globalR_tri p k a b (fun h => hxy (congrArg emb h))
    have hcard := card_le_fracChromaticNumber_of_isClique hcl
    simp [S] at hcard; exact hcard
  exact le_antisymm hle hge

/-! ### Part 7: Master End-to-End Exact Dyadic Planar Forcing Theorem -/

/-- **Complete end-to-end exact dyadic planar forcing theorem** (`Proposition~\ref{planar-exact-dyadic}`):
for EVERY `k ≥ 1` and EVERY odd `p < 2 ^ k`, the explicit graph `planarDyadicGraph p k` satisfies:
1. Genuine `ℝ²` straight-line planarity WITH the marked edge `edge vetoU vetoV` included;
2. Linear vertex count `|V| ≤ 1050 * (k + 1)`;
3. `χ_f(planarDyadicGraph p k) = 3`;
4. Explicit scale-`2 ^ k` integral optimal coloring realizing exact event count `p`;
5. Every weight-3 fractional coloring `f` has `eventMass f.w {vetoU} {vetoV} = (p : ℝ) / 2 ^ k`
   identically on the entire optimal face! -/
theorem planarDyadicGraph_exact_forcing (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k) :
    IsPlanar (planarDyadicGraph p k ⊔ edge (dyadVetoU p k) (dyadVetoV p k)) ∧
    Fintype.card (DyadVert p k) ≤ 1050 * (k + 1) ∧
    fracChromaticNumber (planarDyadicGraph p k) = 3 ∧
    intEvent (planarDyadicInt p k hk hp_odd hp_lt).w {dyadVetoU p k} {dyadVetoV p k} = p ∧
    ∀ f : FracColoring (planarDyadicGraph p k), f.weight = 3 →
      eventMass f.w {dyadVetoU p k} {dyadVetoV p k} = (p : ℝ) / (2 : ℝ) ^ k :=
  ⟨planarDyadicGraphPlus_isPlanar p k,
   planarDyadicGraph_card_le p k,
   planarDyadicGraph_chi_eq_three p k hk hp_odd hp_lt,
   planarDyadicInt_event p k hk hp_odd hp_lt,
   fun f hw => planarDyadicGraph_exact_sound p k hk hp_odd hp_lt f hw⟩

end PlanarExactDyadicEmbed

end FracDenom
