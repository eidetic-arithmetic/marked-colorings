/-
Simultaneous general-drawing planarization via `X_25` + skinny `δ`-diamonds
(`Proposition~\ref{planar-crossover}`):

Given ANY finite graph `G` with a `GeneralDrawing D` having `c` pairwise edge crossings:
* `planarizeGraph D`: replaces ALL `c` crossings simultaneously by vertex-disjoint copies of
  `X_25` chained along each crossed edge by 2-vertex diamonds and a final conflict edge, on
  EXACTLY `|V| + 29 * c` vertices (`planarizeGraph_card`).
* `planarizeGraph_isPlanar`: genuine `ℝ²` straight-line planarity via affine `x25BoxCoords`
  copies inside `D(q_c, ε)` and skinny `δ`-diamonds along every uncrossed subsegment.
* `planarizeGraph_tri_covered`: triangle coverage is preserved whenever every original vertex
  lies in an uncrossed triangle of `D`.
* `planarizeGraph_sound`: every weight-3 fractional coloring of `planarizeGraph D` restricts to
  a weight-3 fractional coloring of `G` with identical joint event masses on `V`.
* `planarizeGraph_lift_real`: every weight-3 fractional coloring of `G` lifts simultaneously
  across ALL `c` crossings (via `Fintype.prod_sum` product coupling) to a weight-3 fractional
  coloring of `planarizeGraph D` with identical joint event masses on `V`.
* `planarizeGraph_lift_int`: every scale-`s` integral optimal coloring `IntColoring G 3 s`
  lifts simultaneously across ALL `c` crossings (via `Fin (3 * s)` trial unrolling) to an
  `IntColoring (planarizeGraph D) 3 s` at the EXACT same scale `s` with identical event counts!
-/
import FracDenom.PlanarCrossoverGeom
import FracDenom.PlanarExactDyadicEmbed

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace FracDenom

open PlanarEmbed PlanarCrossover PlanarDeg4 PlanarDeg4Embed PlanarCrossoverGeom

namespace PlanarCrossoverEmbed

section SimultaneousPlanarization

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Part 1: Canonical directed edges, crossings, and ordering along each edge -/

/-- Canonical rank on `V` used to orient each undirected edge once. -/
noncomputable def vRank (V : Type) [Fintype V] : V ≃ Fin (Fintype.card V) :=
  Fintype.equivFin V

/-- Canonically oriented edges `(u, v)` (`vRank u < vRank v`) of `G`. -/
def DirEdge (G : SimpleGraph V) :=
  { p : V × V // G.Adj p.1 p.2 ∧ (vRank V p.1).val < (vRank V p.2).val }

noncomputable instance (G : SimpleGraph V) : Fintype (DirEdge G) := by
  classical unfold DirEdge; infer_instance

instance (G : SimpleGraph V) : DecidableEq (DirEdge G) := by
  unfold DirEdge; infer_instance

def DisjDirEdges {G : SimpleGraph V} (e1 e2 : DirEdge G) : Prop :=
  e1.1.1 ≠ e2.1.1 ∧ e1.1.1 ≠ e2.1.2 ∧ e1.1.2 ≠ e2.1.1 ∧ e1.1.2 ≠ e2.1.2

def DirEdgesCross {G : SimpleGraph V} (D : GeneralDrawing G) (e1 e2 : DirEdge G) : Prop :=
  DisjDirEdges e1 e2 ∧
    ¬ Disjoint (ClosedSeg (D.pos e1.1.1) (D.pos e1.1.2))
               (ClosedSeg (D.pos e2.1.1) (D.pos e2.1.2))

noncomputable def eRank (G : SimpleGraph V) : DirEdge G ≃ Fin (Fintype.card (DirEdge G)) :=
  Fintype.equivFin (DirEdge G)

/-- Unordered crossing pairs of `D` represented canonically as `(e1, e2)` with `eRank e1 < eRank e2`. -/
def Crossing {G : SimpleGraph V} (D : GeneralDrawing G) :=
  { p : DirEdge G × DirEdge G //
      (eRank G p.1).val < (eRank G p.2).val ∧ DirEdgesCross D p.1 p.2 }

noncomputable instance {G : SimpleGraph V} (D : GeneralDrawing G) : Fintype (Crossing D) := by
  classical unfold Crossing; infer_instance

instance {G : SimpleGraph V} (D : GeneralDrawing G) : DecidableEq (Crossing D) := by
  unfold Crossing; infer_instance

lemma crossing_exists_pt {G : SimpleGraph V} (D : GeneralDrawing G) (c : Crossing D) :
    ∃ (q : ℝ × ℝ) (t1 t2 : ℝ),
      0 < t1 ∧ t1 < 1 ∧ 0 < t2 ∧ t2 < 1 ∧
      segPoint (D.pos c.1.1.1.1) (D.pos c.1.1.1.2) t1 = q ∧
      segPoint (D.pos c.1.2.1.1) (D.pos c.1.2.1.2) t2 = q := by
  have hnd := c.2.2.2
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨q, hq1, hq2⟩ := hnd
  obtain ⟨_, t1, t2, ht10, ht11, ht20, ht21, h1, h2⟩ :=
    D.crossing_interior_transverse c.1.1.2.1 c.1.2.2.1
      c.2.2.1.1 c.2.2.1.2.1 c.2.2.1.2.2.1 c.2.2.1.2.2.2 hq1 hq2
  exact ⟨q, t1, t2, ht10, ht11, ht20, ht21, h1, h2⟩

noncomputable def crossPt {G : SimpleGraph V} (D : GeneralDrawing G) (c : Crossing D) : ℝ × ℝ :=
  Classical.choose (crossing_exists_pt D c)

noncomputable def crossT1 {G : SimpleGraph V} (D : GeneralDrawing G) (c : Crossing D) : ℝ :=
  Classical.choose (Classical.choose_spec (crossing_exists_pt D c))

noncomputable def crossT2 {G : SimpleGraph V} (D : GeneralDrawing G) (c : Crossing D) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (crossing_exists_pt D c)))

lemma crossPt_spec {G : SimpleGraph V} (D : GeneralDrawing G) (c : Crossing D) :
    0 < crossT1 D c ∧ crossT1 D c < 1 ∧ 0 < crossT2 D c ∧ crossT2 D c < 1 ∧
    segPoint (D.pos c.1.1.1.1) (D.pos c.1.1.1.2) (crossT1 D c) = crossPt D c ∧
    segPoint (D.pos c.1.2.1.1) (D.pos c.1.2.1.2) (crossT2 D c) = crossPt D c :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (crossing_exists_pt D c)))

lemma crossPt_det_ne_zero {G : SimpleGraph V} (D : GeneralDrawing G) (c : Crossing D) :
    let d1 := D.pos c.1.1.1.2 - D.pos c.1.1.1.1
    let d2 := D.pos c.1.2.1.2 - D.pos c.1.2.1.1
    d1.1 * d2.2 - d1.2 * d2.1 ≠ 0 := by
  have hs := crossPt_spec D c
  exact (D.crossing_interior_transverse c.1.1.2.1 c.1.2.2.1
    c.2.2.1.1 c.2.2.1.2.1 c.2.2.1.2.2.1 c.2.2.1.2.2.2
    ⟨crossT1 D c, hs.1.le, hs.2.1.le, hs.2.2.2.2.1.symm⟩
    ⟨crossT2 D c, hs.2.2.1.le, hs.2.2.2.1.le, hs.2.2.2.2.2.symm⟩).1

/-- Distinct crossings have strictly distinct intersection points `crossPt D c1 ≠ crossPt D c2`! -/
lemma crossPt_injective {G : SimpleGraph V} (D : GeneralDrawing G) :
    Function.Injective (crossPt D) := by
  intro c1 c2 hEq
  by_contra hne
  have hs1 := crossPt_spec D c1
  have hs2 := crossPt_spec D c2
  set q := crossPt D c1
  have hmem : ∀ (e : DirEdge G),
      (e = c1.1.1 ∨ e = c1.1.2 ∨ e = c2.1.1 ∨ e = c2.1.2) →
      q ∈ ClosedSeg (D.pos e.1.1) (D.pos e.1.2) := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨crossT1 D c1, hs1.1.le, hs1.2.1.le, hs1.2.2.2.2.1.symm⟩
    · exact ⟨crossT2 D c1, hs1.2.2.1.le, hs1.2.2.2.1.le, hs1.2.2.2.2.2.symm⟩
    · exact ⟨crossT1 D c2, hs2.1.le, hs2.2.1.le, hEq.trans hs2.2.2.2.2.1.symm⟩
    · exact ⟨crossT2 D c2, hs2.2.2.1.le, hs2.2.2.2.1.le, hEq.trans hs2.2.2.2.2.2.symm⟩
  -- Helper: two distinct edges sharing a vertex `w` meet ONLY at `D.pos w`!
  have hshare_eq : ∀ (a b d : V), a ≠ b → a ≠ d → b ≠ d →
      q ∈ ClosedSeg (D.pos a) (D.pos b) → q ∈ ClosedSeg (D.pos a) (D.pos d) → q = D.pos a := by
    intro a b d hab had hbd ⟨t1, _, _, h1⟩ ⟨t2, _, _, h2⟩
    by_cases ht1 : t1 = 0
    · rw [h1, ht1]; unfold segPoint; ext <;> ring
    · exfalso; apply D.noncollinear a b d hab had hbd
      have hx := congrArg Prod.fst (h1.symm.trans h2)
      have hy := congrArg Prod.snd (h1.symm.trans h2)
      unfold segPoint at hx hy; dsimp only at hx hy
      have hcr : t1 * crossR (D.pos a) (D.pos b) (D.pos d) = 0 := by
        unfold crossR
        -- If `t2 = 0`, `q = pos a`, contradicting `t1 ≠ 0` since `pos a ≠ pos b`!
        by_cases ht2 : t2 = 0
        · exfalso
          rw [ht2] at hx hy
          have hba : D.pos b = D.pos a := Prod.ext
            (by have : t1 * ((D.pos b).1 - (D.pos a).1) = 0 := by linarith
                linarith [(mul_eq_zero.1 this).resolve_left ht1])
            (by have : t1 * ((D.pos b).2 - (D.pos a).2) = 0 := by linarith
                linarith [(mul_eq_zero.1 this).resolve_left ht1])
          exact hab (D.inj hba.symm)
        · have hmul : t2 * (t1 * (((D.pos b).1 - (D.pos a).1) * ((D.pos d).2 - (D.pos a).2) -
              ((D.pos b).2 - (D.pos a).2) * ((D.pos d).1 - (D.pos a).1))) = 0 := by
            linear_combination ((D.pos b).2 - (D.pos a).2) * t1 * hx -
              ((D.pos b).1 - (D.pos a).1) * t1 * hy
          exact (mul_eq_zero.1 hmul).resolve_left ht2
      exact (mul_eq_zero.1 hcr).resolve_left ht1
  -- Helper: `q` is NEVER equal to `D.pos w` for any vertex `w`!
  have hq_ne_vert : ∀ w : V, q ≠ D.pos w := by
    intro w hqw
    by_cases h1 : w = c1.1.1.1.1 ∨ w = c1.1.1.1.2
    · rcases h1 with rfl | rfl
      · exact D.no_vert_on_edge c1.1.2.2.1 c1.2.2.1.1 c1.2.2.1.2.1 (hqw ▸ hmem c1.1.2 (Or.inr (Or.inl rfl)))
      · exact D.no_vert_on_edge c1.1.2.2.1 c1.2.2.1.2.2.1 c1.2.2.1.2.2.2 (hqw ▸ hmem c1.1.2 (Or.inr (Or.inl rfl)))
    · push Not at h1
      exact D.no_vert_on_edge c1.1.1.2.1 h1.1 h1.2 (hqw ▸ hmem c1.1.1 (Or.inl rfl))
  -- Therefore NO two distinct edges among `{c1.1.1, c1.1.2, c2.1.1, c2.1.2}` can share a vertex!
  have hdisj_of_ne : ∀ (e a : DirEdge G),
      (e = c1.1.1 ∨ e = c1.1.2 ∨ e = c2.1.1 ∨ e = c2.1.2) →
      (a = c1.1.1 ∨ a = c1.1.2 ∨ a = c2.1.1 ∨ a = c2.1.2) →
      e ≠ a → DisjDirEdges e a := by
    intro e a he ha hea
    have hme := hmem e he; have hma := hmem a ha
    have hne_e : e.1.1 ≠ e.1.2 := G.ne_of_adj e.2.1
    have hne_a : a.1.1 ≠ a.1.2 := G.ne_of_adj a.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hne2 : e.1.2 ≠ a.1.2 := fun h2 => hea (Subtype.ext (Prod.ext h h2))
      exact hq_ne_vert e.1.1 (hshare_eq e.1.1 e.1.2 a.1.2 hne_e (h ▸ hne_a) hne2 hme (h ▸ hma))
    · intro h
      have hne2 : e.1.2 ≠ a.1.1 := fun h2 => by
        have hlt1 := e.2.2; have hlt2 := a.2.2; rw [h, h2] at hlt1; omega
      exact hq_ne_vert e.1.1 (hshare_eq e.1.1 e.1.2 a.1.1 hne_e (h ▸ hne_a.symm) hne2 hme (h ▸ ClosedSeg_symm hma))
    · intro h
      have hne2 : e.1.1 ≠ a.1.2 := fun h2 => by
        have hlt1 := e.2.2; have hlt2 := a.2.2; rw [h, h2] at hlt1; omega
      exact hq_ne_vert e.1.2 (hshare_eq e.1.2 e.1.1 a.1.2 hne_e.symm (h ▸ hne_a) hne2 (ClosedSeg_symm hme) (h ▸ hma))
    · intro h
      have hne2 : e.1.1 ≠ a.1.1 := fun h2 => hea (Subtype.ext (Prod.ext h2 h))
      exact hq_ne_vert e.1.2 (hshare_eq e.1.2 e.1.1 a.1.1 hne_e.symm (h ▸ hne_a.symm) hne2 (ClosedSeg_symm hme) (h ▸ ClosedSeg_symm hma))
  -- Since `c1 ≠ c2`, one of `c2.1.1, c2.1.2` is distinct from BOTH `c1.1.1` and `c1.1.2`!
  have hthird : ∃ e3 : DirEdge G, (e3 = c2.1.1 ∨ e3 = c2.1.2) ∧ e3 ≠ c1.1.1 ∧ e3 ≠ c1.1.2 := by
    by_cases h1 : c2.1.1 = c1.1.1
    · refine ⟨c2.1.2, Or.inr rfl, ?_, ?_⟩
      · intro h; have := c2.2.1; rw [h1, h] at this; omega
      · intro h; exact hne (Subtype.ext (Prod.ext h1.symm h.symm))
    · by_cases h2 : c2.1.1 = c1.1.2
      · refine ⟨c2.1.2, Or.inr rfl, ?_, ?_⟩
        · intro h; have h1' := c1.2.1; have h2' := c2.2.1; rw [h2, h] at h2'; omega
        · intro h; have := c2.2.1; rw [h2, h] at this; omega
      · exact ⟨c2.1.1, Or.inl rfl, h1, h2⟩
  obtain ⟨e3, he3_mem, h31, h32⟩ := hthird
  have he3_in : e3 = c1.1.1 ∨ e3 = c1.1.2 ∨ e3 = c2.1.1 ∨ e3 = c2.1.2 := by
    rcases he3_mem with h | h <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
  have hd13 := hdisj_of_ne c1.1.1 e3 (Or.inl rfl) he3_in h31.symm
  have hd23 := hdisj_of_ne c1.1.2 e3 (Or.inr (Or.inl rfl)) he3_in h32.symm
  have hset : ∀ {a b : DirEdge G}, DisjDirEdges a b → ({a.1.1, a.1.2} : Set V) ∩ {b.1.1, b.1.2} = ∅ := by
    intro a b hd
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx => by
      rcases hx.1 with rfl | rfl <;> rcases hx.2 with h | h
      · exact hd.1 h
      · exact hd.2.1 h
      · exact hd.2.2.1 h
      · exact hd.2.2.2 h
  exact D.no_triple _ _ _ _ _ _ c1.1.1.2.1 c1.1.2.2.1 e3.2.1
    (hset c1.2.2.1) (hset hd13) (hset hd23) q
    (hmem c1.1.1 (Or.inl rfl)) (hmem c1.1.2 (Or.inr (Or.inl rfl))) (hmem e3 he3_in)

/-- Crossings incident to a canonical edge `e : DirEdge G`. -/
noncomputable def edgeCrossings {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G) :
    Finset (Crossing D) := by
  classical exact Finset.univ.filter fun c => c.1.1 = e ∨ c.1.2 = e

/-- Which side (`0` or `1`) of crossing `c` is edge `e`. -/
def sideOn {G : SimpleGraph V} {D : GeneralDrawing G} (e : DirEdge G) (c : Crossing D) : Fin 2 :=
  if c.1.1 = e then 0 else 1

/-- Position parameter `t ∈ (0, 1)` of crossing `c` along edge `e`. -/
noncomputable def paramOn {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G)
    (c : Crossing D) : ℝ :=
  if c.1.1 = e then crossT1 D c else crossT2 D c

lemma paramOn_spec {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G)
    {c : Crossing D} (hc : c ∈ edgeCrossings D e) :
    0 < paramOn D e c ∧ paramOn D e c < 1 ∧
    segPoint (D.pos e.1.1) (D.pos e.1.2) (paramOn D e c) = crossPt D c := by
  classical
  have hm : c.1.1 = e ∨ c.1.2 = e := (Finset.mem_filter.1 hc).2
  have hs := crossPt_spec D c
  unfold paramOn
  split_ifs with h1
  · subst h1; exact ⟨hs.1, hs.2.1, hs.2.2.2.2.1⟩
  · have h2 : c.1.2 = e := hm.resolve_left h1
    subst h2; exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2⟩

lemma paramOn_injOn {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G) :
    Set.InjOn (paramOn D e) (edgeCrossings D e : Set (Crossing D)) := by
  intro c1 hc1 c2 hc2 hEq
  have hs1 := paramOn_spec D e (Finset.mem_coe.1 hc1)
  have hs2 := paramOn_spec D e (Finset.mem_coe.1 hc2)
  exact crossPt_injective D (hs1.2.2.symm.trans ((congrArg (segPoint (D.pos e.1.1) (D.pos e.1.2)) hEq).trans hs2.2.2))

/-- Sorted bijection `Fin (edgeCrossings D e).card ≃ { c // c ∈ edgeCrossings D e }` ordered by
strictly increasing parameter `paramOn D e`. -/
noncomputable def ordC {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G) :
    Fin (edgeCrossings D e).card ≃ { c : Crossing D // c ∈ edgeCrossings D e } := by
  classical
  let S : Finset ℝ := (edgeCrossings D e).image (paramOn D e)
  have hScard : S.card = (edgeCrossings D e).card :=
    Finset.card_image_of_injOn (paramOn_injOn D e)
  let ord : Fin (edgeCrossings D e).card ↪o ℝ := S.orderEmbOfFin hScard
  have hsurj : ∀ j : Fin (edgeCrossings D e).card,
      ∃ c : { c : Crossing D // c ∈ edgeCrossings D e }, paramOn D e c.1 = ord j := by
    intro j
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem hScard j)
    exact ⟨⟨c, hc⟩, hce⟩
  let toFun : Fin (edgeCrossings D e).card → { c : Crossing D // c ∈ edgeCrossings D e } :=
    fun j => Classical.choose (hsurj j)
  have hto_param : ∀ j, paramOn D e (toFun j).1 = ord j := fun j => Classical.choose_spec (hsurj j)
  have hto_inj : Function.Injective toFun := fun j1 j2 h =>
    ord.injective ((hto_param j1).symm.trans ((congrArg (fun x : { c // c ∈ edgeCrossings D e } => paramOn D e x.1) h).trans (hto_param j2)))
  have hto_bij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).2 ⟨hto_inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩
  exact Equiv.ofBijective toFun hto_bij

lemma ordC_strictMono {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G) :
    StrictMono (fun j : Fin (edgeCrossings D e).card => paramOn D e (ordC D e j).1) := by
  intro j1 j2 hlt
  classical
  -- Unfold `ordC` to compare via `orderEmbOfFin.strictMono`.
  unfold ordC
  dsimp only [Equiv.ofBijective_apply]
  have h1 := Classical.choose_spec (show ∃ c : { c : Crossing D // c ∈ edgeCrossings D e },
    paramOn D e c.1 = ((edgeCrossings D e).image (paramOn D e)).orderEmbOfFin
      (Finset.card_image_of_injOn (paramOn_injOn D e)) j1 from by
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 (((edgeCrossings D e).image (paramOn D e)).orderEmbOfFin_mem
      (Finset.card_image_of_injOn (paramOn_injOn D e)) j1)
    exact ⟨⟨c, hc⟩, hce⟩)
  have h2 := Classical.choose_spec (show ∃ c : { c : Crossing D // c ∈ edgeCrossings D e },
    paramOn D e c.1 = ((edgeCrossings D e).image (paramOn D e)).orderEmbOfFin
      (Finset.card_image_of_injOn (paramOn_injOn D e)) j2 from by
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 (((edgeCrossings D e).image (paramOn D e)).orderEmbOfFin_mem
      (Finset.card_image_of_injOn (paramOn_injOn D e)) j2)
    exact ⟨⟨c, hc⟩, hce⟩)
  rw [h1, h2]
  exact (((edgeCrossings D e).image (paramOn D e)).orderEmbOfFin
    (Finset.card_image_of_injOn (paramOn_injOn D e))).strictMono hlt

/-! ### Part 2: Simultaneous `X_25` + diamond planarized graph `planarizeGraph D` -/

/-- Vertex type of the simultaneous planarization: original vertices, `25` vertices per crossing
for `X_25`, and `2` diamond vertices per incoming side (`4` per crossing) = `|V| + 29 c` total! -/
inductive PlanVert (V : Type*) (C : Type*) where
  | orig (v : V)
  | x25 (c : C) (u : Fin 25)
  | diam (c : C) (s : Fin 2) (k : Fin 2)
  deriving DecidableEq

instance {V C : Type*} [Fintype V] [Fintype C] : Fintype (PlanVert V C) := by
  let e : PlanVert V C ≃ V ⊕ (C × Fin 25) ⊕ (C × Fin 2 × Fin 2) :=
    { toFun := fun
        | .orig v => Sum.inl v
        | .x25 c u => Sum.inr (Sum.inl (c, u))
        | .diam c s k => Sum.inr (Sum.inr (c, s, k))
      invFun := fun
        | Sum.inl v => .orig v
        | Sum.inr (Sum.inl (c, u)) => .x25 c u
        | Sum.inr (Sum.inr (c, s, k)) => .diam c s k
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Exact vertex count `|V| + 29 * |Crossing D|`! -/
theorem planarizeGraph_card {G : SimpleGraph V} (D : GeneralDrawing G) :
    Fintype.card (PlanVert V (Crossing D)) = Fintype.card V + 29 * Fintype.card (Crossing D) := by
  let e : PlanVert V (Crossing D) ≃ V ⊕ (Crossing D × Fin 25) ⊕ (Crossing D × Fin 2 × Fin 2) :=
    { toFun := fun
        | .orig v => Sum.inl v
        | .x25 c u => Sum.inr (Sum.inl (c, u))
        | .diam c s k => Sum.inr (Sum.inr (c, s, k))
      invFun := fun
        | Sum.inl v => .orig v
        | Sum.inr (Sum.inl (c, u)) => .x25 c u
        | Sum.inr (Sum.inr (c, s, k)) => .diam c s k
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Incoming and outgoing `X_25` terminals for side `0` (`N=0 → S=2`) and side `1` (`E=1 → W=3`). -/
def inPort : Fin 2 → Fin 25
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

def outPort : Fin 2 → Fin 25
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3

/-- The starting vertex of the `j`-th incoming diamond along crossed edge `e` (`j < m_e`):
`.orig e.1.1` for `j = 0`, and `.x25 c_{j-1} (outPort s_{j-1})` for `j > 0`. -/
noncomputable def segStart {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G)
    (j : Fin (edgeCrossings D e).card) : PlanVert V (Crossing D) :=
  if h : j.val = 0 then .orig e.1.1
  else
    let prev := (ordC D e ⟨j.val - 1, by omega⟩).1
    .x25 prev (outPort (sideOn e prev))

/-- The ending vertex of the `j`-th incoming diamond along crossed edge `e`:
`.x25 c_j (inPort s_j)`. -/
noncomputable def segEnd {G : SimpleGraph V} (D : GeneralDrawing G) (e : DirEdge G)
    (j : Fin (edgeCrossings D e).card) : PlanVert V (Crossing D) :=
  let cur := (ordC D e j).1
  .x25 cur (inPort (sideOn e cur))

/-- Directed adjacency relation for `planarizeGraph D` (symmetrized below). -/
def PlanDirAdj {G : SimpleGraph V} (D : GeneralDrawing G) (x y : PlanVert V (Crossing D)) : Prop :=
  -- (1) Internal `X_25` edges
  (∃ c u w, x = .x25 c u ∧ y = .x25 c w ∧ x25Graph.Adj u w) ∨
  -- (2) Uncrossed original edges
  (∃ e : DirEdge G, (edgeCrossings D e).card = 0 ∧ x = .orig e.1.1 ∧ y = .orig e.1.2) ∨
  -- (3) Incoming diamond edges along each crossed edge `e` at crossing index `j`
  (∃ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
    let c := (ordC D e j).1
    let s := sideOn e c
    (x = segStart D e j ∧ (y = .diam c s 0 ∨ y = .diam c s 1)) ∨
    (x = .diam c s 0 ∧ y = .diam c s 1) ∨
    ((x = .diam c s 0 ∨ x = .diam c s 1) ∧ y = segEnd D e j)) ∨
  -- (4) Final conflict edge from last crossing's `outPort` to `.orig e.1.2`
  (∃ (e : DirEdge G) (hm : 0 < (edgeCrossings D e).card),
    let last := (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
    x = .x25 last (outPort (sideOn e last)) ∧ y = .orig e.1.2)

/-- **Simultaneously planarized graph `planarizeGraph D`** on `|V| + 29 c` vertices. -/
noncomputable def planarizeGraph {G : SimpleGraph V} (D : GeneralDrawing G) :
    SimpleGraph (PlanVert V (Crossing D)) where
  Adj x y := PlanDirAdj D x y ∨ PlanDirAdj D y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have hdir : ¬ PlanDirAdj D x x := by
      rintro (⟨c, u, w, hx, hy, hadj⟩ | ⟨e, _, hx, hy⟩ | ⟨e, j, hcase⟩ | ⟨e, hm, hx, hy⟩)
      · rw [hx] at hy; injection hy with _ huw; exact x25Graph.loopless.irrefl u (huw ▸ hadj)
      · rw [hx] at hy; injection hy with hEq; exact G.loopless.irrefl _ (hEq ▸ e.2.1)
      · rcases hcase with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩
        · rw [h1] at h2; unfold segStart at h2; split_ifs at h2
        · rw [h1] at h2; unfold segStart at h2; split_ifs at h2
        · rw [h1] at h2; injection h2 with _ _ h01; exact absurd h01 (by decide)
        · rw [h1] at h2; unfold segEnd at h2; cases h2
        · rw [h1] at h2; unfold segEnd at h2; cases h2
      · rw [hx] at hy; cases hy
    exact h.elim hdir hdir⟩

/-! ### Part 3: Soundness (`planarizeGraph_sound`) -/

/-- Every crossing `c` embeds `x25Graph` as a homomorphism into `planarizeGraph D`. -/
noncomputable def planX25Hom {G : SimpleGraph V} (D : GeneralDrawing G) (c : Crossing D) :
    x25Graph →g planarizeGraph D where
  toFun u := .x25 c u
  map_rel' {u w} h := Or.inl (Or.inl ⟨c, u, w, rfl, rfl, h⟩)

/-- **Soundness of simultaneous crossing replacement**: every weight-3 fractional coloring `f` of
`planarizeGraph D` restricts to a weight-3 fractional coloring `g` of `G` with identical joint
event masses on EVERY subset `E ⊆ V`! -/
theorem planarizeGraph_sound {G : SimpleGraph V} (D : GeneralDrawing G)
    (f : FracColoring (planarizeGraph D)) (hf : f.weight = 3) :
    ∃ g : FracColoring G, g.weight = 3 ∧
      ∀ E : Finset V,
        (∑ I ∈ Finset.univ.filter (fun I : Finset V => E ⊆ I), g.w I) =
        (∑ J ∈ Finset.univ.filter (fun J : Finset (PlanVert V (Crossing D)) =>
          E.image PlanVert.orig ⊆ J), f.w J) := by
  classical
  let res : Finset (PlanVert V (Crossing D)) → Finset V := fun J =>
    Finset.univ.filter fun v : V => PlanVert.orig v ∈ J
  have hres_mem : ∀ J v, v ∈ res J ↔ PlanVert.orig v ∈ J := fun J v => by simp [res]
  let gw : Finset V → ℝ := fun I => ∑ J ∈ Finset.univ.filter (fun J => res J = I), f.w J
  -- Key synchronization along any crossed edge `e`: for every supported `J`, `orig e.1.1 ∈ J`
  -- forces `x25 last (outPort last) ∈ J`, contradicting `orig e.1.2 ∈ J`!
  have hind : ∀ J : Finset (PlanVert V (Crossing D)), 0 < f.w J →
      G.IsIndepSet (res J : Set V) := by
    intro J hJ
    have hJind : (planarizeGraph D).IsIndepSet (J : Set (PlanVert V (Crossing D))) := by
      by_contra hn; exact (ne_of_gt hJ) (f.indep J hn)
    have hJne : f.w J ≠ 0 := ne_of_gt hJ
    intro u hu v hv huv hadj
    rw [Finset.mem_coe, hres_mem] at hu hv
    -- Normalize `(u, v)` to canonical `e : DirEdge G`!
    have hex_e : ∃ e : DirEdge G, PlanVert.orig e.1.1 ∈ J ∧ PlanVert.orig e.1.2 ∈ J := by
      rcases lt_or_gt_of_ne (fun h => huv ((vRank V).injective (Fin.ext h))) with hlt | hgt
      · exact ⟨⟨(u, v), hadj, hlt⟩, hu, hv⟩
      · exact ⟨⟨(v, u), G.symm.symm _ _ hadj, hgt⟩, hv, hu⟩
    obtain ⟨e, hu1, hu2⟩ := hex_e
    by_cases hm0 : (edgeCrossings D e).card = 0
    · have hadj' : (planarizeGraph D).Adj (.orig e.1.1) (.orig e.1.2) :=
        Or.inl (Or.inr (Or.inl ⟨e, hm0, rfl, rfl⟩))
      exact hJind (Finset.mem_coe.2 hu1) (Finset.mem_coe.2 hu2)
        ((planarizeGraph D).ne_of_adj hadj') hadj'
    · have hm_pos : 0 < (edgeCrossings D e).card := Nat.pos_of_ne_zero hm0
      -- By induction on `j < m`, `.x25 (ordC j) (outPort (sideOn e (ordC j))) ∈ J`!
      have hprop : ∀ j : Fin (edgeCrossings D e).card,
          let c := (ordC D e j).1
          .x25 c (outPort (sideOn e c)) ∈ J := by
        intro ⟨j, hj⟩
        induction j with
        | zero =>
          let c := (ordC D e ⟨0, hj⟩).1
          let s := sideOn e c
          have hstart : segStart D e ⟨0, hj⟩ = .orig e.1.1 := by simp [segStart]
          have hdiam : (segStart D e ⟨0, hj⟩ ∈ J ↔ segEnd D e ⟨0, hj⟩ ∈ J) :=
            PlanarExactDyadicEmbed.diamond_sync_graph hf
              (Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩))))
              (Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩))))
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)⟩))))
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)⟩))))
              (Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))
              J hJne
          have hin : .x25 c (inPort s) ∈ J := hdiam.1 (hstart.symm ▸ hu1)
          have hsync := x25_embed_optimal_sync (planX25Hom D c) f hf hJ
          rcases hs : sideOn e c with ⟨sv, hsv⟩; interval_cases sv
          · have h0 : PlanVert.x25 c 0 ∈ J := by simpa [s, inPort, hs] using hin
            have h2 : PlanVert.x25 c 2 ∈ J := hsync.1.1 h0
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J
            simpa [outPort, hs] using h2
          · have h1 : PlanVert.x25 c 1 ∈ J := by simpa [s, inPort, hs] using hin
            have h3 : PlanVert.x25 c 3 ∈ J := hsync.2.1 h1
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J
            simpa [outPort, hs] using h3
        | succ j' ih =>
          have hprev := ih (by omega)
          let c := (ordC D e ⟨j' + 1, hj⟩).1
          let s := sideOn e c
          have hstart : segStart D e ⟨j' + 1, hj⟩ =
              .x25 (ordC D e ⟨j', by omega⟩).1 (outPort (sideOn e (ordC D e ⟨j', by omega⟩).1)) := by
            simp [segStart]
          have hdiam : (segStart D e ⟨j' + 1, hj⟩ ∈ J ↔ segEnd D e ⟨j' + 1, hj⟩ ∈ J) :=
            PlanarExactDyadicEmbed.diamond_sync_graph hf
              (Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩))))
              (Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩))))
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)⟩))))
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)⟩))))
              (Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))
              J hJne
          have hin : .x25 c (inPort s) ∈ J := hdiam.1 (hstart.symm ▸ hprev)
          have hsync := x25_embed_optimal_sync (planX25Hom D c) f hf hJ
          rcases hs : sideOn e c with ⟨sv, hsv⟩; interval_cases sv
          · have h0 : PlanVert.x25 c 0 ∈ J := by simpa [s, inPort, hs] using hin
            have h2 : PlanVert.x25 c 2 ∈ J := hsync.1.1 h0
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J
            simpa [outPort, hs] using h2
          · have h1 : PlanVert.x25 c 1 ∈ J := by simpa [s, inPort, hs] using hin
            have h3 : PlanVert.x25 c 3 ∈ J := hsync.2.1 h1
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J
            simpa [outPort, hs] using h3
      have hlast := hprop ⟨(edgeCrossings D e).card - 1, by omega⟩
      have hadj_fin : (planarizeGraph D).Adj
          (.x25 (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
            (outPort (sideOn e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1)))
          (.orig e.1.2) :=
        Or.inl (Or.inr (Or.inr (Or.inr ⟨e, hm_pos, rfl, rfl⟩)))
      exact hJind (Finset.mem_coe.2 hlast) (Finset.mem_coe.2 hu2)
        ((planarizeGraph D).ne_of_adj hadj_fin) hadj_fin
  let g : FracColoring G := {
    w := gw
    nonneg := fun I => Finset.sum_nonneg fun J _ => f.nonneg J
    indep := fun I hI => by
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hresJ : res J = I := (Finset.mem_filter.1 hJ).2
      by_contra h0
      have hpos : 0 < f.w J := lt_of_le_of_ne (f.nonneg J) (Ne.symm h0)
      exact hI (hresJ ▸ hind J hpos)
    cover := fun v => by
      have hcov : cov gw v = cov f.w (.orig v) := by
        unfold cov gw
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext J; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨I, hvI, rfl⟩; exact (hres_mem J v).1 hvI
          · intro hvJ; exact ⟨res J, (hres_mem J v).2 hvJ, rfl⟩
        · intro I1 _ I2 _ hne
          exact Finset.disjoint_filter.2 fun J _ h1 h2 => hne (h1.symm.trans h2)
      change 1 ≤ cov gw v; rw [hcov]; exact f.cover (.orig v) }
  refine ⟨g, ?_, fun E => ?_⟩
  · unfold FracColoring.weight; dsimp only [g, gw]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f.w]
    exact hf
  · dsimp only [g, gw]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext J
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : E.image PlanVert.orig ⊆ J ↔ E ⊆ res J := by
        constructor
        · intro h v hv; exact (hres_mem J v).2 (h (Finset.mem_image_of_mem _ hv))
        · intro h x hx
          rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
          exact (hres_mem J v).1 (h hv)
      constructor
      · rintro ⟨I, hEI, rfl⟩; exact hsub.2 hEI
      · intro hJ; exact ⟨res J, hsub.1 hJ, rfl⟩
    · intro I1 _ I2 _ hne
      exact Finset.disjoint_filter.2 fun J _ h1 h2 => hne (h1.symm.trans h2)

/-! ### Part 4: Triangle coverage, exact scale-`s` integral lifting & real lifting -/

/-- If every vertex `v : V` lies in an **uncrossed** triangle of `D`, then EVERY vertex of
`planarizeGraph D` lies in a triangle of `planarizeGraph D`! -/
theorem planarizeGraph_tri_covered {G : SimpleGraph V} (D : GeneralDrawing G)
    (htri : ∀ v : V, ∃ x y : V,
      G.Adj v x ∧ G.Adj x y ∧ G.Adj y v ∧
      (∀ e : DirEdge G, ({e.1.1, e.1.2} : Finset V) = {v, x} ∨
        ({e.1.1, e.1.2} : Finset V) = {x, y} ∨ ({e.1.1, e.1.2} : Finset V) = {y, v} →
        (edgeCrossings D e).card = 0)) :
    ∀ p : PlanVert V (Crossing D), ∃ q r : PlanVert V (Crossing D),
      (planarizeGraph D).Adj p q ∧ (planarizeGraph D).Adj q r ∧ (planarizeGraph D).Adj r p := by
  intro p
  cases p with
  | orig v =>
    obtain ⟨x, y, hvx, hxy, hyv, hunc⟩ := htri v
    have hadj_unc : ∀ a b : V, G.Adj a b →
        (∀ e : DirEdge G, ({e.1.1, e.1.2} : Finset V) = {a, b} → (edgeCrossings D e).card = 0) →
        (planarizeGraph D).Adj (.orig a) (.orig b) := by
      intro a b hab hu
      rcases lt_or_gt_of_ne (fun h => G.ne_of_adj hab ((vRank V).injective (Fin.ext h))) with hlt | hgt
      · let e : DirEdge G := ⟨(a, b), hab, hlt⟩
        exact Or.inl (Or.inr (Or.inl ⟨e, hu e rfl, rfl, rfl⟩))
      · let e : DirEdge G := ⟨(b, a), G.symm.symm _ _ hab, hgt⟩
        exact Or.inr (Or.inr (Or.inl ⟨e, hu e (Finset.pair_comm b a), rfl, rfl⟩))
    exact ⟨.orig x, .orig y,
      hadj_unc v x hvx (fun e he => hunc e (Or.inl he)),
      hadj_unc x y hxy (fun e he => hunc e (Or.inr (Or.inl he))),
      hadj_unc y v hyv (fun e he => hunc e (Or.inr (Or.inr he)))⟩
  | x25 c u =>
    -- Every vertex of `x25Graph` lies in one of the 18 triangles `x25Tris`!
    have hex : ∀ u : Fin 25, ∃ a b : Fin 25, x25Graph.Adj u a ∧ x25Graph.Adj a b ∧ x25Graph.Adj b u := by
      have h : (List.finRange 25).all (fun u =>
          x25Tris.any fun t =>
            (t.1 == u && x25Adj t.1 t.2.1 && x25Adj t.2.1 t.2.2 && x25Adj t.2.2 t.1) ||
            (t.2.1 == u && x25Adj t.1 t.2.1 && x25Adj t.2.1 t.2.2 && x25Adj t.2.2 t.1) ||
            (t.2.2 == u && x25Adj t.1 t.2.1 && x25Adj t.2.1 t.2.2 && x25Adj t.2.2 t.1)) = true := by
        decide
      intro u
      have h1 := List.all_eq_true.1 h u (List.mem_finRange u)
      obtain ⟨t, _, ht⟩ := List.any_eq_true.1 h1
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with (⟨⟨⟨rfl, h12⟩, h23⟩, h31⟩ | ⟨⟨⟨rfl, h12⟩, h23⟩, h31⟩) | ⟨⟨⟨rfl, h12⟩, h23⟩, h31⟩
      · exact ⟨t.2.1, t.2.2, h12, h23, h31⟩
      · exact ⟨t.2.2, t.1, h23, h31, h12⟩
      · exact ⟨t.1, t.2.1, h31, h12, h23⟩
    obtain ⟨a, b, hua, hab, hbu⟩ := hex u
    exact ⟨.x25 c a, .x25 c b,
      (planX25Hom D c).map_rel hua, (planX25Hom D c).map_rel hab, (planX25Hom D c).map_rel hbu⟩
  | diam c s k =>
    -- Every diamond vertex `.diam c s k` lies in a diamond triangle `(segStart, diam c s 0, diam c s 1)`!
    let e : DirEdge G := if s = 0 then c.1.1 else c.1.2
    have hce : c ∈ edgeCrossings D e := by
      classical
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      dsimp only [e]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    let j : Fin (edgeCrossings D e).card := (ordC D e).symm ⟨c, hce⟩
    have hjc : (ordC D e j).1 = c := congrArg Subtype.val ((ordC D e).apply_symm_apply ⟨c, hce⟩)
    have hjs : sideOn e c = s := by
      unfold sideOn; dsimp only [e]
      rcases s with ⟨sv, hsv⟩; interval_cases sv
      · simp
      · have hne : c.1.1 ≠ c.1.2 := fun h => by have := c.2.1; rw [h] at this; omega
        simp [hne]
    have h01 : (planarizeGraph D).Adj (.diam c s 0) (.diam c s 1) := by
      left; right; right; left; refine ⟨e, j, ?_⟩
      dsimp only; rw [hjc, hjs]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hs0 : (planarizeGraph D).Adj (segStart D e j) (.diam c s 0) := by
      left; right; right; left; refine ⟨e, j, ?_⟩
      dsimp only; rw [hjc, hjs]; exact Or.inl ⟨rfl, Or.inl rfl⟩
    have hs1 : (planarizeGraph D).Adj (segStart D e j) (.diam c s 1) := by
      left; right; right; left; refine ⟨e, j, ?_⟩
      dsimp only; rw [hjc, hjs]; exact Or.inl ⟨rfl, Or.inr rfl⟩
    rcases k with ⟨kv, hkv⟩; interval_cases kv
    · exact ⟨.diam c s 1, segStart D e j, h01, (planarizeGraph D).symm.symm _ _ hs1, hs0⟩
    · exact ⟨segStart D e j, .diam c s 0, (planarizeGraph D).symm.symm _ _ hs1, hs0, h01⟩

/-- Helper: map `Fin 6` to the 6 canonical color classes of `X_25`
(`0,1,2` = `x25EqClass 0,1,2`; `3,4,5` = `x25NeqClass 0,1,2`). -/
def x25Class6 : Fin 6 → Finset (Fin 25)
  | ⟨0, _⟩ => x25EqClass 0
  | ⟨1, _⟩ => x25EqClass 1
  | ⟨2, _⟩ => x25EqClass 2
  | ⟨3, _⟩ => x25NeqClass 0
  | ⟨4, _⟩ => x25NeqClass 1
  | ⟨5, _⟩ => x25NeqClass 2

lemma x25Class6_indep (k : Fin 6) : x25Graph.IsIndepSet (x25Class6 k : Set (Fin 25)) := by
  fin_cases k
  · exact x25EqClass_indep 0
  · exact x25EqClass_indep 1
  · exact x25EqClass_indep 2
  · exact x25NeqClass_indep 0
  · exact x25NeqClass_indep 1
  · exact x25NeqClass_indep 2

lemma x25Class6_terminals (k : Fin 6) :
    ((0 : Fin 25) ∈ x25Class6 k ↔ k = 0 ∨ k = 3) ∧
    ((2 : Fin 25) ∈ x25Class6 k ↔ k = 0 ∨ k = 3) ∧
    ((1 : Fin 25) ∈ x25Class6 k ↔ k = 0 ∨ k = 4) ∧
    ((3 : Fin 25) ∈ x25Class6 k ↔ k = 0 ∨ k = 4) := by
  fin_cases k <;> decide

/-- Helper: given any `fInt : IntColoring G 3 s`, unroll its multiset of `3 * s` independent sets
into a function `T : Fin (3 * s) → Finset V` such that for every `I`, `#{τ | T τ = I} = fInt.w I`! -/
lemma unroll_intColoring {G : SimpleGraph V} {s : ℕ} (fInt : IntColoring G 3 s) :
    ∃ T : Fin (3 * s) → Finset V,
      ∀ I : Finset V, (Finset.univ.filter fun τ : Fin (3 * s) => T τ = I).card = fInt.w I := by
  classical
  -- Build a list of length `3 * s` repeating each `I` `fInt.w I` times!
  let L : List (Finset V) := (Finset.univ.toList).flatMap fun I => List.replicate (fInt.w I) I
  have hLlen : L.length = 3 * s := by
    dsimp only [L]
    rw [List.length_flatMap]
    have h1 : (Finset.univ.toList.map (fun I => (List.replicate (fInt.w I) I).length)).sum =
        ∑ I : Finset V, fInt.w I := by
      simp
    rw [h1, fInt.total]
  let T : Fin (3 * s) → Finset V := fun τ => L.get ⟨τ.val, by rw [hLlen]; exact τ.isLt⟩
  refine ⟨T, fun I => ?_⟩
  have hcount : L.count I = fInt.w I := by
    dsimp only [L]
    rw [List.count_flatMap]
    have h1 : ∀ J : Finset V, (List.replicate (fInt.w J) J).count I = if I = J then fInt.w J else 0 := by
      intro J; rw [List.count_replicate]
      by_cases h : I = J
      · subst h; simp
      · have hne : (J == I) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne]
    have hsum : (Finset.univ.toList.map (List.count I ∘ fun J : Finset V => List.replicate (fInt.w J) J)).sum =
        (Finset.univ.toList.map (fun J : Finset V => if I = J then fInt.w J else 0)).sum := by
      congr 1; exact List.map_congr_left fun J _ => h1 J
    have h2 : (Finset.univ.toList.map (fun J : Finset V => if I = J then fInt.w J else 0)).sum =
        ∑ J : Finset V, if I = J then fInt.w J else 0 := by simp
    rw [hsum, h2, Finset.sum_ite_eq]; simp
  rw [← hcount]
  -- `L.count I = #{τ : Fin L.length | L.get τ = I}`!
  have hget : (Finset.univ.filter fun τ : Fin (3 * s) => T τ = I).card =
      (Finset.univ.filter fun τ : Fin L.length => L.get τ = I).card := by
    refine Finset.card_bij (fun τ _ => ⟨τ.val, by rw [hLlen]; exact τ.isLt⟩) ?_ ?_ ?_
    · intro τ hτ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro τ hτ
      refine ⟨⟨τ.val, by rw [← hLlen]; exact τ.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (Finset.mem_filter.1 hτ).2
  rw [hget]
  clear hget hcount hLlen T
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons]
    rw [List.count_cons, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, beq_iff_eq]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have htl : (Finset.univ.filter fun τ : Fin tl.length => tl[τ.val] = I).card = List.count I tl := by
      simpa [List.get_eq_getElem] using ih
    rw [htl]; by_cases ha : a = I <;> simp [ha, eq_comm]; omega

/-- **Exact scale-`s` integral completeness across ALL `c` crossings simultaneously**:
given ANY `IntColoring G 3 s` (`s ≥ 1`) of a triangle-covered graph `G` with `GeneralDrawing D`,
there exists an `IntColoring (planarizeGraph D) 3 s` at the **EXACT SAME SCALE `s`** with
identical joint event counts on EVERY pair `{orig a}, {orig b}`! -/
theorem planarizeGraph_lift_int {G : SimpleGraph V} (D : GeneralDrawing G)
    (htri : ∀ v : V, ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)
    {s : ℕ} (hs : 1 ≤ s) (fInt : IntColoring G 3 s) :
    ∃ fInt' : IntColoring (planarizeGraph D) 3 s,
      ∀ a b : V, intEvent fInt'.w {.orig a} {.orig b} = intEvent fInt.w {a} {b} := by
  classical
  -- Step 1: Unroll `fInt` into `T : Fin (3 * s) → Finset V`.
  obtain ⟨T, hT⟩ := unroll_intColoring fInt
  have hT_indep : ∀ τ : Fin (3 * s), G.IsIndepSet (T τ : Set V) := by
    intro τ
    apply fInt.indep (T τ)
    intro h0
    have hpos : 0 < (Finset.univ.filter fun τ' : Fin (3 * s) => T τ' = T τ).card :=
      Finset.card_pos.2 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    rw [hT] at hpos; omega
  have hT_cov : ∀ v : V, (Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ).card = s := by
    intro v
    -- First show `card = ∑_{I : v ∈ I} fInt.w I`, then use `cov_eq_one_of_tri` on `toFrac hs fInt`!
    have hcard_eq : (Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ).card =
        ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), fInt.w I := by
      have hpart : (Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ).card =
          ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I),
            (Finset.univ.filter fun τ : Fin (3 * s) => T τ = I).card := by
        rw [Finset.card_eq_sum_ones]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ)
          (t := Finset.univ.filter fun I : Finset V => v ∈ I) (g := T) (f := fun _ => 1)
          (fun τ hτ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hI).2, h⟩⟩
      rw [hpart]; exact Finset.sum_congr rfl fun I _ => hT I
    rw [hcard_eq]
    obtain ⟨x, y, hvx, hxy, hyv⟩ := htri v
    have hf1 := cov_eq_one_of_tri (IntColoring.toFrac hs fInt) (IntColoring.toFrac_weight hs fInt) hvx hxy hyv
    unfold cov IntColoring.toFrac at hf1; dsimp only at hf1
    rw [← Finset.sum_div] at hf1
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hmul : (∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), (fInt.w I : ℝ)) = s := by
      have := (div_eq_iff hsR.ne').1 hf1; linarith
    exact_mod_cast hmul
  -- Step 2: For each `v : V`, pick a triangle `(v, triA v, triB v)` in `G`.
  choose triA triB htriA htriAB htriB using htri
  -- Step 3: For each crossing `c : Crossing D` (between `e1 = (u1, v1)` and `e2 = (u2, v2)`),
  -- build `extX c : Fin (3 * s) → Fin 6` matching `(u1 ∈ T τ, u2 ∈ T τ)` on every trial `τ`
  -- and hitting every `u : Fin 25` EXACTLY `s` times across `Fin (3 * s)`!
  have hex_extX : ∀ c : Crossing D,
      let u1 := c.1.1.1.1
      let u2 := c.1.2.1.1
      ∃ extX : Fin (3 * s) → Fin 6,
        (∀ τ : Fin (3 * s),
          ((0 : Fin 25) ∈ x25Class6 (extX τ) ↔ u1 ∈ T τ) ∧
          ((2 : Fin 25) ∈ x25Class6 (extX τ) ↔ u1 ∈ T τ) ∧
          ((1 : Fin 25) ∈ x25Class6 (extX τ) ↔ u2 ∈ T τ) ∧
          ((3 : Fin 25) ∈ x25Class6 (extX τ) ↔ u2 ∈ T τ)) ∧
        (∀ u : Fin 25, (Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX τ)).card = s) := by
    intro c
    set u1 := c.1.1.1.1; set u2 := c.1.2.1.1
    let S11 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∈ T τ ∧ u2 ∈ T τ
    let S10 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∈ T τ ∧ u2 ∉ T τ
    let S01 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∉ T τ ∧ u2 ∈ T τ
    let S00 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∉ T τ ∧ u2 ∉ T τ
    set m := S11.card
    have h11_10 : S11.card + S10.card = s := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1.2)]
      convert hT_cov u1 using 2; ext τ; simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have h11_01 : S11.card + S01.card = s := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1)]
      convert hT_cov u2 using 2; ext τ; simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have htot : S11.card + S10.card + S01.card + S00.card = 3 * s := by
      have hdisj1 : Disjoint S11 S10 := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1.2
      have hdisj2 : Disjoint (S11 ∪ S10) S01 := by
        rw [Finset.disjoint_left]; intro τ h1 h2
        simp only [S11, S10, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        tauto
      have hdisj3 : Disjoint (S11 ∪ S10 ∪ S01) S00 := by
        rw [Finset.disjoint_left]; intro τ h1 h2
        simp only [S11, S10, S01, S00, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        tauto
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
        ← Finset.card_union_of_disjoint hdisj3]
      have huniv : S11 ∪ S10 ∪ S01 ∪ S00 = Finset.univ := by
        ext τ; simp only [S11, S10, S01, S00, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; tauto
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hS00 : S00.card = s + m := by omega
    have hm_le : m ≤ s := by omega
    -- Biject `S00` with `Fin (s + m)` to split into `m` copies of `1`, `m` copies of `2`, `s - m` copies of `5`!
    let e00 : { τ : Fin (3 * s) // τ ∈ S00 } ≃ Fin (s + m) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS00]))
    let extX : Fin (3 * s) → Fin 6 := fun τ =>
      if h1 : u1 ∈ T τ then
        if u2 ∈ T τ then 0 else 3
      else if h2 : u2 ∈ T τ then 4
      else
        let idx := (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val
        if idx < m then 1 else if idx < 2 * m then 2 else 5
    have hcard_k : ∀ k : Fin 6,
        (Finset.univ.filter fun τ : Fin (3 * s) => extX τ = k).card =
          match k with
          | ⟨0, _⟩ => m | ⟨1, _⟩ => m | ⟨2, _⟩ => m
          | ⟨3, _⟩ => s - m | ⟨4, _⟩ => s - m | ⟨5, _⟩ => s - m := by
      have h00_count : ∀ (a b : ℕ), a ≤ b → b ≤ s + m →
          (Finset.univ.filter fun τ : Fin (3 * s) =>
            ∃ h : τ ∈ S00, a ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < b).card = b - a := by
        intro a b hab hbs
        have hbij : (Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, a ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < b).card =
            (Finset.univ.filter fun i : Fin (s + m) => a ≤ i.val ∧ i.val < b).card := by
          refine Finset.card_bij (fun τ hτ => e00 ⟨τ, (Finset.mem_filter.1 hτ).2.choose⟩) ?_ ?_ ?_
          · intro τ hτ
            have hspec := (Finset.mem_filter.1 hτ).2.choose_spec
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspec⟩
          · intro τ1 h1 τ2 h2 hEq
            exact congrArg Subtype.val (e00.injective hEq)
          · intro i hi
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨(e00.symm i).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (e00.symm i).2, ?_⟩, ?_⟩
            · simpa using hi'
            · simp
        rw [hbij]
        have hfin : (Finset.univ.filter fun i : Fin (s + m) => a ≤ i.val ∧ i.val < b).card =
            (Finset.Ico a b).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_Ico.2 (Finset.mem_filter.1 hi).2
          · intro i1 _ i2 _ h; exact Fin.ext h
          · intro n hn
            have hn' := Finset.mem_Ico.1 hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hfin, Nat.card_Ico]
      intro k; fin_cases k
      · show (Finset.univ.filter fun τ => extX τ = 0).card = m
        have hEq : (Finset.univ.filter fun τ => extX τ = 0) = S11 := by
          ext τ; simp only [extX, S11, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hEq]
      · show (Finset.univ.filter fun τ => extX τ = 1).card = m
        have hEq : (Finset.univ.filter fun τ => extX τ = 1) =
            Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, 0 ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < m := by
          ext τ; simp only [extX, S00, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, true_and]
          by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, exists_true_left]
            split_ifs with hlt <;> simp_all
        rw [hEq, h00_count 0 m (Nat.zero_le _) (by omega)]; omega
      · show (Finset.univ.filter fun τ => extX τ = 2).card = m
        have hEq : (Finset.univ.filter fun τ => extX τ = 2) =
            Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, m ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < 2 * m := by
          ext τ; simp only [extX, S00, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, exists_true_left]
            by_cases hlt1 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < m
            · simp only [hlt1, ↓reduceIte]
              exact ⟨fun h => absurd h (by decide), fun ⟨hge, _⟩ => absurd hlt1 (not_lt.2 hge)⟩
            · by_cases hlt2 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < 2 * m
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun _ => ⟨not_lt.1 hlt1, trivial⟩, fun _ => rfl⟩
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => False.elim h⟩
        rw [hEq, h00_count m (2 * m) (by omega) (by omega)]; omega
      · show (Finset.univ.filter fun τ => extX τ = 3).card = s - m
        have hEq : (Finset.univ.filter fun τ => extX τ = 3) = S10 := by
          ext τ; simp only [extX, S10, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hEq]; omega
      · show (Finset.univ.filter fun τ => extX τ = 4).card = s - m
        have hEq : (Finset.univ.filter fun τ => extX τ = 4) = S01 := by
          ext τ; simp only [extX, S01, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hEq]; omega
      · show (Finset.univ.filter fun τ => extX τ = 5).card = s - m
        have hEq : (Finset.univ.filter fun τ => extX τ = 5) =
            Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, 2 * m ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < s + m := by
          ext τ; simp only [extX, S00, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, exists_true_left]
            by_cases hlt1 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < m
            · simp only [hlt1, ↓reduceIte]
              exact ⟨fun h => absurd h (by decide), fun ⟨hge, _⟩ => by omega⟩
            · by_cases hlt2 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < 2 * m
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun h => absurd h (by decide), fun ⟨hge, _⟩ => absurd hlt2 (not_lt.2 hge)⟩
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun _ => ⟨not_lt.1 hlt2, Fin.isLt _⟩, fun _ => rfl⟩
        rw [hEq, h00_count (2 * m) (s + m) (by omega) le_rfl]; omega
    refine ⟨extX, fun τ => ?_, fun u => ?_⟩
    · have ht := x25Class6_terminals (extX τ)
      dsimp only [extX] at ht ⊢
      by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
      · simp [h1, h2] at ht ⊢; exact ht
      · simp [h1, h2] at ht ⊢; exact ht
      · simp [h1, h2] at ht ⊢; exact ht
      · simp only [h1, h2, ↓reduceIte] at ht ⊢
        split_ifs at ht ⊢ <;> simp_all
    · -- Partition `{τ | u ∈ x25Class6 (extX τ)}` by `k : Fin 6`!
      have hpart : (Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX τ)).card =
          ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => u ∈ x25Class6 k),
            (Finset.univ.filter fun τ : Fin (3 * s) => extX τ = k).card := by
        rw [Finset.card_eq_sum_ones]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX τ))
          (t := Finset.univ.filter fun k : Fin 6 => u ∈ x25Class6 k) (g := extX) (f := fun _ => 1)
          (fun τ hτ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hk).2, h⟩⟩
      rw [hpart]
      have hsum_k : ∀ v : Fin 25,
          ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => v ∈ x25Class6 k),
            (match k with | ⟨0, _⟩ => m | ⟨1, _⟩ => m | ⟨2, _⟩ => m
                          | ⟨3, _⟩ => s - m | ⟨4, _⟩ => s - m | ⟨5, _⟩ => s - m) = s := by
        intro v
        rw [Finset.sum_filter]
        -- `v` belongs to EXACTLY one of `{0, 1, 2}` (`x25ColEq`) and EXACTLY one of `{3, 4, 5}` (`x25ColNeq`)!
        have hEq_cnt : (if v ∈ x25Class6 0 then m else 0) + (if v ∈ x25Class6 1 then m else 0) +
            (if v ∈ x25Class6 2 then m else 0) = m := by
          have : ∀ x : Fin 25,
              ((if x ∈ x25Class6 0 then 1 else 0) + (if x ∈ x25Class6 1 then 1 else 0) +
               (if x ∈ x25Class6 2 then 1 else 0) : ℕ) = 1 := by decide
          have hv := this v
          split_ifs at hv ⊢ <;> omega
        have hNeq_cnt : (if v ∈ x25Class6 3 then s - m else 0) + (if v ∈ x25Class6 4 then s - m else 0) +
            (if v ∈ x25Class6 5 then s - m else 0) = s - m := by
          have : ∀ x : Fin 25,
              ((if x ∈ x25Class6 3 then 1 else 0) + (if x ∈ x25Class6 4 then 1 else 0) +
               (if x ∈ x25Class6 5 then 1 else 0) : ℕ) = 1 := by decide
          have hv := this v
          split_ifs at hv ⊢ <;> omega
        rw [Fin.sum_univ_six]; dsimp only; omega
      calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => u ∈ x25Class6 k),
              (match k with | ⟨0, _⟩ => m | ⟨1, _⟩ => m | ⟨2, _⟩ => m
                            | ⟨3, _⟩ => s - m | ⟨4, _⟩ => s - m | ⟨5, _⟩ => s - m) :=
            Finset.sum_congr rfl fun k _ => hcard_k k
        _ = s := hsum_k u
  choose extX hextX_term hextX_cov using hex_extX
  -- Step 4: Assemble the lifted independent set `T' τ : Finset (PlanVert V (Crossing D))` for every `τ : Fin (3 * s)`!
  let sideOrig (c : Crossing D) (sd : Fin 2) : V :=
    if sd = 0 then c.1.1.1.1 else c.1.2.1.1
  let T' : Fin (3 * s) → Finset (PlanVert V (Crossing D)) := fun τ =>
    Finset.univ.filter fun p => match p with
      | .orig v => v ∈ T τ
      | .x25 c u => u ∈ x25Class6 (extX c τ)
      | .diam c sd k => (if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)) ∈ T τ
  have hT'_mem : ∀ τ p, p ∈ T' τ ↔ match p with
      | .orig v => v ∈ T τ
      | .x25 c u => u ∈ x25Class6 (extX c τ)
      | .diam c sd k => (if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)) ∈ T τ := by
    intro τ p; simp [T']
  -- Check that `T' τ` is independent in `planarizeGraph D` for every `τ`!
  have hT'_indep : ∀ τ : Fin (3 * s), (planarizeGraph D).IsIndepSet (T' τ : Set (PlanVert V (Crossing D))) := by
    intro τ x hx y hy _ hadj
    rw [Finset.mem_coe, hT'_mem] at hx hy
    have hnoG : ∀ a b : V, G.Adj a b → ¬ (a ∈ T τ ∧ b ∈ T τ) := fun a b hab ⟨ha, hb⟩ =>
      hT_indep τ (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (G.ne_of_adj hab) hab
    have hseg_start_iff : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
        segStart D e j ∈ T' τ ↔ e.1.1 ∈ T τ := by
      intro e j; rw [hT'_mem]; unfold segStart; split_ifs with hj0
      · exact Iff.rfl
      · set prev := (ordC D e ⟨j.val - 1, by omega⟩).1
        have hprev_mem : prev ∈ edgeCrossings D e := (ordC D e ⟨j.val - 1, by omega⟩).2
        have hp_or : prev.1.1 = e ∨ prev.1.2 = e := (Finset.mem_filter.1 hprev_mem).2
        unfold sideOn outPort; dsimp only
        split_ifs with h1
        · have ht := (hextX_term prev τ).2.1; rw [h1] at ht; exact ht
        · have h2 : prev.1.2 = e := hp_or.resolve_left h1
          have ht := (hextX_term prev τ).2.2.2; rw [h2] at ht; exact ht
    have hseg_end_iff : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
        segEnd D e j ∈ T' τ ↔ e.1.1 ∈ T τ := by
      intro e j; rw [hT'_mem]; unfold segEnd
      set cur := (ordC D e j).1
      have hcur_mem : cur ∈ edgeCrossings D e := (ordC D e j).2
      have hc_or : cur.1.1 = e ∨ cur.1.2 = e := (Finset.mem_filter.1 hcur_mem).2
      unfold sideOn inPort; dsimp only
      split_ifs with h1
      · have ht := (hextX_term cur τ).1; rw [h1] at ht; exact ht
      · have h2 : cur.1.2 = e := hc_or.resolve_left h1
        have ht := (hextX_term cur τ).2.2.1; rw [h2] at ht; exact ht
    have hside_eq : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
        sideOrig (ordC D e j).1 (sideOn e (ordC D e j).1) = e.1.1 := by
      intro e j
      set cur := (ordC D e j).1
      have hcur_mem : cur ∈ edgeCrossings D e := (ordC D e j).2
      have hc_or : cur.1.1 = e ∨ cur.1.2 = e := (Finset.mem_filter.1 hcur_mem).2
      unfold sideOrig sideOn
      by_cases h1 : cur.1.1 = e
      · simp [h1]
      · have h2 : cur.1.2 = e := hc_or.resolve_left h1
        simp [h1, h2]
    have hdir_no : ∀ a b, PlanDirAdj D a b → a ∈ T' τ → b ∈ T' τ → False := by
      rintro a b (⟨c, u, w, rfl, rfl, hadjX⟩ | ⟨e, _, rfl, rfl⟩ | ⟨e, j, hcase⟩ | ⟨e, hm, rfl, rfl⟩) ha hb
      · rw [hT'_mem] at ha hb
        exact x25Class6_indep (extX c τ) (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
          (x25Graph.ne_of_adj hadjX) hadjX
      · rw [hT'_mem] at ha hb; exact hnoG _ _ e.2.1 ⟨ha, hb⟩
      · have hso := hside_eq e j
        rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
        · have h1 := (hseg_start_iff e j).1 ha; rw [hT'_mem] at hb; dsimp only at hb; rw [hso] at hb
          simp only [↓reduceIte] at hb; exact hnoG _ _ (htriA e.1.1) ⟨h1, hb⟩
        · have h1 := (hseg_start_iff e j).1 ha; rw [hT'_mem] at hb; dsimp only at hb; rw [hso] at hb
          simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hb
          exact hnoG _ _ (G.symm.symm _ _ (htriB e.1.1)) ⟨h1, hb⟩
        · rw [hT'_mem] at ha hb; dsimp only at ha hb; rw [hso] at ha hb
          simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at ha hb
          exact hnoG _ _ (htriAB e.1.1) ⟨ha, hb⟩
        · have h2 := (hseg_end_iff e j).1 hb; rw [hT'_mem] at ha; dsimp only at ha; rw [hso] at ha
          simp only [↓reduceIte] at ha; exact hnoG _ _ (htriA e.1.1) ⟨h2, ha⟩
        · have h2 := (hseg_end_iff e j).1 hb; rw [hT'_mem] at ha; dsimp only at ha; rw [hso] at ha
          simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at ha
          exact hnoG _ _ (G.symm.symm _ _ (htriB e.1.1)) ⟨h2, ha⟩
      · set last := (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
        have hlast_mem : last ∈ edgeCrossings D e := (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2
        have hl_or : last.1.1 = e ∨ last.1.2 = e := (Finset.mem_filter.1 hlast_mem).2
        rw [hT'_mem] at ha hb
        have he1 : e.1.1 ∈ T τ := by
          unfold sideOn outPort at ha; dsimp only at ha; split_ifs at ha with h1
          · have hterm := (hextX_term last τ).2.1; rw [h1] at hterm; exact hterm.1 ha
          · have h2 : last.1.2 = e := hl_or.resolve_left h1
            have hterm := (hextX_term last τ).2.2.2; rw [h2] at hterm; exact hterm.1 ha
        exact hnoG _ _ e.2.1 ⟨he1, hb⟩
    rcases hadj with h1 | h2
    · exact hdir_no x y h1 ((hT'_mem τ x).2 hx) ((hT'_mem τ y).2 hy)
    · exact hdir_no y x h2 ((hT'_mem τ y).2 hy) ((hT'_mem τ x).2 hx)
  -- Step 5: Package `T'` as `IntColoring (planarizeGraph D) 3 s`!
  let w' : Finset (PlanVert V (Crossing D)) → ℕ := fun J =>
    (Finset.univ.filter fun τ : Fin (3 * s) => T' τ = J).card
  let fInt' : IntColoring (planarizeGraph D) 3 s := {
    w := w'
    indep := fun J hJ => by
      have hpos : 0 < (Finset.univ.filter fun τ : Fin (3 * s) => T' τ = J).card := Nat.pos_of_ne_zero hJ
      obtain ⟨τ, hτ⟩ := Finset.card_pos.1 hpos
      exact (Finset.mem_filter.1 hτ).2 ▸ hT'_indep τ
    total := by
      dsimp only [w']
      have h1 : (∑ J : Finset (PlanVert V (Crossing D)),
          (Finset.univ.filter fun τ : Fin (3 * s) => T' τ = J).card) =
          (Finset.univ : Finset (Fin (3 * s))).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := T') (f := fun _ => 1)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.card_eq_sum_ones]
      rw [h1, Finset.card_univ, Fintype.card_fin]
    cover := fun p => by
      have hcov : (∑ J ∈ Finset.univ.filter (fun J => p ∈ J), w' J) =
          (Finset.univ.filter fun τ : Fin (3 * s) => p ∈ T' τ).card := by
        dsimp only [w']
        rw [Finset.card_eq_sum_ones]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun τ : Fin (3 * s) => p ∈ T' τ)
          (t := Finset.univ.filter fun J => p ∈ J) (g := T') (f := fun _ => 1)
          (fun τ hτ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.1 hJ).2, h⟩, fun h => h.2⟩
      rw [hcov]
      cases p with
      | orig v =>
        have hEq : (Finset.univ.filter fun τ : Fin (3 * s) => PlanVert.orig v ∈ T' τ) =
            Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ := by
          ext τ; simp [hT'_mem]
        rw [hEq, hT_cov v]
      | x25 c u =>
        have hEq : (Finset.univ.filter fun τ : Fin (3 * s) => PlanVert.x25 c u ∈ T' τ) =
            Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX c τ) := by
          ext τ; simp [hT'_mem]
        rw [hEq, hextX_cov c u]
      | diam c sd k =>
        let v0 := if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)
        have hEq : (Finset.univ.filter fun τ : Fin (3 * s) => PlanVert.diam c sd k ∈ T' τ) =
            Finset.univ.filter fun τ : Fin (3 * s) => v0 ∈ T τ := by
          ext τ; simp [hT'_mem, v0]
        rw [hEq, hT_cov v0] }
  refine ⟨fInt', fun a b => ?_⟩
  -- Event count equality: both sides equal `#{τ | a ∈ T τ ∧ b ∈ T τ}`!
  have hL : intEvent fInt'.w {.orig a} {.orig b} =
      (Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ).card := by
    unfold intEvent; dsimp only [fInt', w']
    rw [Finset.card_eq_sum_ones]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ)
      (t := Finset.univ.filter fun J => MeetsBoth {.orig a} {.orig b} J)
      (g := T') (f := fun _ => 1)
      (fun τ hτ => by
        have ⟨ha, hb⟩ := (Finset.mem_filter.1 hτ).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨.orig a, Finset.mem_inter.2 ⟨(hT'_mem τ _).2 ha, Finset.mem_singleton_self _⟩⟩,
          ⟨.orig b, Finset.mem_inter.2 ⟨(hT'_mem τ _).2 hb, Finset.mem_singleton_self _⟩⟩⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hEq
      have hmb := (Finset.mem_filter.1 hJ).2
      simp only [MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right] at hmb
      exact ⟨⟨(hT'_mem τ _).1 (hEq.symm ▸ hmb.1), (hT'_mem τ _).1 (hEq.symm ▸ hmb.2)⟩, hEq⟩
    · intro h; exact h.2
  have hR : intEvent fInt.w {a} {b} =
      (Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ).card := by
    unfold intEvent
    rw [Finset.card_eq_sum_ones]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ)
      (t := Finset.univ.filter fun I => MeetsBoth {a} {b} I)
      (g := T) (f := fun _ => 1)
      (fun τ hτ => by
        have ⟨ha, hb⟩ := (Finset.mem_filter.1 hτ).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨a, Finset.mem_inter.2 ⟨ha, Finset.mem_singleton_self _⟩⟩,
          ⟨b, Finset.mem_inter.2 ⟨hb, Finset.mem_singleton_self _⟩⟩⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [← hT I, Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hEq
      have hmb := (Finset.mem_filter.1 hI).2
      simp only [MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right] at hmb
      exact ⟨⟨hEq.symm ▸ hmb.1, hEq.symm ▸ hmb.2⟩, hEq⟩
    · intro h; exact h.2
  exact hL.trans hR.symm

/-! ### Part 5: Simultaneous real lifting via product coupling (`Fintype.prod_sum`) -/

/-- **Simultaneous real completeness across ALL `c` crossings**: every weight-3 fractional
coloring `f` of a triangle-covered graph `G` lifts to a weight-3 fractional coloring `f'` of
`planarizeGraph D` with identical joint event masses on EVERY subset `E ⊆ V`! -/
theorem planarizeGraph_lift_real {G : SimpleGraph V} (D : GeneralDrawing G)
    (htri : ∀ v : V, ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)
    (f : FracColoring G) (hf : f.weight = 3) :
    ∃ f' : FracColoring (planarizeGraph D), f'.weight = 3 ∧
      ∀ E : Finset V,
        (∑ J ∈ Finset.univ.filter (fun J : Finset (PlanVert V (Crossing D)) =>
          E.image PlanVert.orig ⊆ J), f'.w J) =
        (∑ I ∈ Finset.univ.filter (fun I : Finset V => E ⊆ I), f.w I) := by
  classical
  choose triA triB htriA htriAB htriB using htri
  have hcov1 : ∀ v : V, cov f.w v = 1 := fun v =>
    cov_eq_one_of_tri f hf (htriA v) (htriAB v) (htriB v)
  -- For each crossing `c`, define its `(1, 1)` marginal `mc c ∈ [0, 1]` and conditional 6-way law `π c I k`.
  let mc : Crossing D → ℝ := fun c =>
    ∑ I ∈ Finset.univ.filter (fun I : Finset V => c.1.1.1.1 ∈ I ∧ c.1.2.1.1 ∈ I), f.w I
  have hmc_bounds : ∀ c : Crossing D, 0 ≤ mc c ∧ mc c ≤ 1 := by
    intro c
    refine ⟨Finset.sum_nonneg fun I _ => f.nonneg I, ?_⟩
    rw [← hcov1 c.1.1.1.1]; unfold cov mc
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun I hI =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hI).2.1⟩) (fun _ _ _ => f.nonneg _)
  let π : Crossing D → Finset V → Fin 6 → ℝ := fun c I k =>
    let u1 := c.1.1.1.1; let u2 := c.1.2.1.1; let m := mc c
    if u1 ∈ I then
      if u2 ∈ I then (if k = 0 then 1 else 0)
      else (if k = 3 then 1 else 0)
    else if u2 ∈ I then (if k = 4 then 1 else 0)
    else
      if k = 1 then m / (1 + m)
      else if k = 2 then m / (1 + m)
      else if k = 5 then (1 - m) / (1 + m)
      else 0
  have hπ_nn : ∀ c I k, 0 ≤ π c I k := by
    intro c I k; obtain ⟨hm0, hm1⟩ := hmc_bounds c
    have h1m : 0 < 1 + mc c := by linarith
    dsimp only [π]
    by_cases h1 : c.1.1.1.1 ∈ I <;> by_cases h2 : c.1.2.1.1 ∈ I <;>
      simp only [h1, h2, ↓reduceIte] <;> split_ifs <;>
      first | exact zero_le_one | exact le_rfl | exact div_nonneg (by linarith) h1m.le
  have hπ_sum : ∀ c I, ∑ k : Fin 6, π c I k = 1 := by
    intro c I; obtain ⟨hm0, _⟩ := hmc_bounds c
    have h1m : (1 + mc c) ≠ 0 := by linarith
    rw [Fin.sum_univ_six]; dsimp only [π]
    by_cases h1 : c.1.1.1.1 ∈ I <;> by_cases h2 : c.1.2.1.1 ∈ I
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      norm_num; field_simp [h1m]; ring
  let sideOrig (c : Crossing D) (sd : Fin 2) : V :=
    if sd = 0 then c.1.1.1.1 else c.1.2.1.1
  let liftIS (I : Finset V) (σ : Crossing D → Fin 6) : Finset (PlanVert V (Crossing D)) :=
    Finset.univ.filter fun p => match p with
      | .orig v => v ∈ I
      | .x25 c u => u ∈ x25Class6 (σ c)
      | .diam c sd k => (if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)) ∈ I
  let w' : Finset (PlanVert V (Crossing D)) → ℝ := fun J =>
    ∑ I : Finset V, ∑ σ : Crossing D → Fin 6,
      if liftIS I σ = J then f.w I * ∏ c : Crossing D, π c I (σ c) else 0
  -- Key collapse lemma: summing `w' J` over `{J | P J}` equals `∑ I, ∑ σ, if P (liftIS I σ) then ...`!
  have hsum_P : ∀ (P : Finset (PlanVert V (Crossing D)) → Prop) [DecidablePred P],
      (∑ J ∈ Finset.univ.filter P, w' J) =
      ∑ I : Finset V, f.w I * ∑ σ : Crossing D → Fin 6,
        if P (liftIS I σ) then ∏ c : Crossing D, π c I (σ c) else 0 := by
    intro P _
    rw [Finset.sum_filter]
    dsimp only [w']
    have h1 : ∀ J, (if P J then ∑ I, ∑ σ, if liftIS I σ = J then f.w I * ∏ c, π c I (σ c) else 0 else 0) =
        ∑ I, ∑ σ, if liftIS I σ = J then (if P J then f.w I * ∏ c, π c I (σ c) else 0) else 0 := by
      intro J; by_cases hP : P J <;> simp [hP]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (liftIS I σ)]
    · by_cases hP : P (liftIS I σ) <;> simp [hP]
    · intro J _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Product sum equals `1` for every `I`!
  have hprod_one : ∀ I : Finset V, (∑ σ : Crossing D → Fin 6, ∏ c : Crossing D, π c I (σ c)) = 1 := by
    intro I
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun c _ => hπ_sum c I
  -- Marginal at a single crossing `c0` collapses to `∑_{k ∈ K} π c0 I k`!
  have hprod_marg : ∀ (I : Finset V) (c0 : Crossing D) (K : Fin 6 → Prop) [DecidablePred K],
      (∑ σ : Crossing D → Fin 6, if K (σ c0) then ∏ c : Crossing D, π c I (σ c) else 0) =
      ∑ k : Fin 6, if K k then π c0 I k else 0 := by
    intro I c0 K _
    let g : Crossing D → Fin 6 → ℝ := fun c k => if c = c0 then (if K k then π c I k else 0) else π c I k
    have hrewrite : ∀ σ : Crossing D → Fin 6,
        (if K (σ c0) then ∏ c : Crossing D, π c I (σ c) else 0) = ∏ c : Crossing D, g c (σ c) := by
      intro σ
      by_cases hK : K (σ c0)
      · rw [ite_eq_left hK]
        refine Finset.prod_congr rfl fun c _ => ?_
        dsimp only [g]; by_cases hc : c = c0 <;> simp [hc, hK]
      · rw [ite_eq_right hK]
        symm; refine Finset.prod_eq_zero (Finset.mem_univ c0) ?_
        simp [g, hK]
    simp_rw [hrewrite, ← Fintype.prod_sum]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c0)]
    have herase : ∏ c ∈ Finset.univ.erase c0, ∑ k : Fin 6, g c k = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      have hne : c ≠ c0 := (Finset.mem_erase.1 hc).1
      simp only [g, hne, ↓reduceIte]; exact hπ_sum c I
    rw [herase, mul_one]
    simp [g]
  -- Exact event-mass identity on every `E ⊆ V`!
  have hevent : ∀ E : Finset V,
      (∑ J ∈ Finset.univ.filter (fun J : Finset (PlanVert V (Crossing D)) => E.image PlanVert.orig ⊆ J), w' J) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset V => E ⊆ I), f.w I := by
    intro E
    rw [hsum_P, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hiff : ∀ σ, (E.image PlanVert.orig ⊆ liftIS I σ) ↔ E ⊆ I := fun σ => by
      constructor
      · intro h v hv
        have := h (Finset.mem_image_of_mem _ hv)
        exact (Finset.mem_filter.1 this).2
      · intro h x hx
        rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h hv⟩
    simp_rw [hiff]
    by_cases hE : E ⊆ I
    · simp [hE, hprod_one I]
    · simp [hE]
  -- Nonnegativity, independence, and coverage!
  have hw'_nn : ∀ J, 0 ≤ w' J := fun J =>
    Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun σ _ => by
      split_ifs
      · exact mul_nonneg (f.nonneg I) (Finset.prod_nonneg fun c _ => hπ_nn c I (σ c))
      · exact le_rfl
  have hw'_indep : ∀ J : Finset (PlanVert V (Crossing D)),
      ¬ (planarizeGraph D).IsIndepSet (J : Set (PlanVert V (Crossing D))) → w' J = 0 := by
    intro J hJ
    refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with heq
    · subst heq
      by_cases h0 : f.w I * ∏ c : Crossing D, π c I (σ c) = 0
      · exact h0
      · exfalso; apply hJ
        have hfI : f.w I ≠ 0 := left_ne_zero_of_mul h0
        have hIG : G.IsIndepSet (I : Set V) := by by_contra hn; exact hfI (f.indep I hn)
        have hπ_ne : ∀ c : Crossing D, π c I (σ c) ≠ 0 := fun c hc =>
          right_ne_zero_of_mul h0 (Finset.prod_eq_zero (Finset.mem_univ c) hc)
        have hterm_c : ∀ c : Crossing D,
            ((0 : Fin 25) ∈ x25Class6 (σ c) ↔ c.1.1.1.1 ∈ I) ∧
            ((2 : Fin 25) ∈ x25Class6 (σ c) ↔ c.1.1.1.1 ∈ I) ∧
            ((1 : Fin 25) ∈ x25Class6 (σ c) ↔ c.1.2.1.1 ∈ I) ∧
            ((3 : Fin 25) ∈ x25Class6 (σ c) ↔ c.1.2.1.1 ∈ I) := by
          intro c
          have hne := hπ_ne c
          have ht := x25Class6_terminals (σ c)
          dsimp only [π] at hne
          by_cases h1 : c.1.1.1.1 ∈ I <;> by_cases h2 : c.1.2.1.1 ∈ I
          · simp only [h1, h2, ↓reduceIte] at hne
            have hσ : σ c = 0 := by by_contra h; simp [h] at hne
            rw [hσ]; simp [h1, h2]; decide
          · simp only [h1, h2, ↓reduceIte] at hne
            have hσ : σ c = 3 := by by_contra h; simp [h] at hne
            rw [hσ]; simp [h1, h2]; decide
          · simp only [h1, h2, ↓reduceIte] at hne
            have hσ : σ c = 4 := by by_contra h; simp [h] at hne
            rw [hσ]; simp [h1, h2]; decide
          · simp only [h1, h2, ↓reduceIte] at hne
            have hσ : σ c = 1 ∨ σ c = 2 ∨ σ c = 5 := by
              by_contra h; push Not at h; simp [h.1, h.2.1, h.2.2] at hne
            rcases hσ with hσ | hσ | hσ <;> (rw [hσ]; simp [h1, h2]; decide)
        -- Independence of `liftIS I σ` follows verbatim from `hIG`, `x25Class6_indep`, and `hterm_c`!
        have hnoG : ∀ a b : V, G.Adj a b → ¬ (a ∈ I ∧ b ∈ I) := fun a b hab ⟨ha, hb⟩ =>
          hIG (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (G.ne_of_adj hab) hab
        have hseg_start : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
            segStart D e j ∈ liftIS I σ ↔ e.1.1 ∈ I := by
          intro e j; simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and]
          unfold segStart; split_ifs with hj0
          · exact Iff.rfl
          · set prev := (ordC D e ⟨j.val - 1, by omega⟩).1
            have hp_or : prev.1.1 = e ∨ prev.1.2 = e := (Finset.mem_filter.1 (ordC D e ⟨j.val - 1, by omega⟩).2).2
            unfold sideOn outPort; dsimp only; split_ifs with h1
            · have ht := (hterm_c prev).2.1; rw [h1] at ht; exact ht
            · have h2 : prev.1.2 = e := hp_or.resolve_left h1
              have ht := (hterm_c prev).2.2.2; rw [h2] at ht; exact ht
        have hseg_end : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
            segEnd D e j ∈ liftIS I σ ↔ e.1.1 ∈ I := by
          intro e j; simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and]; unfold segEnd
          set cur := (ordC D e j).1
          have hc_or : cur.1.1 = e ∨ cur.1.2 = e := (Finset.mem_filter.1 (ordC D e j).2).2
          unfold sideOn inPort; dsimp only; split_ifs with h1
          · have ht := (hterm_c cur).1; rw [h1] at ht; exact ht
          · have h2 : cur.1.2 = e := hc_or.resolve_left h1
            have ht := (hterm_c cur).2.2.1; rw [h2] at ht; exact ht
        have hside_eq : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
            sideOrig (ordC D e j).1 (sideOn e (ordC D e j).1) = e.1.1 := by
          intro e j; set cur := (ordC D e j).1
          have hc_or : cur.1.1 = e ∨ cur.1.2 = e := (Finset.mem_filter.1 (ordC D e j).2).2
          unfold sideOrig sideOn
          by_cases h1 : cur.1.1 = e
          · simp [h1]
          · have h2 : cur.1.2 = e := hc_or.resolve_left h1; simp [h1, h2]
        have hdir_no : ∀ a b, PlanDirAdj D a b → a ∈ liftIS I σ → b ∈ liftIS I σ → False := by
          rintro a b (⟨c, u, w, rfl, rfl, hadjX⟩ | ⟨e, _, rfl, rfl⟩ | ⟨e, j, hcase⟩ | ⟨e, hm, rfl, rfl⟩) ha hb
          · simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact x25Class6_indep (σ c) (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
              (x25Graph.ne_of_adj hadjX) hadjX
          · simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact hnoG _ _ e.2.1 ⟨ha, hb⟩
          · have hso := hside_eq e j
            rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
            · have h1 := (hseg_start e j).1 ha
              simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and, hso, ↓reduceIte] at hb
              exact hnoG _ _ (htriA e.1.1) ⟨h1, hb⟩
            · have h1 := (hseg_start e j).1 ha
              simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and, hso,
                Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hb
              exact hnoG _ _ (G.symm.symm _ _ (htriB e.1.1)) ⟨h1, hb⟩
            · simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and, hso,
                ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at ha hb
              exact hnoG _ _ (htriAB e.1.1) ⟨ha, hb⟩
            · have h2 := (hseg_end e j).1 hb
              simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and, hso, ↓reduceIte] at ha
              exact hnoG _ _ (htriA e.1.1) ⟨h2, ha⟩
            · have h2 := (hseg_end e j).1 hb
              simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and, hso,
                Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at ha
              exact hnoG _ _ (G.symm.symm _ _ (htriB e.1.1)) ⟨h2, ha⟩
          · set last := (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
            have hl_or : last.1.1 = e ∨ last.1.2 = e :=
              (Finset.mem_filter.1 (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2).2
            simp only [liftIS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have he1 : e.1.1 ∈ I := by
              unfold sideOn outPort at ha; split_ifs at ha with h1
              · have ht := (hterm_c last).2.1; rw [h1] at ht; exact ht.1 ha
              · have h2 : last.1.2 = e := hl_or.resolve_left h1
                have ht := (hterm_c last).2.2.2; rw [h2] at ht; exact ht.1 ha
            exact hnoG _ _ e.2.1 ⟨he1, hb⟩
        intro x hx y hy _ hadj
        rcases hadj with h1 | h2
        · exact hdir_no x y h1 (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hy)
        · exact hdir_no y x h2 (Finset.mem_coe.1 hy) (Finset.mem_coe.1 hx)
    · rfl
  have hw'_cov : ∀ p : PlanVert V (Crossing D), 1 ≤ cov w' p := by
    intro p
    cases p with
    | orig v =>
      have hE := hevent {v}
      have hcov_eq : cov w' (.orig v) = cov f.w v := by
        unfold cov; convert hE using 2 <;> (ext J; simp)
      rw [hcov_eq]; exact f.cover v
    | diam c sd k =>
      let v0 := if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)
      have hcov_eq : cov w' (.diam c sd k) = cov f.w v0 := by
        unfold cov
        rw [hsum_P, Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        have hiff : ∀ σ, (PlanVert.diam c sd k ∈ liftIS I σ) ↔ v0 ∈ I := fun σ => by
          simp [liftIS, v0]
        simp_rw [hiff]
        by_cases hv : v0 ∈ I <;> simp [hv, hprod_one I]
      rw [hcov_eq]; exact f.cover v0
    | x25 c u =>
      unfold cov
      rw [hsum_P]
      have hmarg : ∀ I : Finset V,
          (∑ σ : Crossing D → Fin 6,
            if PlanVert.x25 c u ∈ liftIS I σ then ∏ c' : Crossing D, π c' I (σ c') else 0) =
          ∑ k : Fin 6, if u ∈ x25Class6 k then π c I k else 0 := by
        intro I
        have hiff : ∀ σ, (PlanVert.x25 c u ∈ liftIS I σ) ↔ u ∈ x25Class6 (σ c) := fun σ => by
          simp [liftIS]
        simp_rw [hiff]
        exact hprod_marg I c (fun k => u ∈ x25Class6 k)
      simp_rw [hmarg, Finset.mul_sum]
      rw [Finset.sum_comm]
      -- Now evaluate the 6 stratum sums for crossing `c`!
      set u1 := c.1.1.1.1; set u2 := c.1.2.1.1; set m := mc c
      have hm0 := (hmc_bounds c).1; have h1m : 0 < 1 + m := by linarith
      have hW10 : (∑ I ∈ Finset.univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), f.w I) = 1 - m := by
        have hdisj : Disjoint (Finset.univ.filter fun I : Finset V => u1 ∈ I ∧ u2 ∈ I)
            (Finset.univ.filter fun I : Finset V => u1 ∈ I ∧ u2 ∉ I) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1.2
        have hun : (Finset.univ.filter fun I : Finset V => u1 ∈ I ∧ u2 ∈ I) ∪
            (Finset.univ.filter fun I : Finset V => u1 ∈ I ∧ u2 ∉ I) =
            Finset.univ.filter fun I : Finset V => u1 ∈ I := by
          ext I; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hsum := Finset.sum_union hdisj (f := f.w)
        rw [hun] at hsum
        have hc1 := hcov1 u1; unfold cov at hc1
        dsimp only [m, mc] at hsum ⊢; linarith
      have hW01 : (∑ I ∈ Finset.univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), f.w I) = 1 - m := by
        have hdisj : Disjoint (Finset.univ.filter fun I : Finset V => u1 ∈ I ∧ u2 ∈ I)
            (Finset.univ.filter fun I : Finset V => u1 ∉ I ∧ u2 ∈ I) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1
        have hun : (Finset.univ.filter fun I : Finset V => u1 ∈ I ∧ u2 ∈ I) ∪
            (Finset.univ.filter fun I : Finset V => u1 ∉ I ∧ u2 ∈ I) =
            Finset.univ.filter fun I : Finset V => u2 ∈ I := by
          ext I; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hsum := Finset.sum_union hdisj (f := f.w)
        rw [hun] at hsum
        have hc2 := hcov1 u2; unfold cov at hc2
        dsimp only [m, mc] at hsum ⊢; linarith
      have hW00 : (∑ I ∈ Finset.univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), f.w I) = 1 + m := by
        have htot : m + (∑ I ∈ Finset.univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), f.w I) +
            (∑ I ∈ Finset.univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), f.w I) +
            (∑ I ∈ Finset.univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), f.w I) = f.weight := by
          dsimp only [m, mc, FracColoring.weight]
          simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => by by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [u1, u2, h1, h2]
        linarith
      have hterm : ∀ k : Fin 6,
          (∑ I : Finset V, f.w I * if u ∈ x25Class6 k then π c I k else 0) =
          if u ∈ x25Class6 k then
            match k with
            | ⟨0, _⟩ => m | ⟨1, _⟩ => m | ⟨2, _⟩ => m
            | ⟨3, _⟩ => 1 - m | ⟨4, _⟩ => 1 - m | ⟨5, _⟩ => 1 - m
          else 0 := by
        intro k
        by_cases hu : u ∈ x25Class6 k
        · simp only [hu, ↓reduceIte]
          fin_cases k
          · show (∑ I, f.w I * π c I 0) = m
            dsimp only [m, mc, π]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun I _ => by
              by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [u1, u2, h1, h2]
          · show (∑ I, f.w I * π c I 1) = m
            have h1 : (∑ I, f.w I * π c I 1) = (m / (1 + m)) * ∑ I ∈ Finset.univ.filter (fun I => u1 ∉ I ∧ u2 ∉ I), f.w I := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun I _ => by
                dsimp only [π]; by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [u1, u2, m, h1, h2, mul_comm]
            rw [h1, hW00]; exact div_mul_cancel₀ m h1m.ne'
          · show (∑ I, f.w I * π c I 2) = m
            have h1 : (∑ I, f.w I * π c I 2) = (m / (1 + m)) * ∑ I ∈ Finset.univ.filter (fun I => u1 ∉ I ∧ u2 ∉ I), f.w I := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun I _ => by
                dsimp only [π]; by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [u1, u2, m, h1, h2, mul_comm]
            rw [h1, hW00]; exact div_mul_cancel₀ m h1m.ne'
          · show (∑ I, f.w I * π c I 3) = 1 - m
            rw [← hW10, Finset.sum_filter]
            refine Finset.sum_congr rfl fun I _ => by
              dsimp only [π]; by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [u1, u2, h1, h2]
          · show (∑ I, f.w I * π c I 4) = 1 - m
            rw [← hW01, Finset.sum_filter]
            refine Finset.sum_congr rfl fun I _ => by
              dsimp only [π]; by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [u1, u2, h1, h2]
          · show (∑ I, f.w I * π c I 5) = 1 - m
            have h1 : (∑ I, f.w I * π c I 5) = ((1 - m) / (1 + m)) * ∑ I ∈ Finset.univ.filter (fun I => u1 ∉ I ∧ u2 ∉ I), f.w I := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun I _ => by
                dsimp only [π]; by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [u1, u2, m, h1, h2, mul_comm]
            rw [h1, hW00]; exact div_mul_cancel₀ (1 - m) h1m.ne'
        · simp [hu]
      simp_rw [hterm]
      rw [Fin.sum_univ_six]; dsimp only
      have hEq1 : ((if u ∈ x25Class6 0 then 1 else 0) + (if u ∈ x25Class6 1 then 1 else 0) +
          (if u ∈ x25Class6 2 then 1 else 0) : ℕ) = 1 :=
        (by decide : ∀ x : Fin 25, ((if x ∈ x25Class6 0 then 1 else 0) + (if x ∈ x25Class6 1 then 1 else 0) +
          (if x ∈ x25Class6 2 then 1 else 0) : ℕ) = 1) u
      have hNeq1 : ((if u ∈ x25Class6 3 then 1 else 0) + (if u ∈ x25Class6 4 then 1 else 0) +
          (if u ∈ x25Class6 5 then 1 else 0) : ℕ) = 1 :=
        (by decide : ∀ x : Fin 25, ((if x ∈ x25Class6 3 then 1 else 0) + (if x ∈ x25Class6 4 then 1 else 0) +
          (if x ∈ x25Class6 5 then 1 else 0) : ℕ) = 1) u
      split_ifs at hEq1 hNeq1 ⊢ <;> first | omega | linarith
  let f' : FracColoring (planarizeGraph D) := {
    w := w'
    nonneg := hw'_nn
    indep := hw'_indep
    cover := hw'_cov }
  have hwt' : f'.weight = 3 := by
    have hE := hevent ∅
    simp only [Finset.image_empty, Finset.empty_subset, Finset.filter_true] at hE
    exact hE.trans hf
  exact ⟨f', hwt', hevent⟩

/-! ### Part 6: Genuine `ℝ²` straight-line planarity (`planarizeGraph_isPlanar`) & degree bound -/

/-- Helper: any finite family of strictly positive reals has a strictly positive common lower bound. -/
lemma exists_pos_lt_all {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r < f i := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let m := (Finset.univ : Finset ι).inf' hne f
    have hm : 0 < m := (Finset.lt_inf'_iff hne).2 fun i _ => hf i
    refine ⟨m / 2, by linarith, fun i => ?_⟩
    have hle : m ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
    linarith
  · refine ⟨1, one_pos, fun i => False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩

/-- Helper: Euclidean distance bound `√(distSq a c) ≤ √(distSq a b) + √(distSq b c)`. -/
lemma sqrt_distSq_triangle (a b c : ℝ × ℝ) :
    Real.sqrt (distSq a c) ≤ Real.sqrt (distSq a b) + Real.sqrt (distSq b c) := by
  have hnn1 : 0 ≤ Real.sqrt (distSq a b) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (distSq b c) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq (add_nonneg hnn1 hnn2)]
  apply Real.sqrt_le_sqrt
  rw [add_sq, Real.sq_sqrt (distSq_nonneg a b), Real.sq_sqrt (distSq_nonneg b c)]
  -- Need `distSq a c ≤ distSq a b + distSq b c + 2 * √(distSq a b * distSq b c)`.
  have hdiff : distSq a c - distSq a b - distSq b c =
      2 * ((b.1 - a.1) * (c.1 - b.1) + (b.2 - a.2) * (c.2 - b.2)) := by
    unfold distSq; ring
  have hcs : ((b.1 - a.1) * (c.1 - b.1) + (b.2 - a.2) * (c.2 - b.2)) ^ 2 ≤
      distSq a b * distSq b c := by
    unfold distSq
    have : distSq a b * distSq b c - ((b.1 - a.1) * (c.1 - b.1) + (b.2 - a.2) * (c.2 - b.2)) ^ 2 =
        ((b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)) ^ 2 := by unfold distSq; ring
    nlinarith [sq_nonneg ((b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))]
  have hle : (b.1 - a.1) * (c.1 - b.1) + (b.2 - a.2) * (c.2 - b.2) ≤
      Real.sqrt (distSq a b) * Real.sqrt (distSq b c) := by
    rw [← Real.sqrt_mul (distSq_nonneg a b)]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  linarith

/-- Inverse of `affBox q ε w1 w2`: recovers affine `(u, v)` coordinates of any point `p ∈ ℝ²`. -/
noncomputable def affCoord (q : ℝ × ℝ) (ε : ℝ) (w1 w2 : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let det := w1.1 * w2.2 - w1.2 * w2.1
  let dx := (p.1 - q.1) / ε
  let dy := (p.2 - q.2) / ε
  ((dx * w2.2 - dy * w2.1) / det, (w1.1 * dy - w1.2 * dx) / det)

lemma affCoord_affBox {q : ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) {w1 w2 : ℝ × ℝ}
    (hdet : w1.1 * w2.2 - w1.2 * w2.1 ≠ 0) (r : ℝ × ℝ) :
    affCoord q ε w1 w2 (affBox q ε w1 w2 r) = r := by
  unfold affCoord affBox; dsimp only
  set det := w1.1 * w2.2 - w1.2 * w2.1
  have hdet' : det ≠ 0 := hdet
  ext <;> (dsimp only; field_simp [hε, hdet']; dsimp only [det]; ring)

lemma affCoord_segPoint (q : ℝ × ℝ) (ε : ℝ) (w1 w2 a b : ℝ × ℝ) (t : ℝ) :
    affCoord q ε w1 w2 (segPoint a b t) =
      segPoint (affCoord q ε w1 w2 a) (affCoord q ε w1 w2 b) t := by
  unfold affCoord segPoint; dsimp only
  ext <;> (dsimp only; ring)

/-- Exact extreme-coordinate characterization of the four terminals of `x25Unit`:
for ANY `u, w : Fin 25` and `t ∈ [0, 1]`, `r = segPoint (x25Unit u) (x25Unit w) t` satisfies
`|r.1| + |r.2| ≤ 1`, and hits `r.1 = 1` ONLY at terminal `0`, `r.1 = -1` ONLY at `2`,
`r.2 = 1` ONLY at `1`, `r.2 = -1` ONLY at `3`! -/
lemma x25Unit_seg_extremes (u w : Fin 25) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let r := segPoint (x25Unit u) (x25Unit w) t
    (|r.1| + |r.2| ≤ 1) ∧
    (r.1 ≤ 1 ∧ (r.1 = 1 → (u = 0 ∧ t = 0) ∨ (w = 0 ∧ t = 1) ∨ (u = 0 ∧ w = 0))) ∧
    (-1 ≤ r.1 ∧ (r.1 = -1 → (u = 2 ∧ t = 0) ∨ (w = 2 ∧ t = 1) ∨ (u = 2 ∧ w = 2))) ∧
    (r.2 ≤ 1 ∧ (r.2 = 1 → (u = 1 ∧ t = 0) ∨ (w = 1 ∧ t = 1) ∨ (u = 1 ∧ w = 1))) ∧
    (-1 ≤ r.2 ∧ (r.2 = -1 → (u = 3 ∧ t = 0) ∨ (w = 3 ∧ t = 1) ∨ (u = 3 ∧ w = 3))) := by
  have hlt0 : ∀ x : Fin 25, x ≠ 0 → (x25Unit x).1 < 1 := by
    intro x hx
    have h : ∀ y : Fin 25, y ≠ 0 → (x25BoxCoords y).1 < 1000 := by decide
    have hy : ((x25BoxCoords x).1 : ℝ) < 1000 := by exact_mod_cast h x hx
    unfold x25Unit; dsimp only; linarith
  have hgt2 : ∀ x : Fin 25, x ≠ 2 → -1 < (x25Unit x).1 := by
    intro x hx
    have h : ∀ y : Fin 25, y ≠ 2 → -1000 < (x25BoxCoords y).1 := by decide
    have hy : (-1000 : ℝ) < (x25BoxCoords x).1 := by exact_mod_cast h x hx
    unfold x25Unit; dsimp only; linarith
  have hlt1 : ∀ x : Fin 25, x ≠ 1 → (x25Unit x).2 < 1 := by
    intro x hx
    have h : ∀ y : Fin 25, y ≠ 1 → (x25BoxCoords y).2 < 1000 := by decide
    have hy : ((x25BoxCoords x).2 : ℝ) < 1000 := by exact_mod_cast h x hx
    unfold x25Unit; dsimp only; linarith
  have hgt3 : ∀ x : Fin 25, x ≠ 3 → -1 < (x25Unit x).2 := by
    intro x hx
    have h : ∀ y : Fin 25, y ≠ 3 → -1000 < (x25BoxCoords y).2 := by decide
    have hy : (-1000 : ℝ) < (x25BoxCoords x).2 := by exact_mod_cast h x hx
    unfold x25Unit; dsimp only; linarith
  have hu := x25Unit_l1_le u
  have hw := x25Unit_l1_le w
  have hu1 : |(x25Unit u).1| ≤ 1 := by linarith [abs_nonneg (x25Unit u).2]
  have hu2 : |(x25Unit u).2| ≤ 1 := by linarith [abs_nonneg (x25Unit u).1]
  have hw1 : |(x25Unit w).1| ≤ 1 := by linarith [abs_nonneg (x25Unit w).2]
  have hw2 : |(x25Unit w).2| ≤ 1 := by linarith [abs_nonneg (x25Unit w).1]
  have ⟨hu1l, hu1u⟩ := abs_le.1 hu1
  have ⟨hu2l, hu2u⟩ := abs_le.1 hu2
  have ⟨hw1l, hw1u⟩ := abs_le.1 hw1
  have ⟨hw2l, hw2u⟩ := abs_le.1 hw2
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold segPoint; dsimp only
    have h1 : |(1 - t) * (x25Unit u).1 + t * (x25Unit w).1| ≤
        (1 - t) * |(x25Unit u).1| + t * |(x25Unit w).1| := by
      calc _ ≤ |(1 - t) * (x25Unit u).1| + |t * (x25Unit w).1| := abs_add_le _ _
        _ = (1 - t) * |(x25Unit u).1| + t * |(x25Unit w).1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    have h2 : |(1 - t) * (x25Unit u).2 + t * (x25Unit w).2| ≤
        (1 - t) * |(x25Unit u).2| + t * |(x25Unit w).2| := by
      calc _ ≤ |(1 - t) * (x25Unit u).2| + |t * (x25Unit w).2| := abs_add_le _ _
        _ = (1 - t) * |(x25Unit u).2| + t * |(x25Unit w).2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    nlinarith
  · unfold segPoint; dsimp only; nlinarith
  · intro heq; unfold segPoint at heq; dsimp only at heq
    by_cases hu0 : u = 0 <;> by_cases hw0 : w = 0
    · exact Or.inr (Or.inr ⟨hu0, hw0⟩)
    · have := hlt0 w hw0; left; exact ⟨hu0, by nlinarith⟩
    · have := hlt0 u hu0; right; left; exact ⟨hw0, by nlinarith⟩
    · have h1 := hlt0 u hu0; have h2 := hlt0 w hw0
      have h1t : 0 ≤ 1 - t := by linarith
      have : (1 - t) * (x25Unit u).1 + t * (x25Unit w).1 < (1 - t) * 1 + t * 1 := by
        by_cases ht : t = 0
        · rw [ht]; linarith
        · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith
      linarith
  · unfold segPoint; dsimp only; nlinarith
  · intro heq; unfold segPoint at heq; dsimp only at heq
    by_cases hu2' : u = 2 <;> by_cases hw2' : w = 2
    · exact Or.inr (Or.inr ⟨hu2', hw2'⟩)
    · have := hgt2 w hw2'; left; exact ⟨hu2', by nlinarith⟩
    · have := hgt2 u hu2'; right; left; exact ⟨hw2', by nlinarith⟩
    · have h1 := hgt2 u hu2'; have h2 := hgt2 w hw2'
      have h1t : 0 ≤ 1 - t := by linarith
      have : (1 - t) * (-1) + t * (-1) < (1 - t) * (x25Unit u).1 + t * (x25Unit w).1 := by
        by_cases ht : t = 0
        · rw [ht]; linarith
        · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith
      linarith
  · unfold segPoint; dsimp only; nlinarith
  · intro heq; unfold segPoint at heq; dsimp only at heq
    by_cases hu1' : u = 1 <;> by_cases hw1' : w = 1
    · exact Or.inr (Or.inr ⟨hu1', hw1'⟩)
    · have := hlt1 w hw1'; left; exact ⟨hu1', by nlinarith⟩
    · have := hlt1 u hu1'; right; left; exact ⟨hw1', by nlinarith⟩
    · have h1 := hlt1 u hu1'; have h2 := hlt1 w hw1'
      have h1t : 0 ≤ 1 - t := by linarith
      have : (1 - t) * (x25Unit u).2 + t * (x25Unit w).2 < (1 - t) * 1 + t * 1 := by
        by_cases ht : t = 0
        · rw [ht]; linarith
        · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith
      linarith
  · unfold segPoint; dsimp only; nlinarith
  · intro heq; unfold segPoint at heq; dsimp only at heq
    by_cases hu3 : u = 3 <;> by_cases hw3 : w = 3
    · exact Or.inr (Or.inr ⟨hu3, hw3⟩)
    · have := hgt3 w hw3; left; exact ⟨hu3, by nlinarith⟩
    · have := hgt3 u hu3; right; left; exact ⟨hw3, by nlinarith⟩
    · have h1 := hgt3 u hu3; have h2 := hgt3 w hw3
      have h1t : 0 ≤ 1 - t := by linarith
      have : (1 - t) * (-1) + t * (-1) < (1 - t) * (x25Unit u).2 + t * (x25Unit w).2 := by
        by_cases ht : t = 0
        · rw [ht]; linarith
        · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith
      linarith

/-- Any point `affBox q ε w1 w2 r` with `|r.1| + |r.2| ≤ 1` and unit vectors `w1, w2` lies inside
the closed ball `B̄(q, ε)` (`distSq q _ ≤ ε ^ 2`). -/
lemma distSq_affBox_le {q : ℝ × ℝ} {ε : ℝ} (_hε : 0 ≤ ε) {w1 w2 : ℝ × ℝ}
    (hw1 : w1.1 ^ 2 + w1.2 ^ 2 = 1) (hw2 : w2.1 ^ 2 + w2.2 ^ 2 = 1)
    {r : ℝ × ℝ} (hr : |r.1| + |r.2| ≤ 1) :
    distSq q (affBox q ε w1 w2 r) ≤ ε ^ 2 := by
  unfold distSq affBox; dsimp only
  have hcs : |w1.1 * w2.1 + w1.2 * w2.2| ≤ 1 := by
    rw [abs_le]
    have : (w1.1 * w2.1 + w1.2 * w2.2) ^ 2 + (w1.1 * w2.2 - w1.2 * w2.1) ^ 2 =
        (w1.1 ^ 2 + w1.2 ^ 2) * (w2.1 ^ 2 + w2.2 ^ 2) := by ring
    have hsq : (w1.1 * w2.1 + w1.2 * w2.2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w1.1 * w2.2 - w1.2 * w2.1)]
    constructor <;> nlinarith
  have hab : r.1 * r.2 * (w1.1 * w2.1 + w1.2 * w2.2) ≤ |r.1| * |r.2| := by
    calc r.1 * r.2 * (w1.1 * w2.1 + w1.2 * w2.2)
        ≤ |r.1 * r.2 * (w1.1 * w2.1 + w1.2 * w2.2)| := le_abs_self _
      _ = |r.1| * |r.2| * |w1.1 * w2.1 + w1.2 * w2.2| := by rw [abs_mul, abs_mul]
      _ ≤ |r.1| * |r.2| * 1 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |r.1| * |r.2| := mul_one _
  have h1 : (q.1 - (q.1 + ε * (r.1 * w1.1 + r.2 * w2.1))) ^ 2 +
            (q.2 - (q.2 + ε * (r.1 * w1.2 + r.2 * w2.2))) ^ 2 =
            ε ^ 2 * (r.1 ^ 2 * (w1.1 ^ 2 + w1.2 ^ 2) + r.2 ^ 2 * (w2.1 ^ 2 + w2.2 ^ 2) +
              2 * (r.1 * r.2 * (w1.1 * w2.1 + w1.2 * w2.2))) := by ring
  rw [h1, hw1, hw2]
  have hsq : r.1 ^ 2 + r.2 ^ 2 + 2 * (|r.1| * |r.2|) = (|r.1| + |r.2|) ^ 2 := by
    rw [add_sq, sq_abs, sq_abs]; ring
  have hle1 : (|r.1| + |r.2|) ^ 2 ≤ 1 := by
    have : 0 ≤ |r.1| + |r.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  nlinarith [sq_nonneg ε]

/-- Local straight-line planarity of the 4-vertex skinny diamond `{A, B, d0, d1}` (`5` edges:
`(A, d0), (A, d1), (d0, d1), (d0, B), (d1, B)`) in the orthonormal frame `(e, n)`! -/
lemma diamond_local_embed {A : ℝ × ℝ} {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    let n : ℝ × ℝ := (-e.2, e.1)
    let pt : Fin 4 → ℝ × ℝ
      | ⟨0, _⟩ => A
      | ⟨1, _⟩ => (A.1 + L * e.1, A.2 + L * e.2)
      | ⟨2, _⟩ => (A.1 + (L / 2) * e.1 + δ * n.1, A.2 + (L / 2) * e.2 + δ * n.2)
      | ⟨3, _⟩ => (A.1 + (L / 2) * e.1 - δ * n.1, A.2 + (L / 2) * e.2 - δ * n.2)
    let G4 : SimpleGraph (Fin 4) := {
      Adj := fun i j => (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 2 ∨ i = 3)) ∨
        (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (j = 1 ∧ (i = 2 ∨ i = 3)) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      symm := ⟨fun _ _ h => by tauto⟩
      loopless := ⟨fun i h => by fin_cases i <;> simp at h⟩ }
    IsStraightLineEmbedding G4 pt := by
  intro n pt G4
  let ψ : ℝ × ℝ → ℝ × ℝ := fun uv =>
    (A.1 + (L / 2) * uv.1 * e.1 + δ * uv.2 * n.1,
     A.2 + (L / 2) * uv.1 * e.2 + δ * uv.2 * n.2)
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hx := congrArg Prod.fst hab; have hy := congrArg Prod.snd hab
    dsimp only [ψ, n] at hx hy
    have h1 : (L / 2) * (a.1 - b.1) = 0 := by
      have : (L / 2) * (a.1 - b.1) * (e.1 ^ 2 + e.2 ^ 2) = 0 := by
        linear_combination e.1 * hx + e.2 * hy
      rw [he, mul_one] at this; exact this
    have h2 : δ * (a.2 - b.2) = 0 := by
      have : δ * (a.2 - b.2) * (e.1 ^ 2 + e.2 ^ 2) = 0 := by
        linear_combination -e.2 * hx + e.1 * hy
      rw [he, mul_one] at this; exact this
    ext <;> [linarith [(mul_eq_zero.1 h1).resolve_left (by linarith)];
             linarith [(mul_eq_zero.1 h2).resolve_left hδ.ne']]
  have hψ_seg : ∀ a b t, segPoint (ψ a) (ψ b) t = ψ (segPoint a b t) := by
    intro a b t; unfold ψ segPoint; ext <;> ring
  have hψ_mem : ∀ a b p, ψ p ∈ ClosedSeg (ψ a) (ψ b) ↔ p ∈ ClosedSeg a b := by
    intro a b p; constructor
    · rintro ⟨t, ht0, ht1, hp⟩; rw [hψ_seg] at hp; exact ⟨t, ht0, ht1, hψ_inj hp⟩
    · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ht0, ht1, (hψ_seg a b t).symm⟩
  let baseCoords : Fin 4 → ℤ × ℤ
    | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (2, 0) | ⟨2, _⟩ => (1, 1) | ⟨3, _⟩ => (1, -1)
  let baseEdges : List (Fin 4 × Fin 4) := [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hbase_cov : ∀ u v : Fin 4, G4.Adj u v → (u, v) ∈ baseEdges ∨ (v, u) ∈ baseEdges := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp [G4, baseEdges] at huv ⊢
  have hbase_chk : checkIntEmbedding baseEdges baseCoords = true := by decide
  have hbase_emb : IsStraightLineEmbedding G4 (fun v => intToReal (baseCoords v)) :=
    isStraightLineEmbedding_of_intCheck baseEdges baseCoords hbase_cov hbase_chk
  have hpt_eq : ∀ v : Fin 4, pt v = ψ (intToReal (baseCoords v)) := by
    intro v; fin_cases v <;> (unfold pt ψ intToReal baseCoords; ext <;> (dsimp only; ring))
  have hsurj : ∀ p : ℝ × ℝ, ∃ uv : ℝ × ℝ, ψ uv = p := by
    intro p
    refine ⟨(((p.1 - A.1) * e.1 + (p.2 - A.2) * e.2) / (L / 2),
             ((p.1 - A.1) * (-e.2) + (p.2 - A.2) * e.1) / δ), ?_⟩
    unfold ψ n; dsimp only
    have hL2 : L / 2 ≠ 0 := by linarith
    ext
    · dsimp only; rw [mul_div_cancel₀ _ hL2, mul_div_cancel₀ _ hδ.ne']
      linear_combination (p.1 - A.1) * he
    · dsimp only; rw [mul_div_cancel₀ _ hL2, mul_div_cancel₀ _ hδ.ne']
      linear_combination (p.2 - A.2) * he
  refine ⟨?_, ?_, ?_⟩
  · intro u v h; rw [hpt_eq, hpt_eq] at h; exact hbase_emb.1 (hψ_inj h)
  · intro u v w huv hwu hwv
    rw [hpt_eq, hpt_eq, hpt_eq, hψ_mem]; exact hbase_emb.2.1 u v w huv hwu hwv
  · intro u v x y huv hxy hux huy hvx hvy
    rw [hpt_eq, hpt_eq, hpt_eq, hpt_eq, Set.disjoint_left]
    intro p hp1 hp2; obtain ⟨uv, rfl⟩ := hsurj p
    rw [hψ_mem] at hp1 hp2
    exact Set.disjoint_left.1 (hbase_emb.2.2 u v x y huv hxy hux huy hvx hvy) hp1 hp2

/-- Every point `p` on ANY of the 5 edges of the skinny diamond `{A, B, d0, d1}` satisfies:
(1) `p` lies in the `δ`-neighborhood of `ClosedSeg A B` (at projection `A + ξ • e`, `0 ≤ ξ ≤ L`, `|η| ≤ δ`);
(2) `|η| ≤ (2 * δ / L) * ξ` and `|η| ≤ (2 * δ / L) * (L - ξ)` (strict cone bounds at BOTH endpoints `A` and `B`!). -/
lemma diamond_point_frame {A : ℝ × ℝ} {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    let n : ℝ × ℝ := (-e.2, e.1)
    let B : ℝ × ℝ := (A.1 + L * e.1, A.2 + L * e.2)
    let d0 : ℝ × ℝ := (A.1 + (L / 2) * e.1 + δ * n.1, A.2 + (L / 2) * e.2 + δ * n.2)
    let d1 : ℝ × ℝ := (A.1 + (L / 2) * e.1 - δ * n.1, A.2 + (L / 2) * e.2 - δ * n.2)
    ∀ (x y : ℝ × ℝ),
      ((x = A ∧ (y = d0 ∨ y = d1)) ∨ (x = d0 ∧ y = d1) ∨ ((x = d0 ∨ x = d1) ∧ y = B)) →
      ∀ p ∈ ClosedSeg x y,
        ∃ ξ η : ℝ,
          0 ≤ ξ ∧ ξ ≤ L ∧ |η| ≤ δ ∧
          |η| ≤ (2 * δ / L) * ξ ∧ |η| ≤ (2 * δ / L) * (L - ξ) ∧
          p = (A.1 + ξ * e.1 - η * e.2, A.2 + ξ * e.2 + η * e.1) ∧
          distSq p (segPoint A B (ξ / L)) ≤ δ ^ 2 := by
  rintro n B d0 d1 x y hxy p ⟨t, ht0, ht1, rfl⟩
  have hbase : ∀ (ξ η : ℝ), 0 ≤ ξ → ξ ≤ L → |η| ≤ δ →
      |η| ≤ (2 * δ / L) * ξ → |η| ≤ (2 * δ / L) * (L - ξ) →
      segPoint x y t = (A.1 + ξ * e.1 - η * e.2, A.2 + ξ * e.2 + η * e.1) →
      ∃ ξ' η' : ℝ, 0 ≤ ξ' ∧ ξ' ≤ L ∧ |η'| ≤ δ ∧
        |η'| ≤ (2 * δ / L) * ξ' ∧ |η'| ≤ (2 * δ / L) * (L - ξ') ∧
        segPoint x y t = (A.1 + ξ' * e.1 - η' * e.2, A.2 + ξ' * e.2 + η' * e.1) ∧
        distSq (segPoint x y t) (segPoint A B (ξ' / L)) ≤ δ ^ 2 := by
    intro ξ η h1 h2 h3 h4 h5 hpt
    refine ⟨ξ, η, h1, h2, h3, h4, h5, hpt, ?_⟩
    rw [hpt]; unfold distSq segPoint B; dsimp only
    have hEq : (A.1 + ξ * e.1 - η * e.2 - ((1 - ξ / L) * A.1 + ξ / L * (A.1 + L * e.1))) ^ 2 +
        (A.2 + ξ * e.2 + η * e.1 - ((1 - ξ / L) * A.2 + ξ / L * (A.2 + L * e.2))) ^ 2 =
        η ^ 2 * (e.1 ^ 2 + e.2 ^ 2) := by field_simp [hL.ne']; ring
    rw [hEq, he, mul_one]
    have : η ^ 2 ≤ δ ^ 2 := by rw [← sq_abs η]; nlinarith [abs_nonneg η]
    exact this
  rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
  · refine hbase (t * (L / 2)) (t * δ) (by positivity) (by nlinarith) ?_ ?_ ?_ ?_
    · rw [abs_of_nonneg (by positivity)]; nlinarith
    · rw [abs_of_nonneg (by positivity)]; rw [show (2 * δ / L) * (t * (L / 2)) = t * δ by field_simp [hL.ne']]
    · rw [abs_of_nonneg (by positivity)]; rw [show (2 * δ / L) * (L - t * (L / 2)) = (2 - t) * δ by field_simp [hL.ne']]; nlinarith
    · unfold segPoint d0 n; ext <;> dsimp only <;> ring
  · refine hbase (t * (L / 2)) (-(t * δ)) (by positivity) (by nlinarith) ?_ ?_ ?_ ?_
    · rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by positivity)]; rw [show (2 * δ / L) * (t * (L / 2)) = t * δ by field_simp [hL.ne']]
    · rw [abs_neg, abs_of_nonneg (by positivity)]; rw [show (2 * δ / L) * (L - t * (L / 2)) = (2 - t) * δ by field_simp [hL.ne']]; nlinarith
    · unfold segPoint d1 n; ext <;> dsimp only <;> ring
  · refine hbase (L / 2) ((1 - 2 * t) * δ) (by linarith) (by linarith) ?_ ?_ ?_ ?_
    · rw [abs_mul, abs_of_pos hδ]; have : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩; nlinarith
    · rw [show (2 * δ / L) * (L / 2) = δ by field_simp [hL.ne']]; rw [abs_mul, abs_of_pos hδ]
      have : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩; nlinarith
    · rw [show (2 * δ / L) * (L - L / 2) = δ by field_simp [hL.ne']; ring]; rw [abs_mul, abs_of_pos hδ]
      have : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩; nlinarith
    · unfold segPoint d0 d1 n; ext <;> dsimp only <;> ring
  · refine hbase ((1 + t) * (L / 2)) ((1 - t) * δ) (by nlinarith) (by nlinarith) ?_ ?_ ?_ ?_
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_of_nonneg (by nlinarith)]; rw [show (2 * δ / L) * ((1 + t) * (L / 2)) = (1 + t) * δ by field_simp [hL.ne']]; nlinarith
    · rw [abs_of_nonneg (by nlinarith)]; rw [show (2 * δ / L) * (L - (1 + t) * (L / 2)) = (1 - t) * δ by field_simp [hL.ne']; ring]
    · unfold segPoint d0 B n; ext <;> dsimp only <;> ring
  · refine hbase ((1 + t) * (L / 2)) (-((1 - t) * δ)) (by nlinarith) (by nlinarith) ?_ ?_ ?_ ?_
    · rw [abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by nlinarith)]; rw [show (2 * δ / L) * ((1 + t) * (L / 2)) = (1 + t) * δ by field_simp [hL.ne']]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by nlinarith)]; rw [show (2 * δ / L) * (L - (1 + t) * (L / 2)) = (1 - t) * δ by field_simp [hL.ne']; ring]
    · unfold segPoint d1 B n; ext <;> dsimp only <;> ring

/-- Canonical index of all non-`X_25` base subsegments along edges of `G`:
either an uncrossed edge, an incoming diamond subsegment, or a final conflict subsegment. -/
inductive BaseSeg {G : SimpleGraph V} (D : GeneralDrawing G) where
  | uncrossed (e : DirEdge G) (hm : (edgeCrossings D e).card = 0)
  | diamSeg (e : DirEdge G) (j : Fin (edgeCrossings D e).card)
  | finalSeg (e : DirEdge G) (hm : 0 < (edgeCrossings D e).card)

noncomputable instance {G : SimpleGraph V} (D : GeneralDrawing G) : DecidableEq (BaseSeg D) :=
  Classical.decEq _

noncomputable instance {G : SimpleGraph V} (D : GeneralDrawing G) : Fintype (BaseSeg D) := by
  classical
  let e : BaseSeg D ≃
      { e : DirEdge G // (edgeCrossings D e).card = 0 } ⊕
      (Σ e : DirEdge G, Fin (edgeCrossings D e).card) ⊕
      { e : DirEdge G // 0 < (edgeCrossings D e).card } :=
    { toFun := fun
        | .uncrossed e hm => Sum.inl ⟨e, hm⟩
        | .diamSeg e j => Sum.inr (Sum.inl ⟨e, j⟩)
        | .finalSeg e hm => Sum.inr (Sum.inr ⟨e, hm⟩)
      invFun := fun
        | Sum.inl ⟨e, hm⟩ => .uncrossed e hm
        | Sum.inr (Sum.inl ⟨e, j⟩) => .diamSeg e j
        | Sum.inr (Sum.inr ⟨e, hm⟩) => .finalSeg e hm
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

set_option maxHeartbeats 4000000 in
/-- **Genuine `ℝ²` straight-line planarity of simultaneous `X_25` + diamond crossing replacement**
(`Proposition~\ref{planar-crossover}`): for ANY finite graph `G` with a `GeneralDrawing D`,
`planarizeGraph D` admits an injective, crossing-free straight-line embedding in `ℝ²`! -/
theorem planarizeGraph_isPlanar {G : SimpleGraph V} (D : GeneralDrawing G) :
    IsPlanar (planarizeGraph D) := by
  classical
  -- Step 1: Unit direction vectors and lengths for every canonical edge `e : DirEdge G`.
  let eLen (e : DirEdge G) : ℝ := Real.sqrt (distSq (D.pos e.1.1) (D.pos e.1.2))
  have heLen_pos : ∀ e : DirEdge G, 0 < eLen e := fun e =>
    Real.sqrt_pos.2 (distSq_pos_of_ne (fun h => G.ne_of_adj e.2.1 (D.inj h)))
  let eDir (e : DirEdge G) : ℝ × ℝ :=
    (((D.pos e.1.2).1 - (D.pos e.1.1).1) / eLen e, ((D.pos e.1.2).2 - (D.pos e.1.1).2) / eLen e)
  have heDir_unit : ∀ e : DirEdge G, (eDir e).1 ^ 2 + (eDir e).2 ^ 2 = 1 := fun e => by
    unfold eDir eLen
    have hd : 0 < distSq (D.pos e.1.1) (D.pos e.1.2) :=
      distSq_pos_of_ne (fun h => G.ne_of_adj e.2.1 (D.inj h))
    have hs : Real.sqrt (distSq (D.pos e.1.1) (D.pos e.1.2)) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    field_simp [hs]
    rw [Real.sq_sqrt hd.le]; unfold distSq; ring
  have hseg_dir : ∀ (e : DirEdge G) (t : ℝ),
      segPoint (D.pos e.1.1) (D.pos e.1.2) t =
        ((D.pos e.1.1).1 + (t * eLen e) * (eDir e).1,
         (D.pos e.1.1).2 + (t * eLen e) * (eDir e).2) := fun e t => by
    unfold segPoint eDir; ext <;> (dsimp only; field_simp [(heLen_pos e).ne']; ring)
  -- Step 2: Choose `ε > 0` small enough that all crossing balls `B̄(q_c, ε)` are pairwise
  -- separated by `> 3ε`, avoid all vertices and non-incident edges by `> 3ε`, and leave strictly
  -- positive subsegment lengths `≥ 2ε` between consecutive crossings along every edge!
  let w1 (c : Crossing D) : ℝ × ℝ := (-(eDir c.1.1).1, -(eDir c.1.1).2)
  let w2 (c : Crossing D) : ℝ × ℝ := (-(eDir c.1.2).1, -(eDir c.1.2).2)
  have hw1_unit : ∀ c : Crossing D, (w1 c).1 ^ 2 + (w1 c).2 ^ 2 = 1 := fun c => by
    unfold w1; dsimp only; linarith [heDir_unit c.1.1]
  have hw2_unit : ∀ c : Crossing D, (w2 c).1 ^ 2 + (w2 c).2 ^ 2 = 1 := fun c => by
    unfold w2; dsimp only; linarith [heDir_unit c.1.2]
  have hw_det : ∀ c : Crossing D, (w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1 ≠ 0 := fun c => by
    unfold w1 w2 eDir; dsimp only
    have hdet := crossPt_det_ne_zero D c
    dsimp only [Prod.fst_sub, Prod.snd_sub] at hdet
    have h1 : (-(((D.pos c.1.1.1.2).1 - (D.pos c.1.1.1.1).1) / eLen c.1.1)) *
              (-(((D.pos c.1.2.1.2).2 - (D.pos c.1.2.1.1).2) / eLen c.1.2)) -
              (-(((D.pos c.1.1.1.2).2 - (D.pos c.1.1.1.1).2) / eLen c.1.1)) *
              (-(((D.pos c.1.2.1.2).1 - (D.pos c.1.2.1.1).1) / eLen c.1.2)) =
              (((D.pos c.1.1.1.2).1 - (D.pos c.1.1.1.1).1) * ((D.pos c.1.2.1.2).2 - (D.pos c.1.2.1.1).2) -
               ((D.pos c.1.1.1.2).2 - (D.pos c.1.1.1.1).2) * ((D.pos c.1.2.1.2).1 - (D.pos c.1.2.1.1).1)) /
              (eLen c.1.1 * eLen c.1.2) := by ring
    rw [h1]; exact div_ne_zero hdet (mul_ne_zero (heLen_pos _).ne' (heLen_pos _).ne')
  -- Positive distance from each `crossPt D c` to every vertex `v` and every non-incident edge `e`.
  have hce_pos : ∀ (c : Crossing D) (e : DirEdge G), e ≠ c.1.1 → e ≠ c.1.2 →
      ∃ ρ > 0, ∀ p ∈ ClosedSeg (D.pos e.1.1) (D.pos e.1.2), ρ ≤ distSq (crossPt D c) p := by
    intro c e h1 h2
    apply exists_distSq_pos_seg
    intro hmem
    -- `crossPt D c` cannot lie on a third edge `e` (by `no_vert_on_edge` / `no_triple`)!
    have hs := crossPt_spec D c
    have hq_ne_v : ∀ w : V, crossPt D c ≠ D.pos w := by
      intro w hqw
      by_cases hw : w = c.1.1.1.1 ∨ w = c.1.1.1.2
      · rcases hw with rfl | rfl
        · exact D.no_vert_on_edge c.1.2.2.1 c.2.2.1.1 c.2.2.1.2.1
            (hqw ▸ ⟨crossT2 D c, hs.2.2.1.le, hs.2.2.2.1.le, hs.2.2.2.2.2.symm⟩)
        · exact D.no_vert_on_edge c.1.2.2.1 c.2.2.1.2.2.1 c.2.2.1.2.2.2
            (hqw ▸ ⟨crossT2 D c, hs.2.2.1.le, hs.2.2.2.1.le, hs.2.2.2.2.2.symm⟩)
      · push Not at hw
        exact D.no_vert_on_edge c.1.1.2.1 hw.1 hw.2
          (hqw ▸ ⟨crossT1 D c, hs.1.le, hs.2.1.le, hs.2.2.2.2.1.symm⟩)
    -- If `e` shares a vertex with `c.1.1` or `c.1.2`, then `crossPt D c` equals that vertex (impossible!).
    have hdisj : ∀ a : DirEdge G, (a = c.1.1 ∨ a = c.1.2) → e ≠ a → DisjDirEdges e a := by
      intro a ha hea
      have hma : crossPt D c ∈ ClosedSeg (D.pos a.1.1) (D.pos a.1.2) := by
        rcases ha with rfl | rfl
        · exact ⟨crossT1 D c, hs.1.le, hs.2.1.le, hs.2.2.2.2.1.symm⟩
        · exact ⟨crossT2 D c, hs.2.2.1.le, hs.2.2.2.1.le, hs.2.2.2.2.2.symm⟩
      have hsh : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
          crossPt D c ∈ ClosedSeg (D.pos x) (D.pos y) →
          crossPt D c ∈ ClosedSeg (D.pos x) (D.pos z) → False := by
        intro x y z hxy hxz hyz ⟨s1, _, _, hs1⟩ ⟨s2, _, _, hs2⟩
        have hs10 : s1 ≠ 0 := fun h0 => hq_ne_v x (by rw [hs1, h0]; unfold segPoint; ext <;> ring)
        have hs20 : s2 ≠ 0 := fun h0 => hq_ne_v x (by rw [hs2, h0]; unfold segPoint; ext <;> ring)
        apply D.noncollinear x y z hxy hxz hyz
        have hx := congrArg Prod.fst (hs1.symm.trans hs2)
        have hy := congrArg Prod.snd (hs1.symm.trans hs2)
        unfold segPoint at hx hy; dsimp only at hx hy
        have hmul : s2 * (s1 * crossR (D.pos x) (D.pos y) (D.pos z)) = 0 := by
          unfold crossR
          linear_combination ((D.pos y).2 - (D.pos x).2) * s1 * hx - ((D.pos y).1 - (D.pos x).1) * s1 * hy
        exact (mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hs20)).resolve_left hs10
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq; exact hsh e.1.1 e.1.2 a.1.2 (G.ne_of_adj e.2.1) (heq ▸ G.ne_of_adj a.2.1)
          (fun h2 => hea (Subtype.ext (Prod.ext heq h2))) hmem (heq ▸ hma)
      · intro heq; exact hsh e.1.1 e.1.2 a.1.1 (G.ne_of_adj e.2.1) (heq ▸ (G.ne_of_adj a.2.1).symm)
          (fun h2 => by have := e.2.2; have := a.2.2; rw [heq, h2] at *; omega) hmem (heq ▸ ClosedSeg_symm hma)
      · intro heq; exact hsh e.1.2 e.1.1 a.1.2 (G.ne_of_adj e.2.1).symm (heq ▸ G.ne_of_adj a.2.1)
          (fun h2 => by have := e.2.2; have := a.2.2; rw [heq, h2] at *; omega) (ClosedSeg_symm hmem) (heq ▸ hma)
      · intro heq; exact hsh e.1.2 e.1.1 a.1.1 (G.ne_of_adj e.2.1).symm (heq ▸ (G.ne_of_adj a.2.1).symm)
          (fun h2 => hea (Subtype.ext (Prod.ext h2 heq))) (ClosedSeg_symm hmem) (heq ▸ ClosedSeg_symm hma)
    have hset : ∀ {a b : DirEdge G}, DisjDirEdges a b → ({a.1.1, a.1.2} : Set V) ∩ {b.1.1, b.1.2} = ∅ := by
      intro a b hd; exact Set.eq_empty_iff_forall_notMem.2 fun x hx => by
        rcases hx.1 with rfl | rfl <;> rcases hx.2 with h | h
        · exact hd.1 h
        · exact hd.2.1 h
        · exact hd.2.2.1 h
        · exact hd.2.2.2 h
    have hdisj_symm : ∀ {a b : DirEdge G}, DisjDirEdges a b → DisjDirEdges b a := fun h =>
      ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
    exact D.no_triple _ _ _ _ _ _ c.1.1.2.1 c.1.2.2.1 e.2.1
      (hset c.2.2.1) (hset (hdisj_symm (hdisj c.1.1 (Or.inl rfl) h1)))
      (hset (hdisj_symm (hdisj c.1.2 (Or.inr rfl) h2))) (crossPt D c)
      ⟨crossT1 D c, hs.1.le, hs.2.1.le, hs.2.2.2.2.1.symm⟩
      ⟨crossT2 D c, hs.2.2.1.le, hs.2.2.2.1.le, hs.2.2.2.2.2.symm⟩ hmem
  -- Collect all positive `ε`-bounds into one finite family and extract `ε > 0`!
  choose ρ_ce hρ_ce_pos hρ_ce_le using hce_pos
  -- Bound 1: gaps along each edge `e` (`t_0`, `1 - t_{m-1}`, `t_{j+1} - t_j`, or full `eLen e` if uncrossed) / 4.
  let gapBound : (Σ e : DirEdge G, Fin ((edgeCrossings D e).card + 1)) → ℝ := fun ⟨e, j⟩ =>
    if hm0 : (edgeCrossings D e).card = 0 then eLen e / 4
    else if hj0 : j.val = 0 then
      paramOn D e (ordC D e ⟨0, by omega⟩).1 * eLen e / 4
    else if hjm : j.val = (edgeCrossings D e).card then
      (1 - paramOn D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1) * eLen e / 4
    else
      (paramOn D e (ordC D e ⟨j.val, by omega⟩).1 -
       paramOn D e (ordC D e ⟨j.val - 1, by omega⟩).1) * eLen e / 4
  have hgap_pos : ∀ x, 0 < gapBound x := by
    rintro ⟨e, j⟩; unfold gapBound; dsimp only
    split_ifs with hm0 hj0 hjm
    · exact div_pos (heLen_pos e) (by norm_num)
    · have := (paramOn_spec D e (ordC D e ⟨0, by omega⟩).2).1
      have := heLen_pos e; positivity
    · have := (paramOn_spec D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2).2.1
      have := heLen_pos e; have : 0 < 1 - paramOn D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1 := by linarith
      positivity
    · have hlt : (⟨j.val - 1, by omega⟩ : Fin (edgeCrossings D e).card) < ⟨j.val, by omega⟩ :=
        Fin.mk_lt_mk.2 (by omega)
      have hsub := ordC_strictMono D e hlt
      have := heLen_pos e; have : 0 < paramOn D e (ordC D e ⟨j.val, by omega⟩).1 -
          paramOn D e (ordC D e ⟨j.val - 1, by omega⟩).1 := by linarith
      positivity
  -- Bound 2: crossing-to-crossing, crossing-to-vertex, crossing-to-non-incident-edge distances / 4.
  let ccBound : Crossing D × Crossing D → ℝ := fun cc =>
    if h : cc.1 = cc.2 then 1 else Real.sqrt (distSq (crossPt D cc.1) (crossPt D cc.2)) / 4
  have hcc_pos : ∀ x, 0 < ccBound x := fun ⟨c1, c2⟩ => by
    unfold ccBound; split_ifs with h
    · exact one_pos
    · exact div_pos (Real.sqrt_pos.2 (distSq_pos_of_ne (fun e => h (crossPt_injective D e)))) (by norm_num)
  let cvBound : Crossing D × V → ℝ := fun ⟨c, v⟩ =>
    Real.sqrt (distSq (crossPt D c) (D.pos v)) / 4
  have hcv_pos : ∀ x, 0 < cvBound x := fun ⟨c, v⟩ => by
    unfold cvBound
    have hne : crossPt D c ≠ D.pos v := by
      intro hqw
      have hs := crossPt_spec D c
      by_cases hw : v = c.1.1.1.1 ∨ v = c.1.1.1.2
      · rcases hw with rfl | rfl
        · exact D.no_vert_on_edge c.1.2.2.1 c.2.2.1.1 c.2.2.1.2.1
            (hqw ▸ ⟨crossT2 D c, hs.2.2.1.le, hs.2.2.2.1.le, hs.2.2.2.2.2.symm⟩)
        · exact D.no_vert_on_edge c.1.2.2.1 c.2.2.1.2.2.1 c.2.2.1.2.2.2
            (hqw ▸ ⟨crossT2 D c, hs.2.2.1.le, hs.2.2.2.1.le, hs.2.2.2.2.2.symm⟩)
      · push Not at hw
        exact D.no_vert_on_edge c.1.1.2.1 hw.1 hw.2
          (hqw ▸ ⟨crossT1 D c, hs.1.le, hs.2.1.le, hs.2.2.2.2.1.symm⟩)
    exact div_pos (Real.sqrt_pos.2 (distSq_pos_of_ne hne)) (by norm_num)
  let ceBound : Crossing D × DirEdge G → ℝ := fun ⟨c, e⟩ =>
    if h1 : e = c.1.1 then 1 else if h2 : e = c.1.2 then 1 else Real.sqrt (ρ_ce c e h1 h2) / 4
  have hce_bpos : ∀ x, 0 < ceBound x := fun ⟨c, e⟩ => by
    unfold ceBound; dsimp only; split_ifs with h1 h2
    · exact one_pos
    · exact one_pos
    · exact div_pos (Real.sqrt_pos.2 (hρ_ce_pos c e h1 h2)) (by norm_num)
  obtain ⟨ε1, hε1, hε1_lt⟩ := exists_pos_lt_all gapBound hgap_pos
  obtain ⟨ε2, hε2, hε2_lt⟩ := exists_pos_lt_all ccBound hcc_pos
  obtain ⟨ε3, hε3, hε3_lt⟩ := exists_pos_lt_all cvBound hcv_pos
  obtain ⟨ε4, hε4, hε4_lt⟩ := exists_pos_lt_all ceBound hce_bpos
  let ε : ℝ := min (min ε1 ε2) (min ε3 ε4)
  have hε_pos : 0 < ε := lt_min (lt_min hε1 hε2) (lt_min hε3 hε4)
  have hε_gap : ∀ x, ε < gapBound x := fun x =>
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (hε1_lt x)
  have hε_cc : ∀ c1 c2 : Crossing D, c1 ≠ c2 → 4 * ε < Real.sqrt (distSq (crossPt D c1) (crossPt D c2)) := by
    intro c1 c2 hne
    have h1 : ε < ccBound (c1, c2) := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (hε2_lt (c1, c2))
    unfold ccBound at h1; simp only [hne, ↓reduceDIte] at h1; linarith
  have hε_cv : ∀ c v, 4 * ε < Real.sqrt (distSq (crossPt D c) (D.pos v)) := by
    intro c v
    have h1 : ε < cvBound (c, v) := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (hε3_lt (c, v))
    unfold cvBound at h1; linarith
  have hε_ce : ∀ c e (h1 : e ≠ c.1.1) (h2 : e ≠ c.1.2) p,
      p ∈ ClosedSeg (D.pos e.1.1) (D.pos e.1.2) → 4 * ε < Real.sqrt (distSq (crossPt D c) p) := by
    intro c e h1 h2 p hp
    have hb : ε < ceBound (c, e) := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (hε4_lt (c, e))
    unfold ceBound at hb; simp only [h1, h2, ↓reduceDIte] at hb
    have hle := Real.sqrt_le_sqrt (hρ_ce_le c e h1 h2 p hp)
    linarith
  -- Step 3: Define the `X_25` vertex positions and base-subsegment endpoints `(baseA S, baseB S)`!
  let x25Pos (c : Crossing D) (u : Fin 25) : ℝ × ℝ :=
    affBox (crossPt D c) ε (w1 c) (w2 c) (x25Unit u)
  -- Exact parameter formula for the 4 corners of `x25Pos c` along `c.1.1` and `c.1.2`!
  have hx25_port : ∀ (e : DirEdge G) (c : Crossing D) (hc : c ∈ edgeCrossings D e),
      x25Pos c (inPort (sideOn e c)) = segPoint (D.pos e.1.1) (D.pos e.1.2) (paramOn D e c - ε / eLen e) ∧
      x25Pos c (outPort (sideOn e c)) = segPoint (D.pos e.1.1) (D.pos e.1.2) (paramOn D e c + ε / eLen e) := by
    intro e c hc
    have hs := paramOn_spec D e hc
    have hor : c.1.1 = e ∨ c.1.2 = e := (Finset.mem_filter.1 hc).2
    have hpt : crossPt D c = ((D.pos e.1.1).1 + (paramOn D e c * eLen e) * (eDir e).1,
        (D.pos e.1.1).2 + (paramOn D e c * eLen e) * (eDir e).2) := by
      rw [← hs.2.2, hseg_dir]
    unfold x25Pos sideOn inPort outPort affBox w1 w2
    split_ifs with h1
    · subst h1
      rw [x25Unit_terminals.1, x25Unit_terminals.2.2.1, hseg_dir, hseg_dir, hpt]
      constructor <;> (ext <;> (dsimp only; field_simp [(heLen_pos c.1.1).ne']; ring))
    · have h2 : c.1.2 = e := hor.resolve_left h1; subst h2
      rw [x25Unit_terminals.2.1, x25Unit_terminals.2.2.2, hseg_dir, hseg_dir, hpt]
      constructor <;> (ext <;> (dsimp only; field_simp [(heLen_pos c.1.2).ne']; ring))
  -- Parameter interval `[segT0 S, segT1 S]` on `segEdge S` for every `S : BaseSeg D`!
  let segEdge : BaseSeg D → DirEdge G
    | .uncrossed e _ => e
    | .diamSeg e _ => e
    | .finalSeg e _ => e
  let segT0 : BaseSeg D → ℝ
    | .uncrossed _ _ => 0
    | .diamSeg e j =>
        if h0 : j.val = 0 then 0
        else paramOn D e (ordC D e ⟨j.val - 1, by omega⟩).1 + ε / eLen e
    | .finalSeg e hm =>
        paramOn D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1 + ε / eLen e
  let segT1 : BaseSeg D → ℝ
    | .uncrossed _ _ => 1
    | .diamSeg e j => paramOn D e (ordC D e j).1 - ε / eLen e
    | .finalSeg _ _ => 1
  -- Key length lower bound: `2 * ε < (segT1 S - segT0 S) * eLen (segEdge S)` and `0 ≤ segT0 S < segT1 S ≤ 1`!
  have hseg_t_bounds : ∀ S : BaseSeg D,
      0 ≤ segT0 S ∧ segT1 S ≤ 1 ∧ 2 * ε < (segT1 S - segT0 S) * eLen (segEdge S) := by
    intro S; cases S with
    | uncrossed e hm =>
      dsimp only [segT0, segT1, segEdge]
      have hg := hε_gap ⟨e, ⟨0, by omega⟩⟩
      unfold gapBound at hg; simp only [hm, ↓reduceDIte] at hg
      exact ⟨le_rfl, le_rfl, by linarith⟩
    | diamSeg e j =>
      dsimp only [segT0, segT1, segEdge]
      have hm_ne : (edgeCrossings D e).card ≠ 0 := by have := j.isLt; omega
      have hspec := paramOn_spec D e (ordC D e j).2
      have hlen := heLen_pos e
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte]
        have hg := hε_gap ⟨e, ⟨0, by omega⟩⟩
        unfold gapBound at hg; simp only [hm_ne, ↓reduceDIte] at hg
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq] at hspec ⊢
        have hmul : (paramOn D e (ordC D e ⟨0, by omega⟩).1 - ε / eLen e - 0) * eLen e =
            paramOn D e (ordC D e ⟨0, by omega⟩).1 * eLen e - ε := by field_simp [hlen.ne']; ring
        refine ⟨le_rfl, by have : 0 < ε / eLen e := div_pos hε_pos hlen; linarith [hspec.2.1], by linarith⟩
      · simp only [hj0, ↓reduceDIte]
        have hprev := paramOn_spec D e (ordC D e ⟨j.val - 1, by omega⟩).2
        have hg := hε_gap ⟨e, ⟨j.val, by omega⟩⟩
        unfold gapBound at hg
        have hjm : j.val ≠ (edgeCrossings D e).card := by have := j.isLt; omega
        simp only [hm_ne, hj0, hjm, ↓reduceDIte] at hg
        have hmul : (paramOn D e (ordC D e j).1 - ε / eLen e -
            (paramOn D e (ordC D e ⟨j.val - 1, by omega⟩).1 + ε / eLen e)) * eLen e =
            (paramOn D e (ordC D e j).1 - paramOn D e (ordC D e ⟨j.val - 1, by omega⟩).1) * eLen e - 2 * ε := by
          field_simp [hlen.ne']; ring
        have hj_fin : (⟨j.val, by omega⟩ : Fin (edgeCrossings D e).card) = j := Fin.ext rfl
        rw [hj_fin] at hg
        refine ⟨by have : 0 < ε / eLen e := div_pos hε_pos hlen; linarith [hprev.1],
                by have : 0 < ε / eLen e := div_pos hε_pos hlen; linarith [hspec.2.1], by linarith⟩
    | finalSeg e hm =>
      dsimp only [segT0, segT1, segEdge]
      have hm_ne : (edgeCrossings D e).card ≠ 0 := by omega
      have hlast := paramOn_spec D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2
      have hlen := heLen_pos e
      have hg := hε_gap ⟨e, ⟨(edgeCrossings D e).card, by omega⟩⟩
      unfold gapBound at hg
      simp only [hm_ne, ↓reduceDIte] at hg
      have hmul : (1 - (paramOn D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1 + ε / eLen e)) * eLen e =
          (1 - paramOn D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1) * eLen e - ε := by
        field_simp [hlen.ne']; ring
      refine ⟨by have : 0 < ε / eLen e := div_pos hε_pos hlen; linarith [hlast.1], le_rfl, by linarith⟩
  -- Define base endpoints `(baseA S, baseB S)` and base lengths `baseLen S > 2ε`.
  let baseA (S : BaseSeg D) : ℝ × ℝ := segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) (segT0 S)
  let baseB (S : BaseSeg D) : ℝ × ℝ := segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) (segT1 S)
  let baseLen (S : BaseSeg D) : ℝ := (segT1 S - segT0 S) * eLen (segEdge S)
  have hbaseLen_gt : ∀ S : BaseSeg D, 2 * ε < baseLen S := fun S => (hseg_t_bounds S).2.2
  have hbaseB_eq : ∀ S : BaseSeg D,
      baseB S = ((baseA S).1 + baseLen S * (eDir (segEdge S)).1,
                 (baseA S).2 + baseLen S * (eDir (segEdge S)).2) := fun S => by
    unfold baseA baseB baseLen
    rw [hseg_dir, hseg_dir]; ext <;> (dsimp only; ring)
  have hbase_sub : ∀ S : BaseSeg D, ∀ p ∈ ClosedSeg (baseA S) (baseB S),
      ∃ t ∈ Set.Icc (segT0 S) (segT1 S), p = segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) t := by
    rintro S p ⟨s, hs0, hs1, rfl⟩
    have ht := hseg_t_bounds S
    have hlt : segT0 S < segT1 S := by
      have hpos : 0 < (segT1 S - segT0 S) * eLen (segEdge S) := lt_trans (mul_pos two_pos hε_pos) ht.2.2
      have := heLen_pos (segEdge S); nlinarith
    refine ⟨(1 - s) * segT0 S + s * segT1 S, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    unfold baseA baseB segPoint; ext <;> ring
  have hbase_sub_edge : ∀ S : BaseSeg D, ∀ p ∈ ClosedSeg (baseA S) (baseB S),
      p ∈ ClosedSeg (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) := by
    intro S p hp
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hbase_sub S p hp
    have hb := hseg_t_bounds S
    exact ⟨t, le_trans hb.1 ht0, le_trans ht1 hb.2.1, rfl⟩
  -- Helper: two points on the same edge `e` at parameters `t1, t2` have distance `|t2 - t1| * eLen e`!
  have hdist_on_edge : ∀ (e : DirEdge G) (t1 t2 : ℝ),
      Real.sqrt (distSq (segPoint (D.pos e.1.1) (D.pos e.1.2) t1)
                        (segPoint (D.pos e.1.1) (D.pos e.1.2) t2)) = |t2 - t1| * eLen e := by
    intro e t1 t2
    have h1 : distSq (segPoint (D.pos e.1.1) (D.pos e.1.2) t1)
                     (segPoint (D.pos e.1.1) (D.pos e.1.2) t2) =
        ((t2 - t1) * eLen e) ^ 2 := by
      rw [hseg_dir, hseg_dir]; unfold distSq; dsimp only
      have hu := heDir_unit e
      have hring : ((D.pos e.1.1).1 + t1 * eLen e * (eDir e).1 - ((D.pos e.1.1).1 + t2 * eLen e * (eDir e).1)) ^ 2 +
          ((D.pos e.1.1).2 + t1 * eLen e * (eDir e).2 - ((D.pos e.1.1).2 + t2 * eLen e * (eDir e).2)) ^ 2 =
          ((t2 - t1) * eLen e) ^ 2 * ((eDir e).1 ^ 2 + (eDir e).2 ^ 2) := by ring
      rw [hring, hu, mul_one]
    rw [h1, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (heLen_pos e)]
  -- Step 4: Every crossing `c` NOT incident to `S` is at distance `> 2 * ε` from `ClosedSeg (baseA S) (baseB S)`!
  let isStartCross (S : BaseSeg D) (c : Crossing D) : Prop :=
    match S with
    | .uncrossed _ _ => False
    | .diamSeg e j => ∃ h : j.val ≠ 0, (ordC D e ⟨j.val - 1, by omega⟩).1 = c
    | .finalSeg e hm => (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1 = c
  let isEndCross (S : BaseSeg D) (c : Crossing D) : Prop :=
    match S with
    | .uncrossed _ _ => False
    | .diamSeg e j => (ordC D e j).1 = c
    | .finalSeg _ _ => False
  have hnoninc_cross_dist : ∀ (S : BaseSeg D) (c : Crossing D),
      ¬ isStartCross S c → ¬ isEndCross S c →
      ∀ p ∈ ClosedSeg (baseA S) (baseB S), 2 * ε < Real.sqrt (distSq (crossPt D c) p) := by
    intro S c hns hne p hp
    by_cases hce : c ∈ edgeCrossings D (segEdge S)
    · -- `c` lies on the SAME edge `e = segEdge S`, at some sorted index `k ≠ j, j-1`!
      set e := segEdge S
      let k : Fin (edgeCrossings D e).card := (ordC D e).symm ⟨c, hce⟩
      have hkc : (ordC D e k).1 = c := congrArg Subtype.val ((ordC D e).apply_symm_apply ⟨c, hce⟩)
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hbase_sub S p hp
      have hptc := (paramOn_spec D e hce).2.2
      rw [← hptc, hdist_on_edge]
      have hlen := heLen_pos e
      have hm_ne : (edgeCrossings D e).card ≠ 0 := by have := k.isLt; omega
      cases S with
      | uncrossed e' hm0 => exfalso; dsimp [e, segEdge] at hm_ne; omega
      | finalSeg e' hm =>
        dsimp only [e, segEdge] at k hkc hm_ne hce hptc ⊢
        dsimp only [isStartCross] at hns
        have hk_lt : k.val < (edgeCrossings D e').card - 1 := by
          have := k.isLt; have hne' : k.val ≠ (edgeCrossings D e').card - 1 := fun heq => by
            apply hns; rw [← hkc]; exact congrArg (fun x => (ordC D e' x).1) (Fin.ext heq.symm)
          omega
        -- `t ≥ t_{m-1} + ε / L`, while `t_k ≤ t_{m-2} < t_{m-1} - 4ε / L`!
        have hgap := hε_gap ⟨e', ⟨(edgeCrossings D e').card - 1, by omega⟩⟩
        unfold gapBound at hgap
        have hm10 : (edgeCrossings D e').card - 1 ≠ 0 := by omega
        have hm1m : (edgeCrossings D e').card - 1 ≠ (edgeCrossings D e').card := by omega
        simp only [hm_ne, hm10, hm1m, ↓reduceDIte] at hgap
        have htk_le : paramOn D e' c ≤ paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 2, by omega⟩).1 := by
          have h1 : paramOn D e' (ordC D e' k).1 ≤ paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 2, by omega⟩).1 := by
            by_cases heqk : k.val = (edgeCrossings D e').card - 2
            · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e' (ordC D e' x).1) (Fin.ext heqk))
            · exact le_of_lt (ordC_strictMono D e' (Fin.mk_lt_mk.2 (show k.val < (edgeCrossings D e').card - 2 by omega)))
          simpa only [hkc] using h1
        have hge2 : 2 ≤ (edgeCrossings D e').card := by omega
        have hsub_fin : (⟨(edgeCrossings D e').card - 1 - 1, by omega⟩ : Fin (edgeCrossings D e').card) =
            ⟨(edgeCrossings D e').card - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub_fin] at hgap
        dsimp only [segT0] at ht0
        have hdiff : 4 * ε < (t - paramOn D e' c) * eLen e' := by
          have : (t - paramOn D e' c) * eLen e' ≥
              (paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 1, by omega⟩).1 + ε / eLen e' -
               paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 2, by omega⟩).1) * eLen e' := by
            have h1 : paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 1, by omega⟩).1 + ε / eLen e' -
                paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 2, by omega⟩).1 ≤ t - paramOn D e' c := by linarith
            exact mul_le_mul_of_nonneg_right h1 hlen.le
          have hmul : (paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 1, by omega⟩).1 + ε / eLen e' -
              paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 2, by omega⟩).1) * eLen e' =
              (paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 1, by omega⟩).1 -
               paramOn D e' (ordC D e' ⟨(edgeCrossings D e').card - 2, by omega⟩).1) * eLen e' + ε := by
            rw [sub_mul, add_mul, div_mul_cancel₀ _ hlen.ne']; ring
          linarith
        have hpos : 0 < t - paramOn D e' c := by nlinarith
        rw [abs_of_pos hpos]; linarith
      | diamSeg e' j =>
        dsimp only [e, segEdge] at k hkc hm_ne hce hptc ⊢
        dsimp only [isStartCross, isEndCross] at hns hne
        have hkj : k.val ≠ j.val := fun h => hne (by rw [← hkc]; exact congrArg (fun x => (ordC D e' x).1) (Fin.ext h.symm))
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · -- `k < j`: since `¬ isStartCross`, `j > 0` and `k < j - 1`, so `k ≤ j - 2`!
          have hj0 : j.val ≠ 0 := by omega
          have hkj1 : k.val ≠ j.val - 1 := fun h => hns ⟨hj0, by rw [← hkc]; exact congrArg (fun x => (ordC D e' x).1) (Fin.ext h.symm)⟩
          have hk_le : k.val ≤ j.val - 2 := by omega
          have hj10 : j.val - 1 ≠ 0 := by omega
          have hj1m : j.val - 1 ≠ (edgeCrossings D e').card := by have := j.isLt; omega
          have hgap := hε_gap ⟨e', ⟨j.val - 1, by omega⟩⟩
          unfold gapBound at hgap; simp only [hm_ne, hj10, hj1m, ↓reduceDIte] at hgap
          have htk_le : paramOn D e' c ≤ paramOn D e' (ordC D e' ⟨j.val - 2, by omega⟩).1 := by
            have h1 : paramOn D e' (ordC D e' k).1 ≤ paramOn D e' (ordC D e' ⟨j.val - 2, by omega⟩).1 := by
              by_cases heq : k.val = j.val - 2
              · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e' (ordC D e' x).1) (Fin.ext heq))
              · exact le_of_lt (ordC_strictMono D e' (Fin.mk_lt_mk.2 (show k.val < j.val - 2 by omega)))
            simpa only [hkc] using h1
          have hj2 : 2 ≤ j.val := by omega
          have hsub_fin : (⟨j.val - 1 - 1, by have := j.isLt; omega⟩ : Fin (edgeCrossings D e').card) =
              ⟨j.val - 2, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hsub_fin] at hgap
          dsimp only [segT0] at ht0; simp only [hj0, ↓reduceDIte] at ht0
          have hdiff : 4 * ε < (t - paramOn D e' c) * eLen e' := by
            have h1 : paramOn D e' (ordC D e' ⟨j.val - 1, by omega⟩).1 + ε / eLen e' -
                paramOn D e' (ordC D e' ⟨j.val - 2, by omega⟩).1 ≤ t - paramOn D e' c := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 hlen.le
            have hmul : (paramOn D e' (ordC D e' ⟨j.val - 1, by omega⟩).1 + ε / eLen e' -
                paramOn D e' (ordC D e' ⟨j.val - 2, by omega⟩).1) * eLen e' =
                (paramOn D e' (ordC D e' ⟨j.val - 1, by omega⟩).1 -
                 paramOn D e' (ordC D e' ⟨j.val - 2, by omega⟩).1) * eLen e' + ε := by
              rw [sub_mul, add_mul, div_mul_cancel₀ _ hlen.ne']; ring
            linarith
          have hpos : 0 < t - paramOn D e' c := by nlinarith
          rw [abs_of_pos hpos]; linarith
        · -- `j < k`: so `j + 1 ≤ k`, giving `t_k - t ≥ t_{j+1} - (t_j - ε/L) > 4ε/L`!
          have hj1_lt : j.val + 1 < (edgeCrossings D e').card := by have := k.isLt; omega
          have hj10 : j.val + 1 ≠ 0 := by omega
          have hj1m : j.val + 1 ≠ (edgeCrossings D e').card := by omega
          have hgap := hε_gap ⟨e', ⟨j.val + 1, by omega⟩⟩
          unfold gapBound at hgap; simp only [hm_ne, hj10, hj1m, ↓reduceDIte] at hgap
          have htk_ge : paramOn D e' (ordC D e' ⟨j.val + 1, hj1_lt⟩).1 ≤ paramOn D e' c := by
            have h1 : paramOn D e' (ordC D e' ⟨j.val + 1, hj1_lt⟩).1 ≤ paramOn D e' (ordC D e' k).1 := by
              by_cases heq : j.val + 1 = k.val
              · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e' (ordC D e' x).1) (Fin.ext heq))
              · exact le_of_lt (ordC_strictMono D e' (Fin.mk_lt_mk.2 (show j.val + 1 < k.val by omega)))
            simpa only [hkc] using h1
          have hsub_eq : (j.val + 1) - 1 = j.val := by omega
          have hj_fin : (⟨(j.val + 1) - 1, by omega⟩ : Fin (edgeCrossings D e').card) = j := Fin.ext hsub_eq
          rw [hj_fin] at hgap
          dsimp only [segT1] at ht1
          have hdiff : 4 * ε < (paramOn D e' c - t) * eLen e' := by
            have h1 : paramOn D e' (ordC D e' ⟨j.val + 1, hj1_lt⟩).1 -
                (paramOn D e' (ordC D e' j).1 - ε / eLen e') ≤ paramOn D e' c - t := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 hlen.le
            have hmul : (paramOn D e' (ordC D e' ⟨j.val + 1, hj1_lt⟩).1 -
                (paramOn D e' (ordC D e' j).1 - ε / eLen e')) * eLen e' =
                (paramOn D e' (ordC D e' ⟨j.val + 1, hj1_lt⟩).1 -
                 paramOn D e' (ordC D e' j).1) * eLen e' + ε := by
              rw [sub_mul, sub_mul, div_mul_cancel₀ _ hlen.ne']; ring
            linarith
          have hneg : t - paramOn D e' c < 0 := by nlinarith
          rw [abs_of_neg hneg]; linarith
    · -- `c ∉ edgeCrossings D (segEdge S)`, so `segEdge S ∉ {c.1.1, c.1.2}` → `dist > 4ε`!
      have hnot : segEdge S ≠ c.1.1 ∧ segEdge S ≠ c.1.2 :=
        ⟨fun h => hce (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl h.symm⟩),
         fun h => hce (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h.symm⟩)⟩
      have h4 := hε_ce c (segEdge S) hnot.1 hnot.2 p (hbase_sub_edge S p hp)
      linarith
  -- Step 5: Any two distinct base segments `S1 ≠ S2` are either disjoint, OR share a unique original vertex `v`!
  have hbase_inter : ∀ (S1 S2 : BaseSeg D), S1 ≠ S2 →
      ∀ p, p ∈ ClosedSeg (baseA S1) (baseB S1) → p ∈ ClosedSeg (baseA S2) (baseB S2) →
        ∃ v : V, p = D.pos v ∧
          ((segT0 S1 = 0 ∧ (segEdge S1).1.1 = v) ∨ (segT1 S1 = 1 ∧ (segEdge S1).1.2 = v)) ∧
          ((segT0 S2 = 0 ∧ (segEdge S2).1.1 = v) ∨ (segT1 S2 = 1 ∧ (segEdge S2).1.2 = v)) := by
    intro S1 S2 hne p hp1 hp2
    obtain ⟨t1, ⟨ht10, ht11⟩, hpe1⟩ := hbase_sub S1 p hp1
    obtain ⟨t2, ⟨ht20, ht21⟩, hpe2⟩ := hbase_sub S2 p hp2
    by_cases heq_e : segEdge S1 = segEdge S2
    · -- Same edge `e`: their parameter intervals `[segT0, segT1]` are strictly disjoint!
      exfalso
      have hparam_eq : t1 = t2 := by
        have h0 : distSq (segPoint (D.pos (segEdge S1).1.1) (D.pos (segEdge S1).1.2) t1)
                         (segPoint (D.pos (segEdge S1).1.1) (D.pos (segEdge S1).1.2) t2) = 0 := by
          rw [← hpe1, heq_e, ← hpe2]; unfold distSq; ring
        have hsq := hdist_on_edge (segEdge S1) t1 t2
        rw [h0, Real.sqrt_zero] at hsq
        have habs : |t2 - t1| = 0 := (mul_eq_zero.1 hsq.symm).resolve_right (heLen_pos _).ne'
        linarith [abs_eq_zero.1 habs]
      subst hparam_eq
      -- Case-split on `S1, S2` having the same edge `e` (contradicts `S1 ≠ S2` by `ordC_strictMono`!).
      have hlen_pos : 0 < ε / eLen (segEdge S1) := div_pos hε_pos (heLen_pos _)
      cases S1 with
      | uncrossed e1 hm1 =>
        cases S2 with
        | uncrossed e2 hm2 => dsimp [segEdge] at heq_e; subst heq_e; exact hne rfl
        | diamSeg e2 j2 => dsimp [segEdge] at heq_e; subst heq_e; have := j2.isLt; omega
        | finalSeg e2 hm2 => dsimp [segEdge] at heq_e; subst heq_e; omega
      | diamSeg e1 j1 =>
        cases S2 with
        | uncrossed e2 hm2 => dsimp [segEdge] at heq_e; subst heq_e; have := j1.isLt; omega
        | diamSeg e2 j2 =>
          dsimp [segEdge] at heq_e; subst heq_e
          have hj_ne : j1.val ≠ j2.val := fun h => hne (by congr 1; exact Fin.ext h)
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · have hj20 : j2.val ≠ 0 := by omega
            dsimp [segT1] at ht11; dsimp [segT0] at ht20; simp only [hj20, ↓reduceIte] at ht20
            have hle : paramOn D e1 (ordC D e1 j1).1 ≤ paramOn D e1 (ordC D e1 ⟨j2.val - 1, by omega⟩).1 := by
              by_cases h : j1.val = j2.val - 1
              · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e1 (ordC D e1 x).1) (Fin.ext h))
              · exact le_of_lt (ordC_strictMono D e1 (Fin.mk_lt_mk.2 (show j1.val < j2.val - 1 by omega)))
            have hlen_pos' : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
          · have hj10 : j1.val ≠ 0 := by omega
            dsimp [segT1] at ht21; dsimp [segT0] at ht10; simp only [hj10, ↓reduceIte] at ht10
            have hle : paramOn D e1 (ordC D e1 j2).1 ≤ paramOn D e1 (ordC D e1 ⟨j1.val - 1, by omega⟩).1 := by
              by_cases h : j2.val = j1.val - 1
              · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e1 (ordC D e1 x).1) (Fin.ext h))
              · exact le_of_lt (ordC_strictMono D e1 (Fin.mk_lt_mk.2 (show j2.val < j1.val - 1 by omega)))
            have hlen_pos' : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
        | finalSeg e2 hm2 =>
          dsimp [segEdge] at heq_e; subst heq_e
          dsimp [segT1] at ht11; dsimp [segT0] at ht20
          have hle : paramOn D e1 (ordC D e1 j1).1 ≤ paramOn D e1 (ordC D e1 ⟨(edgeCrossings D e1).card - 1, by omega⟩).1 := by
            by_cases h : j1.val = (edgeCrossings D e1).card - 1
            · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e1 (ordC D e1 x).1) (Fin.ext h))
            · exact le_of_lt (ordC_strictMono D e1 (Fin.mk_lt_mk.2 (show j1.val < (edgeCrossings D e1).card - 1 by have := j1.isLt; omega)))
          have hlen_pos' : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
      | finalSeg e1 hm1 =>
        cases S2 with
        | uncrossed e2 hm2 => dsimp [segEdge] at heq_e; subst heq_e; omega
        | diamSeg e2 j2 =>
          dsimp [segEdge] at heq_e; subst heq_e
          dsimp [segT0] at ht10; dsimp [segT1] at ht21
          have hle : paramOn D e1 (ordC D e1 j2).1 ≤ paramOn D e1 (ordC D e1 ⟨(edgeCrossings D e1).card - 1, by omega⟩).1 := by
            by_cases h : j2.val = (edgeCrossings D e1).card - 1
            · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e1 (ordC D e1 x).1) (Fin.ext h))
            · exact le_of_lt (ordC_strictMono D e1 (show j2 < ⟨(edgeCrossings D e1).card - 1, by omega⟩ by simp [Fin.lt_def]; have := j2.isLt; omega))
          linarith
        | finalSeg e2 hm2 => dsimp [segEdge] at heq_e; subst heq_e; exact hne rfl
    · -- Different edges `e1 ≠ e2`!
      set e1 := segEdge S1; set e2 := segEdge S2
      have hpe1' := hbase_sub_edge S1 p hp1
      have hpe2' := hbase_sub_edge S2 p hp2
      by_cases hdisj : DisjDirEdges e1 e2
      · -- Disjoint edges `e1, e2` intersecting at `p`: then `{e1, e2}` IS a crossing `c`, so `p = crossPt D c`!
        exfalso
        have hcross : DirEdgesCross D e1 e2 := ⟨hdisj, Set.not_disjoint_iff.2 ⟨p, hpe1', hpe2'⟩⟩
        have hc_ex : ∃ c : Crossing D, c ∈ edgeCrossings D e1 ∧ crossPt D c = p := by
          rcases lt_or_gt_of_ne (fun h => heq_e ((eRank G).injective (Fin.ext h))) with hlt | hgt
          · let c : Crossing D := ⟨(e1, e2), hlt, hcross⟩
            have hce1 : c ∈ edgeCrossings D e1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
            refine ⟨c, hce1, ?_⟩
            have hs := crossPt_spec D c
            -- Both `crossPt D c` and `p` lie on `e1` AND `e2`, which have `det ≠ 0`, so `crossPt D c = p`!
            have hdet := crossPt_det_ne_zero D c
            have h1 := hs.2.2.2.2.1; have h2 := hs.2.2.2.2.2
            have he1_pt : segPoint (D.pos e1.1.1) (D.pos e1.1.2) t1 = segPoint (D.pos e2.1.1) (D.pos e2.1.2) t2 :=
              hpe1.symm.trans hpe2
            have hct1 : crossT1 D c = t1 := by
              have hceq := h1.trans h2.symm
              have hx1 := congrArg Prod.fst hceq; have hy1 := congrArg Prod.snd hceq
              have hx2 := congrArg Prod.fst he1_pt; have hy2 := congrArg Prod.snd he1_pt
              unfold segPoint at hx1 hy1 hx2 hy2; dsimp only at hx1 hy1 hx2 hy2
              dsimp only [c, Prod.fst_sub, Prod.snd_sub] at hdet
              have hmul : (crossT1 D c - t1) * (((D.pos e1.1.2).1 - (D.pos e1.1.1).1) * ((D.pos e2.1.2).2 - (D.pos e2.1.1).2) -
                  ((D.pos e1.1.2).2 - (D.pos e1.1.1).2) * ((D.pos e2.1.2).1 - (D.pos e2.1.1).1)) = 0 := by
                linear_combination ((D.pos e2.1.2).2 - (D.pos e2.1.1).2) * (hx1 - hx2) -
                  ((D.pos e2.1.2).1 - (D.pos e2.1.1).1) * (hy1 - hy2)
              linarith [(mul_eq_zero.1 hmul).resolve_right hdet]
            rw [← h1, hct1, ← hpe1]
          · let c : Crossing D := ⟨(e2, e1), hgt, ⟨⟨hdisj.1.symm, hdisj.2.2.1.symm, hdisj.2.1.symm, hdisj.2.2.2.symm⟩,
              Set.not_disjoint_iff.2 ⟨p, hpe2', hpe1'⟩⟩⟩
            have hce1 : c ∈ edgeCrossings D e1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩
            refine ⟨c, hce1, ?_⟩
            have hs := crossPt_spec D c
            have hdet := crossPt_det_ne_zero D c
            have h1 := hs.2.2.2.2.1; have h2 := hs.2.2.2.2.2
            have he2_pt : segPoint (D.pos e2.1.1) (D.pos e2.1.2) t2 = segPoint (D.pos e1.1.1) (D.pos e1.1.2) t1 :=
              hpe2.symm.trans hpe1
            have hct1 : crossT1 D c = t2 := by
              have hceq := h1.trans h2.symm
              have hx1 := congrArg Prod.fst hceq; have hy1 := congrArg Prod.snd hceq
              have hx2 := congrArg Prod.fst he2_pt; have hy2 := congrArg Prod.snd he2_pt
              unfold segPoint at hx1 hy1 hx2 hy2; dsimp only at hx1 hy1 hx2 hy2
              dsimp only [c, Prod.fst_sub, Prod.snd_sub] at hdet
              have hmul : (crossT1 D c - t2) * (((D.pos e2.1.2).1 - (D.pos e2.1.1).1) * ((D.pos e1.1.2).2 - (D.pos e1.1.1).2) -
                  ((D.pos e2.1.2).2 - (D.pos e2.1.1).2) * ((D.pos e1.1.2).1 - (D.pos e1.1.1).1)) = 0 := by
                linear_combination ((D.pos e1.1.2).2 - (D.pos e1.1.1).2) * (hx1 - hx2) -
                  ((D.pos e1.1.2).1 - (D.pos e1.1.1).1) * (hy1 - hy2)
              linarith [(mul_eq_zero.1 hmul).resolve_right hdet]
            rw [← h1, hct1, ← hpe2]
        obtain ⟨c, hce1, hcp⟩ := hc_ex
        -- But `t1 ∈ [segT0 S1, segT1 S1]` CANNOT equal `paramOn D e1 c` (it stays `≥ ε / eLen e1` away from EVERY crossing on `e1`!)!
        have ht1_eq : t1 = paramOn D e1 c := by
          have h0 : distSq (segPoint (D.pos e1.1.1) (D.pos e1.1.2) t1)
                           (segPoint (D.pos e1.1.1) (D.pos e1.1.2) (paramOn D e1 c)) = 0 := by
            rw [← hpe1, (paramOn_spec D e1 hce1).2.2, hcp]; unfold distSq; ring
          have hsq := hdist_on_edge e1 t1 (paramOn D e1 c)
          rw [h0, Real.sqrt_zero] at hsq
          have habs : |paramOn D e1 c - t1| = 0 := (mul_eq_zero.1 hsq.symm).resolve_right (heLen_pos e1).ne'
          linarith [abs_eq_zero.1 habs]
        let k : Fin (edgeCrossings D e1).card := (ordC D e1).symm ⟨c, hce1⟩
        have hkc : (ordC D e1 k).1 = c := congrArg Subtype.val ((ordC D e1).apply_symm_apply ⟨c, hce1⟩)
        have hlen_pos : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1)
        cases S1 with
        | uncrossed e1' hm0 => dsimp [e1, segEdge] at k; have := k.isLt; omega
        | finalSeg e1' hm =>
          dsimp [e1, segEdge] at k hkc ht1_eq ht10
          have hle : paramOn D e1' (ordC D e1' k).1 ≤ paramOn D e1' (ordC D e1' ⟨(edgeCrossings D e1').card - 1, by omega⟩).1 := by
            by_cases h : k.val = (edgeCrossings D e1').card - 1
            · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e1' (ordC D e1' x).1) (Fin.ext h))
            · exact le_of_lt (ordC_strictMono D e1' (show k < ⟨(edgeCrossings D e1').card - 1, by omega⟩ by simp [Fin.lt_def]; have := k.isLt; omega))
          rw [hkc] at hle; linarith
        | diamSeg e1' j =>
          dsimp [e1, segEdge] at k hkc ht1_eq ht10 ht11
          rcases le_or_gt j.val k.val with hle | hlt
          · have hge : paramOn D e1' (ordC D e1' j).1 ≤ paramOn D e1' (ordC D e1' k).1 := by
              by_cases h : j.val = k.val
              · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e1' (ordC D e1' x).1) (Fin.ext h))
              · exact le_of_lt (ordC_strictMono D e1' (Fin.mk_lt_mk.2 (show j.val < k.val by omega)))
            rw [hkc] at hge; linarith
          · have hj0 : j.val ≠ 0 := by omega
            dsimp [segT0] at ht10; simp only [hj0, ↓reduceIte] at ht10
            have hle' : paramOn D e1' (ordC D e1' k).1 ≤ paramOn D e1' (ordC D e1' ⟨j.val - 1, by omega⟩).1 := by
              by_cases h : k.val = j.val - 1
              · exact le_of_eq (congrArg (fun x : Fin _ => paramOn D e1' (ordC D e1' x).1) (Fin.ext h))
              · exact le_of_lt (ordC_strictMono D e1' (Fin.mk_lt_mk.2 (show k.val < j.val - 1 by omega)))
            have hlen_pos' : 0 < ε / eLen e1' := div_pos hε_pos (heLen_pos e1')
            rw [hkc] at hle'; linarith
      · -- `e1` and `e2` share a vertex `v`! By `D.noncollinear`, `p = D.pos v`!
        have hshare : ∃ v : V, (v = e1.1.1 ∨ v = e1.1.2) ∧ (v = e2.1.1 ∨ v = e2.1.2) := by
          unfold DisjDirEdges at hdisj; push Not at hdisj
          by_cases h1 : e1.1.1 = e2.1.1
          · exact ⟨e1.1.1, Or.inl rfl, Or.inl h1⟩
          · by_cases h2 : e1.1.1 = e2.1.2
            · exact ⟨e1.1.1, Or.inl rfl, Or.inr h2⟩
            · by_cases h3 : e1.1.2 = e2.1.1
              · exact ⟨e1.1.2, Or.inr rfl, Or.inl h3⟩
              · exact ⟨e1.1.2, Or.inr rfl, Or.inr (hdisj h1 h2 h3)⟩
        obtain ⟨v, hv1, hv2⟩ := hshare
        -- Deduce `p = D.pos v` by `D.noncollinear`!
        have hp_v : p = D.pos v := by
          have hsh : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
              p ∈ ClosedSeg (D.pos x) (D.pos y) → p ∈ ClosedSeg (D.pos x) (D.pos z) → p = D.pos x := by
            intro x y z hxy hxz hyz ⟨s1, _, _, hs1⟩ ⟨s2, _, _, hs2⟩
            by_cases hs10 : s1 = 0
            · rw [hs1, hs10]; unfold segPoint; ext <;> ring
            · by_cases hs20 : s2 = 0
              · rw [hs2, hs20]; unfold segPoint; ext <;> ring
              · exfalso; apply D.noncollinear x y z hxy hxz hyz
                have hx := congrArg Prod.fst (hs1.symm.trans hs2)
                have hy := congrArg Prod.snd (hs1.symm.trans hs2)
                unfold segPoint at hx hy; dsimp only at hx hy
                have hmul : s2 * (s1 * crossR (D.pos x) (D.pos y) (D.pos z)) = 0 := by
                  unfold crossR
                  linear_combination ((D.pos y).2 - (D.pos x).2) * s1 * hx - ((D.pos y).1 - (D.pos x).1) * s1 * hy
                exact (mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hs20)).resolve_left hs10
          rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
          · exact hsh e1.1.1 e1.1.2 e2.1.2 (G.ne_of_adj e1.2.1) (h2 ▸ G.ne_of_adj e2.2.1)
              (fun h => heq_e (Subtype.ext (Prod.ext h2 h))) hpe1' (h2 ▸ hpe2')
          · exact hsh e1.1.1 e1.1.2 e2.1.1 (G.ne_of_adj e1.2.1) (h2 ▸ (G.ne_of_adj e2.2.1).symm)
              (fun h => by have := e1.2.2; have := e2.2.2; rw [h2, h] at *; omega) hpe1' (h2 ▸ ClosedSeg_symm hpe2')
          · exact hsh e1.1.2 e1.1.1 e2.1.2 (G.ne_of_adj e1.2.1).symm (h2 ▸ G.ne_of_adj e2.2.1)
              (fun h => by have := e1.2.2; have := e2.2.2; rw [h2, h] at *; omega) (ClosedSeg_symm hpe1') (h2 ▸ hpe2')
          · exact hsh e1.1.2 e1.1.1 e2.1.1 (G.ne_of_adj e1.2.1).symm (h2 ▸ (G.ne_of_adj e2.2.1).symm)
              (fun h => heq_e (Subtype.ext (Prod.ext h h2))) (ClosedSeg_symm hpe1') (h2 ▸ ClosedSeg_symm hpe2')
        have hside : ∀ (S : BaseSeg D) (t : ℝ), segT0 S ≤ t → t ≤ segT1 S →
            segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) t = D.pos v →
            (v = (segEdge S).1.1 ∨ v = (segEdge S).1.2) →
            (segT0 S = 0 ∧ (segEdge S).1.1 = v) ∨ (segT1 S = 1 ∧ (segEdge S).1.2 = v) := by
          intro S t ht0 ht1 hpt hv
          have hb := hseg_t_bounds S
          rcases hv with rfl | rfl
          · left
            have ht_zero : t = 0 := by
              have h0 : distSq (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) 0)
                               (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) t) = 0 := by
                rw [hpt]; unfold segPoint distSq; ring
              have hsq := hdist_on_edge (segEdge S) 0 t
              rw [h0, Real.sqrt_zero] at hsq
              have habs : |t - 0| = 0 := (mul_eq_zero.1 hsq.symm).resolve_right (heLen_pos _).ne'
              linarith [abs_eq_zero.1 habs]
            exact ⟨by linarith, rfl⟩
          · right
            have ht_one : t = 1 := by
              have h0 : distSq (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) 1)
                               (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) t) = 0 := by
                rw [hpt]; unfold segPoint distSq; ring
              have hsq := hdist_on_edge (segEdge S) 1 t
              rw [h0, Real.sqrt_zero] at hsq
              have habs : |t - 1| = 0 := (mul_eq_zero.1 hsq.symm).resolve_right (heLen_pos _).ne'
              linarith [abs_eq_zero.1 habs]
            exact ⟨by linarith, rfl⟩
        exact ⟨v, hp_v, hside S1 t1 ht10 ht11 (hpe1.symm.trans hp_v) hv1,
          hside S2 t2 ht20 ht21 (hpe2.symm.trans hp_v) hv2⟩
  -- Step 6: Choose `δ > 0` small enough for all skinny diamonds!
  -- (a) `δ < ε / 4`;
  -- (b) for every disjoint pair `(S1, S2)`, `4 * δ < √(ρ_seg S1 S2)`;
  -- (c) for every `(S, v)` with `D.pos v ∉ ClosedSeg (baseA S) (baseB S)`, `4 * δ < √(ρ_sv S v)`;
  -- (d) for every incident crossing `c` of a diamond `S`, `δ` keeps `d0, d1` strictly outside `[-1, 1]` in `affCoord c`;
  -- (e) for every pair of distinct edges `(e1, e2)` sharing a vertex `v`, `2 * δ / baseLen S` satisfies `cone_disjoint_of_dot_lt`!
  let disjSegBound : BaseSeg D × BaseSeg D → ℝ := fun ⟨S1, S2⟩ =>
    if h : Disjoint (ClosedSeg (baseA S1) (baseB S1)) (ClosedSeg (baseA S2) (baseB S2)) then
      Real.sqrt (Classical.choose (exists_distSq_pos_segs h)) / 4
    else 1
  have hdisjSeg_pos : ∀ x, 0 < disjSegBound x := fun ⟨S1, S2⟩ => by
    unfold disjSegBound; dsimp only; split_ifs with h
    · exact div_pos (Real.sqrt_pos.2 (Classical.choose_spec (exists_distSq_pos_segs h)).1) (by norm_num)
    · exact one_pos
  let vertSegBound : BaseSeg D × V → ℝ := fun ⟨S, v⟩ =>
    if h : D.pos v ∉ ClosedSeg (baseA S) (baseB S) then
      Real.sqrt (Classical.choose (exists_distSq_pos_seg h)) / 4
    else 1
  have hvertSeg_pos : ∀ x, 0 < vertSegBound x := fun ⟨S, v⟩ => by
    unfold vertSegBound; dsimp only
    by_cases h : D.pos v ∉ ClosedSeg (baseA S) (baseB S)
    · rw [dite_eq_left h]
      exact div_pos (Real.sqrt_pos.2 (Classical.choose_spec (exists_distSq_pos_seg h)).1) (by norm_num)
    · rw [dite_eq_right h]; exact one_pos
  -- Affine-normal slope bound at each crossing `c` and edge `e`:
  let affSlope (c : Crossing D) (e : DirEdge G) : ℝ :=
    let n : ℝ × ℝ := (-(eDir e).2, (eDir e).1)
    let det := (w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1
    (|(n.1 * (w2 c).2 - n.2 * (w2 c).1) / (ε * det)| +
     |((w1 c).1 * n.2 - (w1 c).2 * n.1) / (ε * det)| + 1)
  let affBound : Crossing D × BaseSeg D → ℝ := fun ⟨c, S⟩ =>
    baseLen S / (4 * ε * affSlope c (segEdge S))
  have haffBound_pos : ∀ x, 0 < affBound x := fun ⟨c, S⟩ => by
    unfold affBound affSlope
    have hL : 0 < baseLen S := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S)
    have hs : 0 < |( -(eDir (segEdge S)).2 * (w2 c).2 - (eDir (segEdge S)).1 * (w2 c).1) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))| +
      |((w1 c).1 * (eDir (segEdge S)).1 - (w1 c).2 * -(eDir (segEdge S)).2) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))| + 1 := by
      linarith [abs_nonneg ((-(eDir (segEdge S)).2 * (w2 c).2 - (eDir (segEdge S)).1 * (w2 c).1) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))),
                abs_nonneg (((w1 c).1 * (eDir (segEdge S)).1 - (w1 c).2 * -(eDir (segEdge S)).2) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1)))]
    positivity
  -- Cone-aperture bound at any shared vertex `v` between two distinct edges `e1 ≠ e2`!
  let outDir (e : DirEdge G) (v : V) : ℝ × ℝ :=
    if e.1.1 = v then eDir e else (-(eDir e).1, -(eDir e).2)
  have houtDir_unit : ∀ e v, (outDir e v).1 ^ 2 + (outDir e v).2 ^ 2 = 1 := fun e v => by
    unfold outDir; split_ifs <;> [exact heDir_unit e; (dsimp only; linarith [heDir_unit e])]
  have houtDir_ne : ∀ (e1 e2 : DirEdge G) (v : V), e1 ≠ e2 →
      (v = e1.1.1 ∨ v = e1.1.2) → (v = e2.1.1 ∨ v = e2.1.2) →
      (outDir e1 v).1 * (outDir e2 v).1 + (outDir e1 v).2 * (outDir e2 v).2 < 1 := by
    intro e1 e2 v hne hv1 hv2
    have hdot_le : (outDir e1 v).1 * (outDir e2 v).1 + (outDir e1 v).2 * (outDir e2 v).2 ≤ 1 := by
      have h1 := houtDir_unit e1 v; have h2 := houtDir_unit e2 v
      nlinarith [sq_nonneg ((outDir e1 v).1 - (outDir e2 v).1), sq_nonneg ((outDir e1 v).2 - (outDir e2 v).2)]
    apply lt_of_le_of_ne hdot_le
    intro hdot_eq
    have hEq : outDir e1 v = outDir e2 v := by
      have h1 := houtDir_unit e1 v; have h2 := houtDir_unit e2 v
      have hsq : ((outDir e1 v).1 - (outDir e2 v).1) ^ 2 + ((outDir e1 v).2 - (outDir e2 v).2) ^ 2 = 0 := by linarith
      exact Prod.ext (by nlinarith [sq_nonneg ((outDir e1 v).1 - (outDir e2 v).1), sq_nonneg ((outDir e1 v).2 - (outDir e2 v).2)])
        (by nlinarith [sq_nonneg ((outDir e1 v).1 - (outDir e2 v).1), sq_nonneg ((outDir e1 v).2 - (outDir e2 v).2)])
    -- If `outDir e1 v = outDir e2 v`, then `v` and the other two endpoints of `e1, e2` are collinear!
    let o1 : V := if e1.1.1 = v then e1.1.2 else e1.1.1
    let o2 : V := if e2.1.1 = v then e2.1.2 else e2.1.1
    have ho1_eq : D.pos o1 - D.pos v = (eLen e1 * (outDir e1 v).1, eLen e1 * (outDir e1 v).2) := by
      unfold o1 outDir eDir; rcases hv1 with rfl | rfl
      · simp only [↓reduceIte]; ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub]; field_simp [(heLen_pos e1).ne'])
      · have hne' : e1.1.1 ≠ e1.1.2 := G.ne_of_adj e1.2.1
        simp only [hne', ↓reduceIte]; ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub]; field_simp [(heLen_pos e1).ne']; ring)
    have ho2_eq : D.pos o2 - D.pos v = (eLen e2 * (outDir e2 v).1, eLen e2 * (outDir e2 v).2) := by
      unfold o2 outDir eDir; rcases hv2 with rfl | rfl
      · simp only [↓reduceIte]; ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub]; field_simp [(heLen_pos e2).ne'])
      · have hne' : e2.1.1 ≠ e2.1.2 := G.ne_of_adj e2.2.1
        simp only [hne', ↓reduceIte]; ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub]; field_simp [(heLen_pos e2).ne']; ring)
    have hvo1 : v ≠ o1 := by
      unfold o1; rcases hv1 with rfl | rfl
      · simp only [↓reduceIte]; exact G.ne_of_adj e1.2.1
      · simp only [G.ne_of_adj e1.2.1, ↓reduceIte]; exact (G.ne_of_adj e1.2.1).symm
    have hvo2 : v ≠ o2 := by
      unfold o2; rcases hv2 with rfl | rfl
      · simp only [↓reduceIte]; exact G.ne_of_adj e2.2.1
      · simp only [G.ne_of_adj e2.2.1, ↓reduceIte]; exact (G.ne_of_adj e2.2.1).symm
    have ho12 : o1 ≠ o2 := by
      intro heq; apply hne; unfold o1 o2 at heq
      rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
      · simp [h2] at heq; exact Subtype.ext (Prod.ext h2 heq)
      · simp [G.ne_of_adj e2.2.1, h2] at heq; have hlt1 := e1.2.2; have hlt2 := e2.2.2; rw [h2, heq] at hlt1; omega
      · have h1 := G.ne_of_adj e1.2.1; simp only [h1, ↓reduceIte] at heq; rw [h2] at heq; simp only [↓reduceIte] at heq
        have hlt1 := e1.2.2; have hlt2 := e2.2.2; rw [h2, heq] at hlt1; omega
      · have h1 := G.ne_of_adj e1.2.1; have h2' := G.ne_of_adj e2.2.1; rw [← h2] at h2'
        simp only [h1, h2', ↓reduceIte] at heq; exact Subtype.ext (Prod.ext heq h2)
    apply D.noncollinear v o1 o2 hvo1 hvo2 ho12
    have hx1 := congrArg Prod.fst ho1_eq; have hy1 := congrArg Prod.snd ho1_eq
    have hx2 := congrArg Prod.fst ho2_eq; have hy2 := congrArg Prod.snd ho2_eq
    dsimp only [Prod.fst_sub, Prod.snd_sub] at hx1 hy1 hx2 hy2
    unfold crossR; rw [hx1, hy1, hx2, hy2, hEq]; ring
  let coneBound : (BaseSeg D × BaseSeg D) × V → ℝ := fun ⟨⟨S1, S2⟩, v⟩ =>
    if h : segEdge S1 ≠ segEdge S2 ∧
        (v = (segEdge S1).1.1 ∨ v = (segEdge S1).1.2) ∧
        (v = (segEdge S2).1.1 ∨ v = (segEdge S2).1.2) then
      let gap := 1 - ((outDir (segEdge S1) v).1 * (outDir (segEdge S2) v).1 +
                      (outDir (segEdge S1) v).2 * (outDir (segEdge S2) v).2)
      min (baseLen S1) (baseLen S2) * (min gap 1) / 8
    else 1
  have hcone_pos : ∀ x, 0 < coneBound x := fun ⟨⟨S1, S2⟩, v⟩ => by
    unfold coneBound; dsimp only; split_ifs with h
    · have hg : 0 < 1 - ((outDir (segEdge S1) v).1 * (outDir (segEdge S2) v).1 +
          (outDir (segEdge S1) v).2 * (outDir (segEdge S2) v).2) := by
        linarith [houtDir_ne (segEdge S1) (segEdge S2) v h.1 h.2.1 h.2.2]
      have hL1 : 0 < baseLen S1 := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S1)
      have hL2 : 0 < baseLen S2 := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S2)
      have h1 : 0 < min (baseLen S1) (baseLen S2) := lt_min hL1 hL2
      have h2 : 0 < min _ (1 : ℝ) := lt_min hg one_pos
      positivity
    · exact one_pos
  obtain ⟨δ1, hδ1, hδ1_lt⟩ := exists_pos_lt_all disjSegBound hdisjSeg_pos
  obtain ⟨δ2, hδ2, hδ2_lt⟩ := exists_pos_lt_all vertSegBound hvertSeg_pos
  obtain ⟨δ3, hδ3, hδ3_lt⟩ := exists_pos_lt_all affBound haffBound_pos
  obtain ⟨δ4, hδ4, hδ4_lt⟩ := exists_pos_lt_all coneBound hcone_pos
  let δ : ℝ := min (min (ε / 4) δ1) (min δ2 (min δ3 δ4))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) hδ1) (lt_min hδ2 (lt_min hδ3 hδ4))
  have hδ_eps : 4 * δ ≤ ε := by
    have : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hδ_disj : ∀ S1 S2 : BaseSeg D,
      Disjoint (ClosedSeg (baseA S1) (baseB S1)) (ClosedSeg (baseA S2) (baseB S2)) →
      ∀ p1 ∈ ClosedSeg (baseA S1) (baseB S1), ∀ p2 ∈ ClosedSeg (baseA S2) (baseB S2),
        4 * δ < Real.sqrt (distSq p1 p2) := by
    intro S1 S2 h p1 hp1 p2 hp2
    have hlt : δ < disjSegBound (S1, S2) :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (hδ1_lt (S1, S2))
    unfold disjSegBound at hlt; dsimp only at hlt; rw [dite_eq_left h] at hlt
    have hspec := (Classical.choose_spec (exists_distSq_pos_segs h)).2 p1 hp1 p2 hp2
    have hsq := Real.sqrt_le_sqrt hspec
    linarith
  have hδ_vert : ∀ (S : BaseSeg D) (v : V), D.pos v ∉ ClosedSeg (baseA S) (baseB S) →
      ∀ p ∈ ClosedSeg (baseA S) (baseB S), 4 * δ < Real.sqrt (distSq (D.pos v) p) := by
    intro S v h p hp
    have hlt : δ < vertSegBound (S, v) :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (hδ2_lt (S, v))
    unfold vertSegBound at hlt; dsimp only at hlt; rw [dite_eq_left h] at hlt
    have hspec := (Classical.choose_spec (exists_distSq_pos_seg h)).2 p hp
    have hsq := Real.sqrt_le_sqrt hspec
    linarith
  have hδ_aff : ∀ (c : Crossing D) (S : BaseSeg D),
      δ * affSlope c (segEdge S) < baseLen S / (4 * ε) := by
    intro c S
    have hlt : δ < affBound (c, S) :=
      lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hδ3_lt (c, S))
    unfold affBound at hlt; dsimp only at hlt
    have hsl : 0 < affSlope c (segEdge S) := by
      unfold affSlope; linarith [abs_nonneg ((-(eDir (segEdge S)).2 * (w2 c).2 - (eDir (segEdge S)).1 * (w2 c).1) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))),
                                  abs_nonneg (((w1 c).1 * (eDir (segEdge S)).1 - (w1 c).2 * -(eDir (segEdge S)).2) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1)))]
    have hden : 0 < 4 * ε * affSlope c (segEdge S) := by positivity
    rw [lt_div_iff₀ hden] at hlt
    rw [lt_div_iff₀ (by positivity : 0 < 4 * ε)]
    linarith
  have hδ_cone : ∀ (S1 S2 : BaseSeg D) (v : V),
      segEdge S1 ≠ segEdge S2 →
      (v = (segEdge S1).1.1 ∨ v = (segEdge S1).1.2) →
      (v = (segEdge S2).1.1 ∨ v = (segEdge S2).1.2) →
      let α := 2 * δ / min (baseLen S1) (baseLen S2)
      2 * α + α ^ 2 < 1 - ((outDir (segEdge S1) v).1 * (outDir (segEdge S2) v).1 +
                           (outDir (segEdge S1) v).2 * (outDir (segEdge S2) v).2) := by
    intro S1 S2 v hne hv1 hv2
    have hlt : δ < coneBound ((S1, S2), v) :=
      lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (hδ4_lt ((S1, S2), v))
    unfold coneBound at hlt; dsimp only at hlt
    have hcond : segEdge S1 ≠ segEdge S2 ∧ (v = (segEdge S1).1.1 ∨ v = (segEdge S1).1.2) ∧
        (v = (segEdge S2).1.1 ∨ v = (segEdge S2).1.2) := ⟨hne, hv1, hv2⟩
    rw [dite_eq_left hcond] at hlt
    set Lmin := min (baseLen S1) (baseLen S2)
    set gap := 1 - ((outDir (segEdge S1) v).1 * (outDir (segEdge S2) v).1 +
                    (outDir (segEdge S1) v).2 * (outDir (segEdge S2) v).2)
    have hLmin : 0 < Lmin := lt_min (lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S1)) (lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S2))
    have hgap : 0 < gap := by linarith [houtDir_ne (segEdge S1) (segEdge S2) v hne hv1 hv2]
    have hα_lt : 2 * δ / Lmin < min gap 1 / 4 := by
      rw [div_lt_iff₀ hLmin]; linarith
    have hα_nn : 0 ≤ 2 * δ / Lmin := by positivity
    have hmg1 : min gap 1 ≤ 1 := min_le_right _ _
    have hmgg : min gap 1 ≤ gap := min_le_left _ _
    have hα_le1 : 2 * δ / Lmin ≤ 1 / 4 := by linarith
    nlinarith
  -- Step 7: Define the straight-line position map `pos' : PlanVert V (Crossing D) → ℝ × ℝ`!
  let diamSegOf (c : Crossing D) (s : Fin 2) : BaseSeg D :=
    let e := if s = 0 then c.1.1 else c.1.2
    have hce : c ∈ edgeCrossings D e := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [e]; split_ifs <;> [left; right] <;> rfl⟩
    .diamSeg e ((ordC D e).symm ⟨c, hce⟩)
  let pos' : PlanVert V (Crossing D) → ℝ × ℝ
    | .orig v => D.pos v
    | .x25 c u => x25Pos c u
    | .diam c s k =>
        let S := diamSegOf c s
        let A := baseA S
        let L := baseLen S
        let e := eDir (segEdge S)
        let n : ℝ × ℝ := (-e.2, e.1)
        if k = 0 then (A.1 + (L / 2) * e.1 + δ * n.1, A.2 + (L / 2) * e.2 + δ * n.2)
        else          (A.1 + (L / 2) * e.1 - δ * n.1, A.2 + (L / 2) * e.2 - δ * n.2)
  -- Helper: `diamSegOf (ordC D e j).1 (sideOn e (ordC D e j).1) = .diamSeg e j`!
  have hdiamSegOf_eq : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
      diamSegOf (ordC D e j).1 (sideOn e (ordC D e j).1) = .diamSeg e j := by
    intro e j
    set c := (ordC D e j).1
    have hce : c ∈ edgeCrossings D e := (ordC D e j).2
    have hor : c.1.1 = e ∨ c.1.2 = e := (Finset.mem_filter.1 hce).2
    have he_eq : (if sideOn e c = 0 then c.1.1 else c.1.2) = e := by
      unfold sideOn; by_cases h1 : c.1.1 = e
      · simp [h1]
      · simp [h1, hor.resolve_left h1]
    unfold diamSegOf; dsimp only
    generalize_proofs _ hce'
    revert hce'; rw [he_eq]; intro hce'
    congr 1; exact (ordC D e).symm_apply_apply j
  -- Helper: endpoints of every `BaseSeg D` match `pos'`!
  have hsegStart_pos : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
      pos' (segStart D e j) = baseA (.diamSeg e j) := by
    intro e j; unfold segStart baseA segT0 segEdge; dsimp only
    split_ifs with hj0
    · dsimp only [pos']; unfold segPoint; ext <;> ring
    · dsimp only [pos']; exact (hx25_port e _ (ordC D e ⟨j.val - 1, by omega⟩).2).2
  have hsegEnd_pos : ∀ (e : DirEdge G) (j : Fin (edgeCrossings D e).card),
      pos' (segEnd D e j) = baseB (.diamSeg e j) := by
    intro e j; unfold segEnd baseB segT1 segEdge
    dsimp only [pos']; exact (hx25_port e _ (ordC D e j).2).1
  have hfinal_pos : ∀ (e : DirEdge G) (hm : 0 < (edgeCrossings D e).card),
      pos' (.x25 (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
        (outPort (sideOn e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1))) = baseA (.finalSeg e hm) ∧
      pos' (.orig e.1.2) = baseB (.finalSeg e hm) := by
    intro e hm
    refine ⟨?_, ?_⟩
    · dsimp only [pos', baseA, segT0, segEdge]
      exact (hx25_port e _ (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2).2
    · dsimp only [pos', baseB, segT1, segEdge]; unfold segPoint; ext <;> ring
  -- Helper: every point `p` on an edge belonging to `S : BaseSeg D` satisfies the `BaseSeg` frame properties!
  let BelongsToSeg (S : BaseSeg D) (x y : PlanVert V (Crossing D)) : Prop :=
    match S with
    | .uncrossed e _ => (x = .orig e.1.1 ∧ y = .orig e.1.2) ∨ (x = .orig e.1.2 ∧ y = .orig e.1.1)
    | .diamSeg e j =>
        let c := (ordC D e j).1; let s := sideOn e c
        let inD (a b : PlanVert V (Crossing D)) :=
          (a = segStart D e j ∧ (b = .diam c s 0 ∨ b = .diam c s 1)) ∨
          (a = .diam c s 0 ∧ b = .diam c s 1) ∨
          ((a = .diam c s 0 ∨ a = .diam c s 1) ∧ b = segEnd D e j)
        inD x y ∨ inD y x
    | .finalSeg e hm =>
        let last := (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
        (x = .x25 last (outPort (sideOn e last)) ∧ y = .orig e.1.2) ∨
        (x = .orig e.1.2 ∧ y = .x25 last (outPort (sideOn e last)))
  have hseg_frame : ∀ (S : BaseSeg D) (x y : PlanVert V (Crossing D)),
      BelongsToSeg S x y → ∀ p ∈ ClosedSeg (pos' x) (pos' y),
        ∃ ξ η : ℝ,
          0 ≤ ξ ∧ ξ ≤ baseLen S ∧ |η| ≤ δ ∧
          |η| ≤ (2 * δ / baseLen S) * ξ ∧ |η| ≤ (2 * δ / baseLen S) * (baseLen S - ξ) ∧
          p = ((baseA S).1 + ξ * (eDir (segEdge S)).1 - η * (eDir (segEdge S)).2,
               (baseA S).2 + ξ * (eDir (segEdge S)).2 + η * (eDir (segEdge S)).1) ∧
          distSq p (segPoint (baseA S) (baseB S) (ξ / baseLen S)) ≤ δ ^ 2 := by
    intro S x y hB p hp
    have hL : 0 < baseLen S := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S)
    have hsingle : ∀ a b, pos' a = baseA S → pos' b = baseB S → p ∈ ClosedSeg (pos' a) (pos' b) →
        ∃ ξ η : ℝ, 0 ≤ ξ ∧ ξ ≤ baseLen S ∧ |η| ≤ δ ∧
          |η| ≤ (2 * δ / baseLen S) * ξ ∧ |η| ≤ (2 * δ / baseLen S) * (baseLen S - ξ) ∧
          p = ((baseA S).1 + ξ * (eDir (segEdge S)).1 - η * (eDir (segEdge S)).2,
               (baseA S).2 + ξ * (eDir (segEdge S)).2 + η * (eDir (segEdge S)).1) ∧
          distSq p (segPoint (baseA S) (baseB S) (ξ / baseLen S)) ≤ δ ^ 2 := by
      intro a b hA hB' hp'
      rcases hp' with ⟨t, ht0, ht1, rfl⟩
      refine ⟨t * baseLen S, 0, by positivity, by nlinarith, by simp [hδ_pos.le],
        by simp; positivity, by simp; exact mul_nonneg (div_nonneg (by linarith) hL.le) (by nlinarith), ?_, ?_⟩
      · rw [hA, hB', hbaseB_eq S]; unfold segPoint; ext <;> dsimp only <;> ring
      · rw [hA, hB', show t * baseLen S / baseLen S = t by field_simp [hL.ne']]; unfold distSq; norm_num; positivity
    cases S with
    | uncrossed e hm =>
      have hA0 : pos' (.orig e.1.1) = baseA (.uncrossed e hm) := by dsimp [pos', baseA, segT0, segEdge]; unfold segPoint; ext <;> ring
      have hB0 : pos' (.orig e.1.2) = baseB (.uncrossed e hm) := by dsimp [pos', baseB, segT1, segEdge]; unfold segPoint; ext <;> ring
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsingle (.orig e.1.1) (.orig e.1.2) hA0 hB0 hp
      · exact hsingle (.orig e.1.1) (.orig e.1.2) hA0 hB0 (ClosedSeg_symm hp)
    | finalSeg e hm =>
      obtain ⟨hA0, hB0⟩ := hfinal_pos e hm
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsingle (.x25 (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
            (outPort (sideOn e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1)))
          (.orig e.1.2) hA0 hB0 hp
      · exact hsingle (.x25 (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
            (outPort (sideOn e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1)))
          (.orig e.1.2) hA0 hB0 (ClosedSeg_symm hp)
    | diamSeg e j =>
      have hfrm := diamond_point_frame (A := baseA (.diamSeg e j)) (heDir_unit e) hL hδ_pos
      have hd0 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) =
          ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 + δ * (-(eDir e).2),
           (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 + δ * (eDir e).1) := by
        dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
      have hd1 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1) =
          ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 - δ * (-(eDir e).2),
           (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 - δ * (eDir e).1) := by
        dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
      have hB_eq := hbaseB_eq (.diamSeg e j)
      have hA_eq := hsegStart_pos e j
      have hE_eq := hsegEnd_pos e j
      have hcase : ∀ a b,
          ((a = segStart D e j ∧ (b = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0 ∨
                                  b = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1)) ∨
           (a = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0 ∧
            b = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1) ∨
           ((a = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0 ∨
             a = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1) ∧ b = segEnd D e j)) →
          p ∈ ClosedSeg (pos' a) (pos' b) →
          ∃ ξ η : ℝ, 0 ≤ ξ ∧ ξ ≤ baseLen (.diamSeg e j) ∧ |η| ≤ δ ∧
            |η| ≤ (2 * δ / baseLen (.diamSeg e j)) * ξ ∧
            |η| ≤ (2 * δ / baseLen (.diamSeg e j)) * (baseLen (.diamSeg e j) - ξ) ∧
            p = ((baseA (.diamSeg e j)).1 + ξ * (eDir e).1 - η * (eDir e).2,
                 (baseA (.diamSeg e j)).2 + ξ * (eDir e).2 + η * (eDir e).1) ∧
            distSq p (segPoint (baseA (.diamSeg e j)) (baseB (.diamSeg e j)) (ξ / baseLen (.diamSeg e j))) ≤ δ ^ 2 := by
        intro a b hab hp'
        obtain ⟨ξ, η, h1, h2, h3, h4, h5, h6, h7⟩ := hfrm (pos' a) (pos' b) (by
          rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
          · exact Or.inl ⟨hA_eq, Or.inl hd0⟩
          · exact Or.inl ⟨hA_eq, Or.inr hd1⟩
          · exact Or.inr (Or.inl ⟨hd0, hd1⟩)
          · exact Or.inr (Or.inr ⟨Or.inl hd0, hE_eq.trans hB_eq⟩)
          · exact Or.inr (Or.inr ⟨Or.inr hd1, hE_eq.trans hB_eq⟩)) p hp'
        exact ⟨ξ, η, h1, h2, h3, h4, h5, h6, by rwa [← hB_eq] at h7⟩
      rcases hB with h1 | h2
      · exact hcase x y h1 hp
      · exact hcase y x h2 (ClosedSeg_symm hp)
  -- Helper: affine separation between ANY `BaseSeg S` and an INCIDENT crossing `c`!
  have hseg_vs_inc_x25 : ∀ (S : BaseSeg D) (c : Crossing D) (x y : PlanVert V (Crossing D))
      (u w : Fin 25) (p : ℝ × ℝ),
      BelongsToSeg S x y →
      (isStartCross S c ∨ isEndCross S c) →
      p ∈ ClosedSeg (pos' x) (pos' y) →
      p ∈ ClosedSeg (pos' (.x25 c u)) (pos' (.x25 c w)) →
      ∃ port : Fin 25, p = pos' (.x25 c port) ∧
        (x = .x25 c port ∨ y = .x25 c port) ∧ (u = port ∨ w = port) := by
    intro S c x y u w p hB hinc hp1 hp2
    obtain ⟨ξ, η, hξ0, hξL, hηδ, hη0, hηL, hp_frm, _⟩ := hseg_frame S x y hB p hp1
    rcases hp2 with ⟨tx, htx0, htx1, hp2e⟩
    have hL : 0 < baseLen S := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S)
    have hdet := hw_det c
    -- Write `affCoord` of `p` from BOTH sides!
    have hcr_x25 : affCoord (crossPt D c) ε (w1 c) (w2 c) p = segPoint (x25Unit u) (x25Unit w) tx := by
      rw [hp2e]; dsimp only [pos', x25Pos]
      rw [← affBox_segPoint, affCoord_affBox hε_pos.ne' hdet]
    -- Also compute `affCoord` of `p` from `hp_frm`!
    set e := segEdge S
    have hce : c ∈ edgeCrossings D e := by
      rcases hinc with hs | he
      · cases S with
        | uncrossed _ _ => exact False.elim hs
        | diamSeg e' j => rcases hs with ⟨hj0, rfl⟩; exact (ordC D e' ⟨j.val - 1, by omega⟩).2
        | finalSeg e' hm => rw [← hs]; exact (ordC D e' ⟨(edgeCrossings D e').card - 1, by omega⟩).2
      · cases S with
        | uncrossed _ _ => exact False.elim he
        | diamSeg e' j => rw [← he]; exact (ordC D e' j).2
        | finalSeg _ _ => exact False.elim he
    have hor : c.1.1 = e ∨ c.1.2 = e := (Finset.mem_filter.1 hce).2
    -- Split by `(isStartCross vs isEndCross)` × `(c.1.1 = e vs c.1.2 = e)` (4 identical linear-inequality checks!).
    have hn_lin : ∀ (s0 : ℝ),
        let q0 : ℝ × ℝ := ((crossPt D c).1 + s0 * (eDir e).1, (crossPt D c).2 + s0 * (eDir e).2)
        let n : ℝ × ℝ := (-(eDir e).2, (eDir e).1)
        let p' : ℝ × ℝ := (q0.1 + η * n.1, q0.2 + η * n.2)
        (c.1.1 = e → |(affCoord (crossPt D c) ε (w1 c) (w2 c) p').1 - (-s0 / ε)| ≤ |η| * affSlope c e) ∧
        (c.1.2 = e → |(affCoord (crossPt D c) ε (w1 c) (w2 c) p').2 - (-s0 / ε)| ≤ |η| * affSlope c e) := by
      intro s0
      constructor
      · intro h1
        have hdiff : (affCoord (crossPt D c) ε (w1 c) (w2 c)
            (((crossPt D c).1 + s0 * (eDir e).1 + η * -(eDir e).2),
             ((crossPt D c).2 + s0 * (eDir e).2 + η * (eDir e).1))).1 - (-s0 / ε) =
            η * ((-(eDir e).2 * (w2 c).2 - (eDir e).1 * (w2 c).1) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))) := by
          unfold affCoord; dsimp only; rw [← h1]
          set det := (w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1
          have hdet' : det ≠ 0 := hdet
          field_simp [hε_pos.ne', hdet']; dsimp only [det, w1]; ring
        rw [hdiff, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg η)
        unfold affSlope; linarith [abs_nonneg (((w1 c).1 * (eDir e).1 - (w1 c).2 * -(eDir e).2) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1)))]
      · intro h2
        have hdiff : (affCoord (crossPt D c) ε (w1 c) (w2 c)
            (((crossPt D c).1 + s0 * (eDir e).1 + η * -(eDir e).2),
             ((crossPt D c).2 + s0 * (eDir e).2 + η * (eDir e).1))).2 - (-s0 / ε) =
            η * (((w1 c).1 * (eDir e).1 - (w1 c).2 * -(eDir e).2) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))) := by
          unfold affCoord; dsimp only; rw [← h2]
          set det := (w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1
          have hdet' : det ≠ 0 := hdet
          field_simp [hε_pos.ne', hdet']; dsimp only [det, w2]; ring
        rw [hdiff, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg η)
        unfold affSlope; linarith [abs_nonneg ((-(eDir e).2 * (w2 c).2 - (eDir e).1 * (w2 c).1) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1)))]
    have hη_bound_ξ : |η| * affSlope c e ≤ ξ / (2 * ε) := by
      have h1 := hδ_aff c S
      have h2 : (2 * δ / baseLen S) * affSlope c e < 1 / (2 * ε) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
        rw [lt_div_iff₀ (by positivity : 0 < 4 * ε)] at h1
        have : 1 / (2 * ε) * baseLen S = baseLen S / (2 * ε) := by ring
        rw [this, lt_div_iff₀ (by positivity : 0 < 2 * ε)]; linarith
      have hsl : 0 ≤ affSlope c e := by
        unfold affSlope; linarith [abs_nonneg ((-(eDir e).2 * (w2 c).2 - (eDir e).1 * (w2 c).1) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))),
                                    abs_nonneg (((w1 c).1 * (eDir e).1 - (w1 c).2 * -(eDir e).2) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1)))]
      calc |η| * affSlope c e ≤ ((2 * δ / baseLen S) * ξ) * affSlope c e := mul_le_mul_of_nonneg_right hη0 hsl
        _ = ((2 * δ / baseLen S) * affSlope c e) * ξ := by ring
        _ ≤ (1 / (2 * ε)) * ξ := mul_le_mul_of_nonneg_right h2.le hξ0
        _ = ξ / (2 * ε) := by ring
    have hη_bound_L : |η| * affSlope c e ≤ (baseLen S - ξ) / (2 * ε) := by
      have h1 := hδ_aff c S
      have h2 : (2 * δ / baseLen S) * affSlope c e < 1 / (2 * ε) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
        rw [lt_div_iff₀ (by positivity : 0 < 4 * ε)] at h1
        have : 1 / (2 * ε) * baseLen S = baseLen S / (2 * ε) := by ring
        rw [this, lt_div_iff₀ (by positivity : 0 < 2 * ε)]; linarith
      have hsl : 0 ≤ affSlope c e := by
        unfold affSlope; linarith [abs_nonneg ((-(eDir e).2 * (w2 c).2 - (eDir e).1 * (w2 c).1) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1))),
                                    abs_nonneg (((w1 c).1 * (eDir e).1 - (w1 c).2 * -(eDir e).2) / (ε * ((w1 c).1 * (w2 c).2 - (w1 c).2 * (w2 c).1)))]
      calc |η| * affSlope c e ≤ ((2 * δ / baseLen S) * (baseLen S - ξ)) * affSlope c e := mul_le_mul_of_nonneg_right hηL hsl
        _ = ((2 * δ / baseLen S) * affSlope c e) * (baseLen S - ξ) := by ring
        _ ≤ (1 / (2 * ε)) * (baseLen S - ξ) := mul_le_mul_of_nonneg_right h2.le (by linarith)
        _ = (baseLen S - ξ) / (2 * ε) := by ring
    have hext := x25Unit_seg_extremes u w htx0 htx1
    rcases hinc with hs | he
    · -- `isStartCross S c`: `baseA S = crossPt D c + ε • eDir e`, so `s0 = ε + ξ`, `-s0 / ε = -1 - ξ / ε`!
      have hbaseA_c : baseA S = ((crossPt D c).1 + ε * (eDir e).1, (crossPt D c).2 + ε * (eDir e).2) := by
        have hpc := (paramOn_spec D e hce).2.2
        have ht0_eq : segT0 S = paramOn D e c + ε / eLen e := by
          cases S with
          | uncrossed _ _ => exact False.elim hs
          | diamSeg e' j => rcases hs with ⟨hj0, rfl⟩; dsimp only [e, segEdge, segT0]; simp only [hj0, ↓reduceDIte]
          | finalSeg e' hm => rw [← hs]
        unfold baseA; rw [ht0_eq, hseg_dir, ← hpc, hseg_dir]
        ext <;> (dsimp only; field_simp [(heLen_pos e).ne']; ring)
      have hp_eq : p = (((crossPt D c).1 + (ε + ξ) * (eDir e).1 + η * -(eDir e).2),
                        ((crossPt D c).2 + (ε + ξ) * (eDir e).2 + η * (eDir e).1)) := by
        rw [hp_frm, hbaseA_c]; ext <;> dsimp only <;> ring
      -- Conclude `ξ = 0 ∧ η = 0`, hence `p = baseA S = pos' (.x25 c (outPort (sideOn e c)))`!
      have hξ_zero : ξ = 0 ∧ η = 0 ∧ (u = outPort (sideOn e c) ∨ w = outPort (sideOn e c)) := by
        by_cases h1 : c.1.1 = e
        · have hb := (hn_lin (ε + ξ)).1 h1
          rw [← hp_eq, hcr_x25] at hb
          have hge := hext.2.2.1.1
          have hle1 : (segPoint (x25Unit u) (x25Unit w) tx).1 ≤ -(ε + ξ) / ε + |η| * affSlope c e := by
            linarith [(abs_le.1 hb).2]
          have hξ0' : ξ = 0 := by
            have h1' : -(ε + ξ) / ε = -1 - 2 * (ξ / (2 * ε)) := by field_simp [hε_pos.ne']; ring
            have hξ_le : ξ / (2 * ε) ≤ 0 := by linarith
            have hmul : ξ = (ξ / (2 * ε)) * (2 * ε) := by field_simp [hε_pos.ne']
            nlinarith [hε_pos]
          have hη0' : η = 0 := by rw [hξ0', mul_zero] at hη0; exact abs_eq_zero.1 (le_antisymm hη0 (abs_nonneg _))
          have hEq1 : (segPoint (x25Unit u) (x25Unit w) tx).1 = -1 := by
            have : -(ε + ξ) / ε = -1 := by rw [hξ0', add_zero]; exact neg_div_self hε_pos.ne'
            rw [hη0', abs_zero, zero_mul] at hle1; linarith
          have huw := hext.2.2.1.2 hEq1
          have hport : outPort (sideOn e c) = 2 := by unfold sideOn outPort; simp [h1]
          rw [hport]; exact ⟨hξ0', hη0', by rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]⟩
        · have h2 : c.1.2 = e := hor.resolve_left h1
          have hb := (hn_lin (ε + ξ)).2 h2
          rw [← hp_eq, hcr_x25] at hb
          have hge := hext.2.2.2.2.1
          have hle1 : (segPoint (x25Unit u) (x25Unit w) tx).2 ≤ -(ε + ξ) / ε + |η| * affSlope c e := by
            linarith [(abs_le.1 hb).2]
          have hξ0' : ξ = 0 := by
            have h1' : -(ε + ξ) / ε = -1 - 2 * (ξ / (2 * ε)) := by field_simp [hε_pos.ne']; ring
            have hξ_le : ξ / (2 * ε) ≤ 0 := by linarith
            have hmul : ξ = (ξ / (2 * ε)) * (2 * ε) := by field_simp [hε_pos.ne']
            nlinarith [hε_pos]
          have hη0' : η = 0 := by rw [hξ0', mul_zero] at hη0; exact abs_eq_zero.1 (le_antisymm hη0 (abs_nonneg _))
          have hEq1 : (segPoint (x25Unit u) (x25Unit w) tx).2 = -1 := by
            have : -(ε + ξ) / ε = -1 := by rw [hξ0', add_zero]; exact neg_div_self hε_pos.ne'
            rw [hη0', abs_zero, zero_mul] at hle1; linarith
          have huw := hext.2.2.2.2.2 hEq1
          have hport : outPort (sideOn e c) = 3 := by unfold sideOn outPort; simp [h1]
          rw [hport]; exact ⟨hξ0', hη0', by rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]⟩
      obtain ⟨hξz, hηz, huw⟩ := hξ_zero
      have hp_baseA : p = baseA S := by rw [hp_frm, hξz, hηz]; ext <;> dsimp only <;> ring
      have hport_pos : pos' (.x25 c (outPort (sideOn e c))) = baseA S := by
        cases S with
        | uncrossed _ _ => exact False.elim hs
        | diamSeg e' j =>
          rcases hs with ⟨hj0, rfl⟩
          rw [← hsegStart_pos e' j]; unfold segStart; rw [dite_eq_right (fun h => absurd h hj0)]
        | finalSeg e' hm => rw [← hs]; exact (hfinal_pos e' hm).1
      refine ⟨outPort (sideOn e c), hp_baseA.trans hport_pos.symm, ?_, huw⟩
      -- Show `x = .x25 c (outPort (sideOn e c)) ∨ y = .x25 c (outPort (sideOn e c))`!
      cases S with
      | uncrossed _ _ => exact False.elim hs
      | finalSeg e' hm =>
        dsimp only [isStartCross] at hs; subst hs
        rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
      | diamSeg e' j =>
        rcases hs with ⟨hj0, rfl⟩
        have hstart_eq : segStart D e' j = .x25 (ordC D e' ⟨j.val - 1, by omega⟩).1
            (outPort (sideOn e' (ordC D e' ⟨j.val - 1, by omega⟩).1)) := by
          unfold segStart; rw [dite_eq_right (fun h => absurd h hj0)]
        -- Since `p = baseA (.diamSeg e' j)` lies on `ClosedSeg (pos' x) (pos' y)` in the diamond `{A, B, d0, d1}`,
        -- by `diamond_local_embed`, `segStart` MUST be one of `x, y`!
        have hloc := diamond_local_embed (A := baseA (.diamSeg e' j)) (heDir_unit e') hL hδ_pos
        have hd0 : pos' (.diam (ordC D e' j).1 (sideOn e' (ordC D e' j).1) 0) =
            ((baseA (.diamSeg e' j)).1 + (baseLen (.diamSeg e' j) / 2) * (eDir e').1 + δ * (-(eDir e').2),
             (baseA (.diamSeg e' j)).2 + (baseLen (.diamSeg e' j) / 2) * (eDir e').2 + δ * (eDir e').1) := by
          dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
        have hd1 : pos' (.diam (ordC D e' j).1 (sideOn e' (ordC D e' j).1) 1) =
            ((baseA (.diamSeg e' j)).1 + (baseLen (.diamSeg e' j) / 2) * (eDir e').1 - δ * (-(eDir e').2),
             (baseA (.diamSeg e' j)).2 + (baseLen (.diamSeg e' j) / 2) * (eDir e').2 - δ * (eDir e').1) := by
          dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
        have hB_eq := hbaseB_eq (.diamSeg e' j)
        have hE_eq := hsegEnd_pos e' j
        rcases hB with (⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | (⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
        · exact Or.inl hstart_eq
        · exfalso; exact hloc.2.1 2 3 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hp_baseA]; exact hp1)
        · exfalso; exact hloc.2.1 2 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hB_eq, ← hE_eq, ← hp_baseA]; exact hp1)
        · exfalso; exact hloc.2.1 3 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd1, ← hB_eq, ← hE_eq, ← hp_baseA]; exact hp1)
        · exact Or.inr hstart_eq
        · exfalso; exact hloc.2.1 2 3 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hp_baseA]; exact ClosedSeg_symm hp1)
        · exfalso; exact hloc.2.1 2 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hB_eq, ← hE_eq, ← hp_baseA]; exact ClosedSeg_symm hp1)
        · exfalso; exact hloc.2.1 3 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd1, ← hB_eq, ← hE_eq, ← hp_baseA]; exact ClosedSeg_symm hp1)
    · -- `isEndCross S c`: `baseB S = crossPt D c - ε • eDir e`, so `s0 = -(ε + (L - ξ))`, `-s0 / ε = 1 + (L - ξ) / ε`!
      have hbaseB_c : baseB S = ((crossPt D c).1 - ε * (eDir e).1, (crossPt D c).2 - ε * (eDir e).2) := by
        have hpc := (paramOn_spec D e hce).2.2
        have ht1_eq : segT1 S = paramOn D e c - ε / eLen e := by
          cases S with
          | uncrossed _ _ => exact False.elim he
          | diamSeg e' j => dsimp [isEndCross] at he; rw [← he]
          | finalSeg _ _ => exact False.elim he
        unfold baseB; rw [ht1_eq, hseg_dir, ← hpc, hseg_dir]
        ext <;> (dsimp only; field_simp [(heLen_pos e).ne']; ring)
      have hp_eq : p = (((crossPt D c).1 + (-(ε + (baseLen S - ξ))) * (eDir e).1 + η * -(eDir e).2),
                        ((crossPt D c).2 + (-(ε + (baseLen S - ξ))) * (eDir e).2 + η * (eDir e).1)) := by
        have hBA : baseA S = ((baseB S).1 - baseLen S * (eDir e).1, (baseB S).2 - baseLen S * (eDir e).2) := by
          rw [hbaseB_eq S]; ext <;> dsimp only <;> ring
        rw [hp_frm, hBA, hbaseB_c]; ext <;> dsimp only <;> ring
      have hξ_L : ξ = baseLen S ∧ η = 0 ∧ (u = inPort (sideOn e c) ∨ w = inPort (sideOn e c)) := by
        by_cases h1 : c.1.1 = e
        · have hb := (hn_lin (-(ε + (baseLen S - ξ)))).1 h1
          rw [← hp_eq, hcr_x25] at hb
          have hle_x := hext.2.1.1
          have hge1 : -(-(ε + (baseLen S - ξ))) / ε - |η| * affSlope c e ≤ (segPoint (x25Unit u) (x25Unit w) tx).1 := by
            linarith [(abs_le.1 hb).1]
          have hξL' : ξ = baseLen S := by
            have h1' : -(-(ε + (baseLen S - ξ))) / ε = 1 + 2 * ((baseLen S - ξ) / (2 * ε)) := by field_simp [hε_pos.ne']
            have hle0 : (baseLen S - ξ) / (2 * ε) ≤ 0 := by linarith
            have hmul : baseLen S - ξ = ((baseLen S - ξ) / (2 * ε)) * (2 * ε) := by field_simp [hε_pos.ne']
            nlinarith [hε_pos]
          have hη0' : η = 0 := by rw [hξL', sub_self, mul_zero] at hηL; exact abs_eq_zero.1 (le_antisymm hηL (abs_nonneg _))
          have hEq1 : (segPoint (x25Unit u) (x25Unit w) tx).1 = 1 := by
            have : -(-(ε + (baseLen S - ξ))) / ε = 1 := by rw [hξL', sub_self, add_zero, neg_neg]; exact div_self hε_pos.ne'
            rw [hη0', abs_zero, zero_mul] at hge1; linarith
          have huw := hext.2.1.2 hEq1
          have hport : inPort (sideOn e c) = 0 := by unfold sideOn inPort; simp [h1]
          rw [hport]; exact ⟨hξL', hη0', by rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]⟩
        · have h2 : c.1.2 = e := hor.resolve_left h1
          have hb := (hn_lin (-(ε + (baseLen S - ξ)))).2 h2
          rw [← hp_eq, hcr_x25] at hb
          have hle_x := hext.2.2.2.1.1
          have hge1 : -(-(ε + (baseLen S - ξ))) / ε - |η| * affSlope c e ≤ (segPoint (x25Unit u) (x25Unit w) tx).2 := by
            linarith [(abs_le.1 hb).1]
          have hξL' : ξ = baseLen S := by
            have h1' : -(-(ε + (baseLen S - ξ))) / ε = 1 + 2 * ((baseLen S - ξ) / (2 * ε)) := by field_simp [hε_pos.ne']
            have hle0 : (baseLen S - ξ) / (2 * ε) ≤ 0 := by linarith
            have hmul : baseLen S - ξ = ((baseLen S - ξ) / (2 * ε)) * (2 * ε) := by field_simp [hε_pos.ne']
            nlinarith [hε_pos]
          have hη0' : η = 0 := by rw [hξL', sub_self, mul_zero] at hηL; exact abs_eq_zero.1 (le_antisymm hηL (abs_nonneg _))
          have hEq1 : (segPoint (x25Unit u) (x25Unit w) tx).2 = 1 := by
            have : -(-(ε + (baseLen S - ξ))) / ε = 1 := by rw [hξL', sub_self, add_zero, neg_neg]; exact div_self hε_pos.ne'
            rw [hη0', abs_zero, zero_mul] at hge1; linarith
          have huw := hext.2.2.2.1.2 hEq1
          have hport : inPort (sideOn e c) = 1 := by unfold sideOn inPort; simp [h1]
          rw [hport]; exact ⟨hξL', hη0', by rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]⟩
      obtain ⟨hξL', hηz, huw⟩ := hξ_L
      have hp_baseB : p = baseB S := by rw [hp_frm, hξL', hηz, hbaseB_eq S]; ext <;> dsimp only <;> ring
      cases S with
      | uncrossed _ _ => exact False.elim he
      | finalSeg _ _ => exact False.elim he
      | diamSeg e' j =>
        dsimp only [isEndCross] at he; subst he
        have hport_pos : pos' (.x25 (ordC D e' j).1 (inPort (sideOn e' (ordC D e' j).1))) = baseB (.diamSeg e' j) :=
          hsegEnd_pos e' j
        refine ⟨inPort (sideOn e' (ordC D e' j).1), hp_baseB.trans hport_pos.symm, ?_, huw⟩
        have hloc := diamond_local_embed (A := baseA (.diamSeg e' j)) (heDir_unit e') hL hδ_pos
        have hd0 : pos' (.diam (ordC D e' j).1 (sideOn e' (ordC D e' j).1) 0) =
            ((baseA (.diamSeg e' j)).1 + (baseLen (.diamSeg e' j) / 2) * (eDir e').1 + δ * (-(eDir e').2),
             (baseA (.diamSeg e' j)).2 + (baseLen (.diamSeg e' j) / 2) * (eDir e').2 + δ * (eDir e').1) := by
          dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
        have hd1 : pos' (.diam (ordC D e' j).1 (sideOn e' (ordC D e' j).1) 1) =
            ((baseA (.diamSeg e' j)).1 + (baseLen (.diamSeg e' j) / 2) * (eDir e').1 - δ * (-(eDir e').2),
             (baseA (.diamSeg e' j)).2 + (baseLen (.diamSeg e' j) / 2) * (eDir e').2 - δ * (eDir e').1) := by
          dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
        have hB_eq := hbaseB_eq (.diamSeg e' j)
        have hA_eq := hsegStart_pos e' j
        rcases hB with (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩) | (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩)
        · exfalso; exact hloc.2.1 0 2 1 (by simp) (by decide) (by decide) (by dsimp only; rw [← hB_eq, ← hp_baseB, ← hd0, ← hA_eq]; exact hp1)
        · exfalso; exact hloc.2.1 0 3 1 (by simp) (by decide) (by decide) (by dsimp only; rw [← hB_eq, ← hp_baseB, ← hd1, ← hA_eq]; exact hp1)
        · exfalso; exact hloc.2.1 2 3 1 (by simp) (by decide) (by decide) (by dsimp only; rw [← hB_eq, ← hp_baseB, ← hd0, ← hd1]; exact hp1)
        · exact Or.inr rfl
        · exfalso; exact hloc.2.1 0 2 1 (by simp) (by decide) (by decide) (by dsimp only; rw [← hB_eq, ← hp_baseB, ← hd0, ← hA_eq]; exact ClosedSeg_symm hp1)
        · exfalso; exact hloc.2.1 0 3 1 (by simp) (by decide) (by decide) (by dsimp only; rw [← hB_eq, ← hp_baseB, ← hd1, ← hA_eq]; exact ClosedSeg_symm hp1)
        · exfalso; exact hloc.2.1 2 3 1 (by simp) (by decide) (by decide) (by dsimp only; rw [← hB_eq, ← hp_baseB, ← hd0, ← hd1]; exact ClosedSeg_symm hp1)
        · exact Or.inl rfl
  -- Step 8: Classify EVERY edge of `planarizeGraph D` as either `inX25` or `BelongsToSeg S`!
  have hedge_classify : ∀ x y : PlanVert V (Crossing D), (planarizeGraph D).Adj x y →
      (∃ c u w, x = .x25 c u ∧ y = .x25 c w ∧ x25Graph.Adj u w) ∨
      (∃ S : BaseSeg D, BelongsToSeg S x y) := by
    intro x y hadj
    have hdir : ∀ a b, PlanDirAdj D a b →
        (∃ c u w, a = .x25 c u ∧ b = .x25 c w ∧ x25Graph.Adj u w) ∨ (∃ S : BaseSeg D, BelongsToSeg S a b) := by
      rintro a b (⟨c, u, w, rfl, rfl, h⟩ | ⟨e, hm, rfl, rfl⟩ | ⟨e, j, h⟩ | ⟨e, hm, rfl, rfl⟩)
      · exact Or.inl ⟨c, u, w, rfl, rfl, h⟩
      · exact Or.inr ⟨.uncrossed e hm, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨.diamSeg e j, Or.inl h⟩
      · exact Or.inr ⟨.finalSeg e hm, Or.inl ⟨rfl, rfl⟩⟩
    rcases hadj with h1 | h2
    · exact hdir x y h1
    · rcases hdir y x h2 with ⟨c, u, w, rfl, rfl, h⟩ | ⟨S, hS⟩
      · exact Or.inl ⟨c, w, u, rfl, rfl, x25Graph.symm.symm _ _ h⟩
      · refine Or.inr ⟨S, ?_⟩
        cases S with
        | uncrossed _ _ => rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
        | finalSeg _ _ => rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
        | diamSeg _ _ => exact hS.symm
  -- Step 9: Prove ALL THREE axioms of `IsStraightLineEmbedding (planarizeGraph D) pos'`!
  -- First, helper showing ANY diamond vertex `.diam c s k` is strictly off every base segment (`dist = δ`)!
  have hdiam_pt_in_seg : ∀ c s k,
      let S := diamSegOf c s
      pos' (.diam c s k) ∈ ClosedSeg (pos' (.diam c s 0)) (pos' (.diam c s 1)) ∧
      BelongsToSeg S (.diam c s 0) (.diam c s 1) := by
    intro c s k
    let e := if s = 0 then c.1.1 else c.1.2
    have hce : c ∈ edgeCrossings D e := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [e]; split_ifs <;> [left; right] <;> rfl⟩
    let j := (ordC D e).symm ⟨c, hce⟩
    have hjc : (ordC D e j).1 = c := congrArg Subtype.val ((ordC D e).apply_symm_apply ⟨c, hce⟩)
    have hjs : sideOn e c = s := by
      unfold sideOn; dsimp only [e]; rcases s with ⟨sv, hsv⟩; interval_cases sv
      · simp
      · have hne : c.1.1 ≠ c.1.2 := fun h => by have := c.2.1; rw [h] at this; omega
        simp [hne]
    refine ⟨?_, ?_⟩
    · fin_cases k
      · exact ⟨0, le_rfl, zero_le_one, by change pos' (.diam c s 0) = segPoint _ _ 0; unfold segPoint; ext <;> (dsimp only; ring)⟩
      · exact ⟨1, zero_le_one, le_rfl, by change pos' (.diam c s 1) = segPoint _ _ 1; unfold segPoint; ext <;> (dsimp only; ring)⟩
    · show BelongsToSeg (.diamSeg e j) (.diam c s 0) (.diam c s 1)
      dsimp only [BelongsToSeg]; left; right; left; rw [hjc, hjs]; exact ⟨rfl, rfl⟩
  -- Helper: two `BelongsToSeg S1 x1 y1` and `BelongsToSeg S2 x2 y2` with `S1 ≠ S2` meet ONLY at a shared `.orig v`!
  have hseg_vs_seg : ∀ (S1 S2 : BaseSeg D) (x1 y1 x2 y2 : PlanVert V (Crossing D)) (p : ℝ × ℝ),
      S1 ≠ S2 → BelongsToSeg S1 x1 y1 → BelongsToSeg S2 x2 y2 →
      p ∈ ClosedSeg (pos' x1) (pos' y1) → p ∈ ClosedSeg (pos' x2) (pos' y2) →
      ∃ v : V, p = D.pos v ∧ (x1 = .orig v ∨ y1 = .orig v) ∧ (x2 = .orig v ∨ y2 = .orig v) := by
    intro S1 S2 x1 y1 x2 y2 p hne hB1 hB2 hp1 hp2
    obtain ⟨ξ1, η1, hξ10, hξ1L, hη1δ, hη10, hη1L, hp1f, hd1⟩ := hseg_frame S1 x1 y1 hB1 p hp1
    obtain ⟨ξ2, η2, hξ20, hξ2L, hη2δ, hη20, hη2L, hp2f, hd2⟩ := hseg_frame S2 x2 y2 hB2 p hp2
    have hL1 : 0 < baseLen S1 := lt_trans (by linarith) (hbaseLen_gt S1)
    have hL2 : 0 < baseLen S2 := lt_trans (by linarith) (hbaseLen_gt S2)
    have hq1_mem : segPoint (baseA S1) (baseB S1) (ξ1 / baseLen S1) ∈ ClosedSeg (baseA S1) (baseB S1) :=
      ⟨ξ1 / baseLen S1, by positivity, (div_le_one hL1).2 hξ1L, rfl⟩
    have hq2_mem : segPoint (baseA S2) (baseB S2) (ξ2 / baseLen S2) ∈ ClosedSeg (baseA S2) (baseB S2) :=
      ⟨ξ2 / baseLen S2, by positivity, (div_le_one hL2).2 hξ2L, rfl⟩
    by_cases hdisj : Disjoint (ClosedSeg (baseA S1) (baseB S1)) (ClosedSeg (baseA S2) (baseB S2))
    · exfalso
      have hgt := hδ_disj S1 S2 hdisj _ hq1_mem _ hq2_mem
      have htri := sqrt_distSq_triangle (segPoint (baseA S1) (baseB S1) (ξ1 / baseLen S1)) p
        (segPoint (baseA S2) (baseB S2) (ξ2 / baseLen S2))
      have hs1 : Real.sqrt (distSq (segPoint (baseA S1) (baseB S1) (ξ1 / baseLen S1)) p) ≤ δ := by
        rw [show distSq (segPoint (baseA S1) (baseB S1) (ξ1 / baseLen S1)) p =
            distSq p (segPoint (baseA S1) (baseB S1) (ξ1 / baseLen S1)) by unfold distSq; ring]
        calc _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hd1
          _ = δ := Real.sqrt_sq hδ_pos.le
      have hs2 : Real.sqrt (distSq p (segPoint (baseA S2) (baseB S2) (ξ2 / baseLen S2))) ≤ δ := by
        calc _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hd2
          _ = δ := Real.sqrt_sq hδ_pos.le
      linarith
    · -- Base segments intersect → they share a unique original vertex `v` (`segEdge S1 ≠ segEdge S2`)!
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨q0, hq01, hq02⟩ := hdisj
      obtain ⟨v, hqv, hv1, hv2⟩ := hbase_inter S1 S2 hne q0 hq01 hq02
      have he_ne : segEdge S1 ≠ segEdge S2 := by
        intro heq
        -- Same edge cannot have overlapping base segments!
        have h1 : q0 ∈ ClosedSeg (baseA S1) (baseB S1) := hq01
        have h2 : q0 ∈ ClosedSeg (baseA S2) (baseB S2) := hq02
        -- Wait: `hbase_inter` already derived `False` when `segEdge S1 = segEdge S2`, let's note `segT0/segT1`!
        rcases hv1 with ⟨ht01, hv1'⟩ | ⟨ht11, hv1'⟩ <;> rcases hv2 with ⟨ht02, hv2'⟩ | ⟨ht12, hv2'⟩
        · -- Both have `segT0 = 0` on the SAME edge → both are `uncrossed` or `diamSeg e 0` → `S1 = S2`!
          cases S1 with
          | uncrossed e1 hm1 => cases S2 with
            | uncrossed e2 hm2 => dsimp [segEdge] at heq; subst heq; exact hne rfl
            | diamSeg e2 j2 => dsimp [segEdge] at heq; subst heq; have := j2.isLt; omega
            | finalSeg e2 hm2 => dsimp [segEdge] at heq; subst heq; omega
          | diamSeg e1 j1 => cases S2 with
            | uncrossed e2 hm2 => dsimp [segEdge] at heq; subst heq; have := j1.isLt; omega
            | diamSeg e2 j2 =>
              dsimp [segEdge] at heq; subst heq
              have hj10 : j1.val = 0 := by
                by_contra h0; dsimp [segT0] at ht01; simp only [h0, ↓reduceIte] at ht01
                have := (paramOn_spec D e1 (ordC D e1 ⟨j1.val - 1, by omega⟩).2).1
                have : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
              have hj20 : j2.val = 0 := by
                by_contra h0; dsimp [segT0] at ht02; simp only [h0, ↓reduceIte] at ht02
                have := (paramOn_spec D e1 (ordC D e1 ⟨j2.val - 1, by omega⟩).2).1
                have : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
              exact hne (by congr 1; exact Fin.ext (hj10.trans hj20.symm))
            | finalSeg e2 hm2 =>
              dsimp [segEdge] at heq; subst heq; dsimp [segT0] at ht02
              have := (paramOn_spec D e1 (ordC D e1 ⟨(edgeCrossings D e1).card - 1, by omega⟩).2).1
              have : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
          | finalSeg e1 hm1 =>
            dsimp [segT0] at ht01
            have := (paramOn_spec D e1 (ordC D e1 ⟨(edgeCrossings D e1).card - 1, by omega⟩).2).1
            have : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
        · rw [heq] at hv1'; exact G.ne_of_adj (segEdge S2).2.1 (hv1'.trans hv2'.symm)
        · rw [heq] at hv1'; exact G.ne_of_adj (segEdge S2).2.1 (hv2'.trans hv1'.symm)
        · cases S1 with
          | uncrossed e1 hm1 => cases S2 with
            | uncrossed e2 hm2 => dsimp [segEdge] at heq; subst heq; exact hne rfl
            | diamSeg e2 j2 => dsimp [segEdge] at heq; subst heq; have := j2.isLt; omega
            | finalSeg e2 hm2 => dsimp [segEdge] at heq; subst heq; omega
          | diamSeg e1 j1 =>
            dsimp [segT1] at ht11
            have := (paramOn_spec D e1 (ordC D e1 j1).2).2.1
            have : 0 < ε / eLen e1 := div_pos hε_pos (heLen_pos e1); linarith
          | finalSeg e1 hm1 => cases S2 with
            | uncrossed e2 hm2 => dsimp [segEdge] at heq; subst heq; omega
            | diamSeg e2 j2 =>
              dsimp [segT1] at ht12
              have := (paramOn_spec D e2 (ordC D e2 j2).2).2.1
              have : 0 < ε / eLen e2 := div_pos hε_pos (heLen_pos e2); linarith
            | finalSeg e2 hm2 => dsimp [segEdge] at heq; subst heq; exact hne rfl
      -- Now apply `cone_disjoint_of_dot_lt` at `D.pos v`!
      have hv1_or : v = (segEdge S1).1.1 ∨ v = (segEdge S1).1.2 := by rcases hv1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h.symm
      have hv2_or : v = (segEdge S2).1.1 ∨ v = (segEdge S2).1.2 := by rcases hv2 with ⟨_, h⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h.symm
      set α := 2 * δ / min (baseLen S1) (baseLen S2)
      have hα_lt := hδ_cone S1 S2 v he_ne hv1_or hv2_or
      -- Express `p - D.pos v` in the `(outDir (segEdge S_i) v)` frame for `i = 1, 2`!
      have hframe_v : ∀ (S : BaseSeg D) (ξ η : ℝ),
          0 ≤ ξ → ξ ≤ baseLen S → |η| ≤ (2 * δ / baseLen S) * ξ → |η| ≤ (2 * δ / baseLen S) * (baseLen S - ξ) →
          ((segT0 S = 0 ∧ (segEdge S).1.1 = v) ∨ (segT1 S = 1 ∧ (segEdge S).1.2 = v)) →
          p = ((baseA S).1 + ξ * (eDir (segEdge S)).1 - η * (eDir (segEdge S)).2,
               (baseA S).2 + ξ * (eDir (segEdge S)).2 + η * (eDir (segEdge S)).1) →
          ∃ ξ' η' : ℝ, 0 ≤ ξ' ∧ |η'| ≤ (2 * δ / baseLen S) * ξ' ∧
            (p.1 - (D.pos v).1, p.2 - (D.pos v).2) =
              (ξ' * (outDir (segEdge S) v).1 - η' * (outDir (segEdge S) v).2,
               ξ' * (outDir (segEdge S) v).2 + η' * (outDir (segEdge S) v).1) := by
        intro S ξ η hξ0 hξL hη0 hηL hv hpf
        rcases hv with ⟨ht0, hev⟩ | ⟨ht1, hev⟩
        · have hA_v : baseA S = D.pos v := by unfold baseA; rw [ht0, hev]; unfold segPoint; ext <;> ring
          refine ⟨ξ, η, hξ0, hη0, ?_⟩
          rw [hpf, hA_v]; unfold outDir; simp only [hev, ↓reduceIte]; ext <;> (dsimp only; ring)
        · have hB_v : baseB S = D.pos v := by unfold baseB; rw [ht1, hev]; unfold segPoint; ext <;> ring
          have hne_v : (segEdge S).1.1 ≠ v := by rw [← hev]; exact G.ne_of_adj (segEdge S).2.1
          refine ⟨baseLen S - ξ, -η, by linarith, by rwa [abs_neg], ?_⟩
          have hBA := hbaseB_eq S
          rw [hB_v] at hBA
          rw [hpf]; unfold outDir; simp only [hne_v, ↓reduceIte]
          have hx := congrArg Prod.fst hBA; have hy := congrArg Prod.snd hBA
          dsimp only at hx hy; ext <;> (dsimp only; linarith)
      obtain ⟨ξ1', η1', hξ1'0, hη1'a, hfv1⟩ := hframe_v S1 ξ1 η1 hξ10 hξ1L hη10 hη1L hv1 hp1f
      obtain ⟨ξ2', η2', hξ2'0, hη2'a, hfv2⟩ := hframe_v S2 ξ2 η2 hξ20 hξ2L hη20 hη2L hv2 hp2f
      have hα1 : |η1'| ≤ α * ξ1' := by
        have hmin_pos : 0 < min (baseLen S1) (baseLen S2) := lt_min hL1 hL2
        have hdiv : 2 * δ / baseLen S1 ≤ α := div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left _ _)
        exact hη1'a.trans (mul_le_mul_of_nonneg_right hdiv hξ1'0)
      have hα2 : |η2'| ≤ α * ξ2' := by
        have hmin_pos : 0 < min (baseLen S1) (baseLen S2) := lt_min hL1 hL2
        have hdiv : 2 * δ / baseLen S2 ≤ α := div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right _ _)
        exact hη2'a.trans (mul_le_mul_of_nonneg_right hdiv hξ2'0)
      obtain ⟨hξ1z, hη1z, _, _⟩ := cone_disjoint_of_dot_lt (houtDir_unit (segEdge S1) v)
        (houtDir_unit (segEdge S2) v) (by positivity) hα_lt hξ1'0 hξ2'0 hα1 hα2 (hfv1.symm.trans hfv2)
      have hp_v : p = D.pos v := by
        rw [hξ1z, hη1z] at hfv1
        have hx := congrArg Prod.fst hfv1; have hy := congrArg Prod.snd hfv1
        dsimp only at hx hy; exact Prod.ext (by linarith) (by linarith)
      -- Finally deduce `x_i = .orig v ∨ y_i = .orig v` for `i = 1, 2`!
      have hend_orig : ∀ (S : BaseSeg D) (x y : PlanVert V (Crossing D)),
          BelongsToSeg S x y → D.pos v ∈ ClosedSeg (pos' x) (pos' y) →
          ((segT0 S = 0 ∧ (segEdge S).1.1 = v) ∨ (segT1 S = 1 ∧ (segEdge S).1.2 = v)) →
          x = .orig v ∨ y = .orig v := by
        intro S x y hB hmem hv
        have hL : 0 < baseLen S := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S)
        cases S with
        | uncrossed e hm =>
          rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact Or.inl rfl | exact Or.inr rfl
        | finalSeg e hm =>
          rcases hv with ⟨ht0, _⟩ | ⟨_, rfl⟩
          · exfalso; dsimp [segT0] at ht0
            have := (paramOn_spec D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2).1
            have : 0 < ε / eLen e := div_pos hε_pos (heLen_pos e); linarith
          · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl
        | diamSeg e j =>
          rcases hv with ⟨ht0, rfl⟩ | ⟨ht1, _⟩
          · have hj0 : j.val = 0 := by
              by_contra h0; dsimp [segT0] at ht0; simp only [h0, ↓reduceIte] at ht0
              have := (paramOn_spec D e (ordC D e ⟨j.val - 1, by omega⟩).2).1
              have : 0 < ε / eLen e := div_pos hε_pos (heLen_pos e); linarith
            have hstart_eq : segStart D e j = .orig e.1.1 := by unfold segStart; rw [dite_eq_left hj0]
            have hA_v : baseA (.diamSeg e j) = D.pos e.1.1 := by
              rw [← hsegStart_pos e j, hstart_eq]
            have hloc := diamond_local_embed (A := baseA (.diamSeg e j)) (heDir_unit e) hL hδ_pos
            have hd0 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) =
                ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 + δ * (-(eDir e).2),
                 (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 + δ * (eDir e).1) := by
              dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
            have hd1 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1) =
                ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 - δ * (-(eDir e).2),
                 (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 - δ * (eDir e).1) := by
              dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
            have hB_eq := hbaseB_eq (.diamSeg e j)
            have hE_eq := hsegEnd_pos e j
            rcases hB with (⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | (⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
            · exact Or.inl hstart_eq
            · exfalso; exact hloc.2.1 2 3 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, hA_v]; exact hmem)
            · exfalso; exact hloc.2.1 2 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hB_eq, ← hE_eq, hA_v]; exact hmem)
            · exfalso; exact hloc.2.1 3 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd1, ← hB_eq, ← hE_eq, hA_v]; exact hmem)
            · exact Or.inr hstart_eq
            · exfalso; exact hloc.2.1 2 3 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, hA_v]; exact ClosedSeg_symm hmem)
            · exfalso; exact hloc.2.1 2 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hB_eq, ← hE_eq, hA_v]; exact ClosedSeg_symm hmem)
            · exfalso; exact hloc.2.1 3 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd1, ← hB_eq, ← hE_eq, hA_v]; exact ClosedSeg_symm hmem)
          · exfalso; dsimp [segT1] at ht1
            have := (paramOn_spec D e (ordC D e j).2).2.1
            have : 0 < ε / eLen e := div_pos hε_pos (heLen_pos e); linarith
      exact ⟨v, hp_v, hend_orig S1 x1 y1 hB1 (hp_v ▸ hp1) hv1, hend_orig S2 x2 y2 hB2 (hp_v ▸ hp2) hv2⟩
  -- Helper: any `X_25` point/segment at crossing `c` stays inside `B̄(crossPt D c, ε)`.
  have hx25_seg_ball : ∀ (c : Crossing D) (u w : Fin 25) (p : ℝ × ℝ),
      p ∈ ClosedSeg (pos' (.x25 c u)) (pos' (.x25 c w)) →
      Real.sqrt (distSq (crossPt D c) p) ≤ ε := by
    intro c u w p ⟨t, ht0, ht1, hp⟩
    rw [hp]; dsimp only [pos', x25Pos]
    rw [← affBox_segPoint]
    have hl1 := (x25Unit_seg_extremes u w ht0 ht1).1
    have hsq := distSq_affBox_le (q := crossPt D c) hε_pos.le (hw1_unit c) (hw2_unit c) hl1
    calc Real.sqrt (distSq (crossPt D c) _) ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε := Real.sqrt_sq hε_pos.le
  -- Now prove `IsStraightLineEmbedding (planarizeGraph D) pos'`!
  -- First prove injectivity of `pos'`.
  have hpos'_inj : Function.Injective pos' := by
    intro x y hxy
    have hdiam_vs_orig : ∀ c s k v, pos' (.diam c s k) ≠ pos' (.orig v) := by
      intro c s k v hEq
      have ⟨hmem, hB⟩ := hdiam_pt_in_seg c s k
      obtain ⟨ξ, η, hξ0, hξL, hηδ, _, _, hpf, hd⟩ := hseg_frame (diamSegOf c s) _ _ hB (pos' (.diam c s k)) hmem
      have hL : 0 < baseLen (diamSegOf c s) := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt (diamSegOf c s))
      by_cases hv : D.pos v ∈ ClosedSeg (baseA (diamSegOf c s)) (baseB (diamSegOf c s))
      · -- `D.pos v` lies on the base segment (zero normal component), whereas `.diam c s k` has `|η| = δ > 0`!
        obtain ⟨t, _, hvt⟩ := hbase_sub (diamSegOf c s) _ hv
        have hloc := diamond_local_embed (A := baseA (diamSegOf c s)) (heDir_unit (segEdge (diamSegOf c s))) hL hδ_pos
        -- `D.pos v` has `distSq` to `ClosedSeg` = 0, while `.diam c s k` has normal offset `±δ ≠ 0`!
        have hq : pos' (.diam c s k) = ((baseA (diamSegOf c s)).1 + (baseLen (diamSegOf c s) / 2) * (eDir (segEdge (diamSegOf c s))).1 + (if k = 0 then δ else -δ) * (-(eDir (segEdge (diamSegOf c s))).2),
            (baseA (diamSegOf c s)).2 + (baseLen (diamSegOf c s) / 2) * (eDir (segEdge (diamSegOf c s))).2 + (if k = 0 then δ else -δ) * (eDir (segEdge (diamSegOf c s))).1) := by
          dsimp only [pos']; split_ifs
          · rfl
          · ext <;> (dsimp only; ring)
        have hv_on : D.pos v = ((baseA (diamSegOf c s)).1 + ((t - segT0 (diamSegOf c s)) * eLen (segEdge (diamSegOf c s))) * (eDir (segEdge (diamSegOf c s))).1,
            (baseA (diamSegOf c s)).2 + ((t - segT0 (diamSegOf c s)) * eLen (segEdge (diamSegOf c s))) * (eDir (segEdge (diamSegOf c s))).2) := by
          rw [hvt]; unfold baseA; rw [hseg_dir, hseg_dir]; ext <;> (dsimp only; ring)
        dsimp only [pos'] at hEq
        have hx := congrArg Prod.fst (hq.symm.trans (hEq.trans hv_on))
        have hy := congrArg Prod.snd (hq.symm.trans (hEq.trans hv_on))
        dsimp only at hx hy
        have h0 : (if k = 0 then δ else -δ) * ((eDir (segEdge (diamSegOf c s))).1 ^ 2 + (eDir (segEdge (diamSegOf c s))).2 ^ 2) = 0 := by
          linear_combination -(eDir (segEdge (diamSegOf c s))).2 * hx + (eDir (segEdge (diamSegOf c s))).1 * hy
        rw [heDir_unit, mul_one] at h0
        split_ifs at h0 <;> linarith
      · have hgt := hδ_vert (diamSegOf c s) v hv (segPoint (baseA (diamSegOf c s)) (baseB (diamSegOf c s)) (ξ / baseLen (diamSegOf c s)))
          ⟨ξ / baseLen (diamSegOf c s), by positivity, (div_le_one hL).2 hξL, rfl⟩
        have hle : Real.sqrt (distSq (D.pos v) (segPoint (baseA (diamSegOf c s)) (baseB (diamSegOf c s)) (ξ / baseLen (diamSegOf c s)))) ≤ δ := by
          rw [show D.pos v = pos' (.diam c s k) from hEq.symm]
          calc _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hd
            _ = δ := Real.sqrt_sq hδ_pos.le
        linarith
    have hdiam_vs_x25 : ∀ c1 s k c2 u, pos' (.diam c1 s k) ≠ pos' (.x25 c2 u) := by
      intro c1 s k c2 u hEq
      have ⟨hmem, hB⟩ := hdiam_pt_in_seg c1 s k
      have hp2 : pos' (.diam c1 s k) ∈ ClosedSeg (pos' (.x25 c2 u)) (pos' (.x25 c2 u)) :=
        ⟨0, le_rfl, zero_le_one, by rw [hEq]; unfold segPoint; ext <;> (dsimp only; ring)⟩
      by_cases hinc : isStartCross (diamSegOf c1 s) c2 ∨ isEndCross (diamSegOf c1 s) c2
      · obtain ⟨port, _, hxy, _⟩ := hseg_vs_inc_x25 (diamSegOf c1 s) c2 _ _ u u _ hB hinc hmem hp2
        rcases hxy with h | h <;> cases h
      · push Not at hinc
        obtain ⟨ξ, _, hξ0, hξL, _, _, _, _, hd⟩ := hseg_frame (diamSegOf c1 s) _ _ hB _ hmem
        have hL : 0 < baseLen (diamSegOf c1 s) := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt (diamSegOf c1 s))
        have hgt := hnoninc_cross_dist (diamSegOf c1 s) c2 hinc.1 hinc.2 _
          ⟨ξ / baseLen (diamSegOf c1 s), by positivity, (div_le_one hL).2 hξL, rfl⟩
        have htri := sqrt_distSq_triangle (crossPt D c2) (pos' (.diam c1 s k))
          (segPoint (baseA (diamSegOf c1 s)) (baseB (diamSegOf c1 s)) (ξ / baseLen (diamSegOf c1 s)))
        have hb1 := hx25_seg_ball c2 u u _ hp2
        have hb2 : Real.sqrt (distSq (pos' (.diam c1 s k))
            (segPoint (baseA (diamSegOf c1 s)) (baseB (diamSegOf c1 s)) (ξ / baseLen (diamSegOf c1 s)))) ≤ δ :=
          (Real.sqrt_le_sqrt hd).trans (by rw [Real.sqrt_sq hδ_pos.le])
        linarith
    cases x with
    | orig u =>
      cases y with
      | orig v => exact congrArg PlanVert.orig (D.inj hxy)
      | x25 c w =>
        exfalso
        have h1 := hε_cv c u
        have h2 := hx25_seg_ball c w w (pos' (.orig u)) ⟨0, le_rfl, zero_le_one, by rw [hxy]; unfold segPoint; ext <;> (dsimp only; ring)⟩
        dsimp only [pos'] at h2; linarith
      | diam c s k => exact False.elim (hdiam_vs_orig c s k u hxy.symm)
    | x25 c1 u1 =>
      cases y with
      | orig v =>
        exfalso
        have h1 := hε_cv c1 v
        have h2 := hx25_seg_ball c1 u1 u1 (pos' (.orig v)) ⟨0, le_rfl, zero_le_one, by rw [← hxy]; unfold segPoint; ext <;> (dsimp only; ring)⟩
        dsimp only [pos'] at h2; linarith
      | x25 c2 u2 =>
        by_cases hc : c1 = c2
        · subst hc
          have h := (affBox_x25_embed hε_pos.ne' (hw_det c1)).1 hxy
          exact congrArg (PlanVert.x25 c1) h
        · exfalso
          have h1 := hε_cc c1 c2 hc
          have h2 := hx25_seg_ball c1 u1 u1 (pos' (.x25 c1 u1)) ⟨0, le_rfl, zero_le_one, by unfold segPoint; ext <;> (dsimp only; ring)⟩
          have h3 := hx25_seg_ball c2 u2 u2 (pos' (.x25 c1 u1)) ⟨0, le_rfl, zero_le_one, by rw [hxy]; unfold segPoint; ext <;> (dsimp only; ring)⟩
          have htri := sqrt_distSq_triangle (crossPt D c1) (pos' (.x25 c1 u1)) (crossPt D c2)
          rw [show distSq (pos' (.x25 c1 u1)) (crossPt D c2) = distSq (crossPt D c2) (pos' (.x25 c1 u1)) by unfold distSq; ring] at htri
          linarith
      | diam c2 s2 k2 => exact False.elim (hdiam_vs_x25 c2 s2 k2 c1 u1 hxy.symm)
    | diam c1 s1 k1 =>
      cases y with
      | orig v => exact False.elim (hdiam_vs_orig c1 s1 k1 v hxy)
      | x25 c2 u2 => exact False.elim (hdiam_vs_x25 c1 s1 k1 c2 u2 hxy)
      | diam c2 s2 k2 =>
        by_cases hS : diamSegOf c1 s1 = diamSegOf c2 s2
        · -- Same diamond `S`: `c1 = c2, s1 = s2`, and `k1 = k2` by `diamond_local_embed`!
          have hcs : c1 = c2 ∧ s1 = s2 := by
            let e1 := if s1 = 0 then c1.1.1 else c1.1.2
            let e2 := if s2 = 0 then c2.1.1 else c2.1.2
            have he : e1 = e2 := by
              have := congrArg segEdge hS; exact this
            have hc1 : c1 ∈ edgeCrossings D e1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [e1]; split_ifs <;> [left; right] <;> rfl⟩
            have hc2 : c2 ∈ edgeCrossings D e2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [e2]; split_ifs <;> [left; right] <;> rfl⟩
            have hc_eq : c1 = c2 := by
              unfold diamSegOf at hS; dsimp only at hS
              have h1 := BaseSeg.diamSeg.inj hS
              -- Use `ordC_apply_symm_apply` cleanly by generalizing `e1 = e2`!
              have hgen : ∀ (a b : DirEdge G) (hab : a = b) (ha : c1 ∈ edgeCrossings D a) (hb : c2 ∈ edgeCrossings D b),
                  HEq ((ordC D a).symm ⟨c1, ha⟩) ((ordC D b).symm ⟨c2, hb⟩) → c1 = c2 := by
                intro a b hab ha hb hheq; subst hab
                exact congrArg Subtype.val ((ordC D a).symm.injective (eq_of_heq hheq))
              exact hgen e1 e2 he _ _ h1.2
            subst hc_eq
            refine ⟨rfl, ?_⟩
            by_contra hsne
            have hne12 : c1.1.1 ≠ c1.1.2 := fun h => by have := c1.2.1; rw [h] at this; omega
            rcases s1 with ⟨s1v, hs1⟩; rcases s2 with ⟨s2v, hs2⟩
            interval_cases s1v <;> interval_cases s2v
            · exact hsne rfl
            · exact hne12 he
            · exact hne12 he.symm
            · exact hsne rfl
          rcases hcs with ⟨rfl, rfl⟩
          by_cases hk : k1 = k2
          · subst hk; rfl
          · exfalso
            have hL : 0 < baseLen (diamSegOf c1 s1) := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt (diamSegOf c1 s1))
            have hloc := diamond_local_embed (A := baseA (diamSegOf c1 s1)) (heDir_unit (segEdge (diamSegOf c1 s1))) hL hδ_pos
            dsimp only [pos'] at hxy
            rcases k1 with ⟨k1v, hk1⟩; rcases k2 with ⟨k2v, hk2⟩
            interval_cases k1v <;> interval_cases k2v
            · exact hk rfl
            · exact absurd (hloc.1 (a₁ := 2) (a₂ := 3) hxy) (by decide)
            · exact absurd (hloc.1 (a₁ := 2) (a₂ := 3) hxy.symm) (by decide)
            · exact hk rfl
        · exfalso
          have ⟨hm1, hB1⟩ := hdiam_pt_in_seg c1 s1 k1
          have ⟨hm2, hB2⟩ := hdiam_pt_in_seg c2 s2 k2
          obtain ⟨v, _, h1, _⟩ := hseg_vs_seg _ _ _ _ _ _ (pos' (.diam c1 s1 k1)) hS hB1 hB2 hm1 (hxy ▸ hm2)
          rcases h1 with h | h <;> cases h
  -- Now prove no vertex on non-incident edge AND disjoint edges do not intersect!
  refine ⟨pos', hpos'_inj, ?_, ?_⟩
  · -- Condition 2: no vertex `w` on non-incident edge `(x, y)`!
    intro x y w hxy hwx hwy hmem
    rcases hedge_classify x y hxy with ⟨c, ux, uy, rfl, rfl, hadjX⟩ | ⟨S, hBS⟩
    · cases w with
      | orig v =>
        have h1 := hε_cv c v
        have h2 := hx25_seg_ball c ux uy (pos' (.orig v)) hmem
        dsimp only [pos'] at h2; linarith
      | x25 cw uw =>
        by_cases hceq : cw = c
        · rcases hceq with rfl
          exact (affBox_x25_embed hε_pos.ne' (hw_det cw)).2.1 ux uy uw hadjX
            (fun h => hwx (congrArg (PlanVert.x25 cw) h))
            (fun h => hwy (congrArg (PlanVert.x25 cw) h)) hmem
        · have h1 := hε_cc cw c hceq
          have h2 := hx25_seg_ball c ux uy (pos' (.x25 cw uw)) hmem
          have h3 := hx25_seg_ball cw uw uw (pos' (.x25 cw uw)) ⟨0, le_rfl, zero_le_one, by unfold segPoint; ext <;> (dsimp only; ring)⟩
          have htri := sqrt_distSq_triangle (crossPt D cw) (pos' (.x25 cw uw)) (crossPt D c)
          rw [show distSq (pos' (.x25 cw uw)) (crossPt D c) = distSq (crossPt D c) (pos' (.x25 cw uw)) by unfold distSq; ring] at htri
          linarith
      | diam cw sw kw =>
        have ⟨hdm, hBd⟩ := hdiam_pt_in_seg cw sw kw
        by_cases hinc : isStartCross (diamSegOf cw sw) c ∨ isEndCross (diamSegOf cw sw) c
        · obtain ⟨port, _, hd_or, _⟩ := hseg_vs_inc_x25 (diamSegOf cw sw) c _ _ ux uy _ hBd hinc hdm hmem
          rcases hd_or with h | h <;> cases h
        · push Not at hinc
          obtain ⟨ξ, _, hξ0, hξL, _, _, _, _, hd⟩ := hseg_frame (diamSegOf cw sw) _ _ hBd _ hdm
          have hL : 0 < baseLen (diamSegOf cw sw) := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt (diamSegOf cw sw))
          have hgt := hnoninc_cross_dist (diamSegOf cw sw) c hinc.1 hinc.2 _
            ⟨ξ / baseLen (diamSegOf cw sw), by positivity, (div_le_one hL).2 hξL, rfl⟩
          have htri := sqrt_distSq_triangle (crossPt D c) (pos' (.diam cw sw kw))
            (segPoint (baseA (diamSegOf cw sw)) (baseB (diamSegOf cw sw)) (ξ / baseLen (diamSegOf cw sw)))
          have hb1 := hx25_seg_ball c ux uy _ hmem
          have hb2 := (Real.sqrt_le_sqrt hd).trans (le_of_eq (Real.sqrt_sq hδ_pos.le))
          linarith
    · cases w with
      | orig v =>
        obtain ⟨ξ, _, hξ0, hξL, _, _, _, _, hd⟩ := hseg_frame S x y hBS (pos' (.orig v)) hmem
        have hL : 0 < baseLen S := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S)
        by_cases hv : D.pos v ∈ ClosedSeg (baseA S) (baseB S)
        · -- `D.pos v` lies on `ClosedSeg (baseA S) (baseB S)` → by `D.no_vert_on_edge`, `v` MUST be an endpoint of `segEdge S`!
          have hv_end : v = (segEdge S).1.1 ∨ v = (segEdge S).1.2 := by
            by_contra hnot; push Not at hnot
            exact D.no_vert_on_edge (segEdge S).2.1 hnot.1 hnot.2 (hbase_sub_edge S _ hv)
          obtain ⟨t, ⟨ht0, ht1⟩, hvt⟩ := hbase_sub S _ hv
          have hbv := hseg_t_bounds S
          have hside : (segT0 S = 0 ∧ (segEdge S).1.1 = v) ∨ (segT1 S = 1 ∧ (segEdge S).1.2 = v) := by
            rcases hv_end with rfl | rfl
            · left
              have h0 : distSq (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) 0)
                               (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) t) = 0 := by
                rw [← hvt]; unfold segPoint distSq; ring
              have hsq := hdist_on_edge (segEdge S) 0 t
              rw [h0, Real.sqrt_zero] at hsq
              have ht_z : t = 0 := by linarith [abs_eq_zero.1 ((mul_eq_zero.1 hsq.symm).resolve_right (heLen_pos _).ne')]
              exact ⟨by linarith, rfl⟩
            · right
              have h0 : distSq (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) 1)
                               (segPoint (D.pos (segEdge S).1.1) (D.pos (segEdge S).1.2) t) = 0 := by
                rw [← hvt]; unfold segPoint distSq; ring
              have hsq := hdist_on_edge (segEdge S) 1 t
              rw [h0, Real.sqrt_zero] at hsq
              have ht_1 : t = 1 := by linarith [abs_eq_zero.1 ((mul_eq_zero.1 hsq.symm).resolve_right (heLen_pos _).ne')]
              exact ⟨by linarith, rfl⟩
          -- Now `x = .orig v ∨ y = .orig v` (contradicting `hwx, hwy`)!
          cases S with
          | uncrossed e hm =>
            rcases hside with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | exact hwx rfl | exact hwy rfl
          | finalSeg e hm =>
            rcases hside with ⟨ht0', _⟩ | ⟨_, rfl⟩
            · dsimp [segT0] at ht0'
              have := (paramOn_spec D e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2).1
              have : 0 < ε / eLen e := div_pos hε_pos (heLen_pos e); linarith
            · rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hwx rfl | exact hwy rfl
          | diamSeg e j =>
            rcases hside with ⟨ht0', rfl⟩ | ⟨ht1', _⟩
            · have hj0 : j.val = 0 := by
                by_contra h0; dsimp [segT0] at ht0'; simp only [h0, ↓reduceIte] at ht0'
                have := (paramOn_spec D e (ordC D e ⟨j.val - 1, by omega⟩).2).1
                have : 0 < ε / eLen e := div_pos hε_pos (heLen_pos e); linarith
              have hstart_eq : segStart D e j = .orig e.1.1 := by unfold segStart; rw [dite_eq_left hj0]
              have hA_v : baseA (.diamSeg e j) = D.pos e.1.1 := by rw [← hsegStart_pos e j, hstart_eq]
              have hloc := diamond_local_embed (A := baseA (.diamSeg e j)) (heDir_unit e) hL hδ_pos
              have hd0 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) =
                  ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 + δ * (-(eDir e).2),
                   (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 + δ * (eDir e).1) := by
                dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
              have hd1 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1) =
                  ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 - δ * (-(eDir e).2),
                   (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 - δ * (eDir e).1) := by
                dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
              have hB_eq := hbaseB_eq (.diamSeg e j); have hE_eq := hsegEnd_pos e j
              rcases hBS with (⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | (⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
              · exact hwx hstart_eq.symm
              · exact hloc.2.1 2 3 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, hA_v]; exact hmem)
              · exact hloc.2.1 2 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hB_eq, ← hE_eq, hA_v]; exact hmem)
              · exact hloc.2.1 3 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd1, ← hB_eq, ← hE_eq, hA_v]; exact hmem)
              · exact hwy hstart_eq.symm
              · exact hloc.2.1 2 3 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, hA_v]; exact ClosedSeg_symm hmem)
              · exact hloc.2.1 2 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hB_eq, ← hE_eq, hA_v]; exact ClosedSeg_symm hmem)
              · exact hloc.2.1 3 1 0 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd1, ← hB_eq, ← hE_eq, hA_v]; exact ClosedSeg_symm hmem)
            · dsimp [segT1] at ht1'
              have := (paramOn_spec D e (ordC D e j).2).2.1
              have : 0 < ε / eLen e := div_pos hε_pos (heLen_pos e); linarith
        · have hgt := hδ_vert S v hv _ ⟨ξ / baseLen S, by positivity, (div_le_one hL).2 hξL, rfl⟩
          have hle := (Real.sqrt_le_sqrt hd).trans (le_of_eq (Real.sqrt_sq hδ_pos.le))
          linarith
      | x25 cw uw =>
        have hp2 : pos' (.x25 cw uw) ∈ ClosedSeg (pos' (.x25 cw uw)) (pos' (.x25 cw uw)) :=
          ⟨0, le_rfl, zero_le_one, by unfold segPoint; ext <;> (dsimp only; ring)⟩
        by_cases hinc : isStartCross S cw ∨ isEndCross S cw
        · obtain ⟨port, hp_eq, hxy_or, huw_or⟩ := hseg_vs_inc_x25 S cw x y uw uw _ hBS hinc hmem hp2
          have huw_eq : uw = port := by rcases huw_or with h | h <;> exact h
          subst huw_eq
          rcases hxy_or with h | h <;> [exact hwx h.symm; exact hwy h.symm]
        · push Not at hinc
          obtain ⟨ξ, _, hξ0, hξL, _, _, _, _, hd⟩ := hseg_frame S x y hBS _ hmem
          have hL : 0 < baseLen S := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S)
          have hgt := hnoninc_cross_dist S cw hinc.1 hinc.2 _ ⟨ξ / baseLen S, by positivity, (div_le_one hL).2 hξL, rfl⟩
          have htri := sqrt_distSq_triangle (crossPt D cw) (pos' (.x25 cw uw)) (segPoint (baseA S) (baseB S) (ξ / baseLen S))
          have hb1 := hx25_seg_ball cw uw uw _ hp2
          have hb2 := (Real.sqrt_le_sqrt hd).trans (le_of_eq (Real.sqrt_sq hδ_pos.le))
          linarith
      | diam cw sw kw =>
        by_cases hSeq : S = diamSegOf cw sw
        · subst hSeq
          -- Same diamond: use `diamond_local_embed`!
          have hL : 0 < baseLen (diamSegOf cw sw) := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt (diamSegOf cw sw))
          have hloc := diamond_local_embed (A := baseA (diamSegOf cw sw)) (heDir_unit (segEdge (diamSegOf cw sw))) hL hδ_pos
          let e := if sw = 0 then cw.1.1 else cw.1.2
          have hce : cw ∈ edgeCrossings D e := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [e]; split_ifs <;> [left; right] <;> rfl⟩
          let j := (ordC D e).symm ⟨cw, hce⟩
          have hjc : (ordC D e j).1 = cw := congrArg Subtype.val ((ordC D e).apply_symm_apply ⟨cw, hce⟩)
          have hjs : sideOn e cw = sw := by
            unfold sideOn; dsimp only [e]; rcases sw with ⟨sv, hsv⟩; interval_cases sv
            · simp
            · have hne : cw.1.1 ≠ cw.1.2 := fun h => by have := cw.2.1; rw [h] at this; omega
              simp [hne]
          have hS_eq : diamSegOf cw sw = .diamSeg e j := rfl
          have hd0 : pos' (.diam cw sw 0) =
              ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 + δ * (-(eDir e).2),
               (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 + δ * (eDir e).1) := rfl
          have hd1 : pos' (.diam cw sw 1) =
              ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 - δ * (-(eDir e).2),
               (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 - δ * (eDir e).1) := rfl
          have hA_eq := hsegStart_pos e j; have hE_eq := hsegEnd_pos e j; have hB_eq := hbaseB_eq (.diamSeg e j)
          rw [hS_eq] at hBS
          dsimp only [BelongsToSeg] at hBS; rw [hjc, hjs] at hBS
          rcases kw with ⟨kv, hkv⟩; interval_cases kv
          · rcases hBS with (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
            · exact hwy rfl
            · exact hloc.2.1 0 3 2 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hA_eq]; exact hmem)
            · exact hwx rfl
            · exact hwx rfl
            · exact hloc.2.1 3 1 2 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hB_eq, ← hE_eq]; exact hmem)
            · exact hwx rfl
            · exact hloc.2.1 0 3 2 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hA_eq]; exact ClosedSeg_symm hmem)
            · exact hwy rfl
            · exact hwy rfl
            · exact hloc.2.1 3 1 2 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hB_eq, ← hE_eq]; exact ClosedSeg_symm hmem)
          · rcases hBS with (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
            · exact hloc.2.1 0 2 3 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hA_eq]; exact hmem)
            · exact hwy rfl
            · exact hwy rfl
            · exact hloc.2.1 2 1 3 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hB_eq, ← hE_eq]; exact hmem)
            · exact hwx rfl
            · exact hloc.2.1 0 2 3 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hA_eq]; exact ClosedSeg_symm hmem)
            · exact hwx rfl
            · exact hwx rfl
            · exact hloc.2.1 2 1 3 (by simp) (by decide) (by decide) (by dsimp only; rw [← hd0, ← hd1, ← hB_eq, ← hE_eq]; exact ClosedSeg_symm hmem)
            · exact hwy rfl
        · have ⟨hdm, hBd⟩ := hdiam_pt_in_seg cw sw kw
          obtain ⟨v, _, _, hd_or⟩ := hseg_vs_seg S (diamSegOf cw sw) x y _ _ _ hSeq hBS hBd hmem hdm
          rcases hd_or with h | h <;> cases h
  · -- Condition 3: disjoint edges `(x, y)` and `(z, w)` have disjoint closed segments!
    intro x y z w hxy hzw hxz hxw hyz hyw
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases hedge_classify x y hxy with ⟨c1, ux, uy, rfl, rfl, hadj1⟩ | ⟨S1, hB1⟩
    · rcases hedge_classify z w hzw with ⟨c2, uz, uw, rfl, rfl, hadj2⟩ | ⟨S2, hB2⟩
      · by_cases hceq : c1 = c2
        · subst hceq
          exact Set.disjoint_left.1 ((affBox_x25_embed hε_pos.ne' (hw_det c1)).2.2 ux uy uz uw hadj1 hadj2
            (fun h => hxz (congrArg (PlanVert.x25 c1) h)) (fun h => hxw (congrArg (PlanVert.x25 c1) h))
            (fun h => hyz (congrArg (PlanVert.x25 c1) h)) (fun h => hyw (congrArg (PlanVert.x25 c1) h))) hp1 hp2
        · have h1 := hε_cc c1 c2 hceq
          have h2 := hx25_seg_ball c1 ux uy p hp1
          have h3 := hx25_seg_ball c2 uz uw p hp2
          have htri := sqrt_distSq_triangle (crossPt D c1) p (crossPt D c2)
          rw [show distSq p (crossPt D c2) = distSq (crossPt D c2) p by unfold distSq; ring] at htri
          linarith
      · by_cases hinc : isStartCross S2 c1 ∨ isEndCross S2 c1
        · obtain ⟨port, _, hzw_or, hxy_or⟩ := hseg_vs_inc_x25 S2 c1 z w ux uy p hB2 hinc hp2 hp1
          rcases hxy_or with rfl | rfl <;> rcases hzw_or with rfl | rfl <;> first | exact hxz rfl | exact hxw rfl | exact hyz rfl | exact hyw rfl
        · push Not at hinc
          obtain ⟨ξ, _, hξ0, hξL, _, _, _, _, hd⟩ := hseg_frame S2 z w hB2 p hp2
          have hL : 0 < baseLen S2 := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S2)
          have hgt := hnoninc_cross_dist S2 c1 hinc.1 hinc.2 _ ⟨ξ / baseLen S2, by positivity, (div_le_one hL).2 hξL, rfl⟩
          have htri := sqrt_distSq_triangle (crossPt D c1) p (segPoint (baseA S2) (baseB S2) (ξ / baseLen S2))
          have hb1 := hx25_seg_ball c1 ux uy p hp1
          have hb2 := (Real.sqrt_le_sqrt hd).trans (le_of_eq (Real.sqrt_sq hδ_pos.le))
          linarith
    · rcases hedge_classify z w hzw with ⟨c2, uz, uw, rfl, rfl, hadj2⟩ | ⟨S2, hB2⟩
      · by_cases hinc : isStartCross S1 c2 ∨ isEndCross S1 c2
        · obtain ⟨port, _, hxy_or, hzw_or⟩ := hseg_vs_inc_x25 S1 c2 x y uz uw p hB1 hinc hp1 hp2
          rcases hxy_or with rfl | rfl <;> rcases hzw_or with rfl | rfl <;> first | exact hxz rfl | exact hxw rfl | exact hyz rfl | exact hyw rfl
        · push Not at hinc
          obtain ⟨ξ, _, hξ0, hξL, _, _, _, _, hd⟩ := hseg_frame S1 x y hB1 p hp1
          have hL : 0 < baseLen S1 := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt S1)
          have hgt := hnoninc_cross_dist S1 c2 hinc.1 hinc.2 _ ⟨ξ / baseLen S1, by positivity, (div_le_one hL).2 hξL, rfl⟩
          have htri := sqrt_distSq_triangle (crossPt D c2) p (segPoint (baseA S1) (baseB S1) (ξ / baseLen S1))
          have hb1 := hx25_seg_ball c2 uz uw p hp2
          have hb2 := (Real.sqrt_le_sqrt hd).trans (le_of_eq (Real.sqrt_sq hδ_pos.le))
          linarith
      · by_cases hSeq : S1 = S2
        · subst hSeq
          cases S1 with
          | uncrossed e hm =>
            rcases hB1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | exact hxz rfl | exact hxw rfl
          | finalSeg e hm =>
            rcases hB1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | exact hxz rfl | exact hxw rfl
          | diamSeg e j =>
            -- Same 4-vertex diamond: disjoint edges `(A, d0)` vs `(d1, B)` etc. are disjoint by `diamond_local_embed`!
            have hL : 0 < baseLen (.diamSeg e j) := lt_trans (mul_pos two_pos hε_pos) (hbaseLen_gt (.diamSeg e j))
            have hloc := diamond_local_embed (A := baseA (.diamSeg e j)) (heDir_unit e) hL hδ_pos
            have hd0 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) =
                ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 + δ * (-(eDir e).2),
                 (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 + δ * (eDir e).1) := by
              dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
            have hd1 : pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1) =
                ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 - δ * (-(eDir e).2),
                 (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 - δ * (eDir e).1) := by
              dsimp only [pos']; rw [hdiamSegOf_eq]; rfl
            have hA_eq := hsegStart_pos e j; have hE_eq := hsegEnd_pos e j; have hB_eq := hbaseB_eq (.diamSeg e j)
            -- Normalize both edges to the 5 oriented diamond edges `{0-2, 0-3, 2-3, 2-1, 3-1}`!
            let idxOf (a b : PlanVert V (Crossing D)) (h : BelongsToSeg (.diamSeg e j) a b) :
                ∃ i k : Fin 4, i ≠ k ∧ ((i = 0 ∧ (k = 2 ∨ k = 3)) ∨ (k = 0 ∧ (i = 2 ∨ i = 3)) ∨
                  (i = 1 ∧ (k = 2 ∨ k = 3)) ∨ (k = 1 ∧ (i = 2 ∨ i = 3)) ∨ (i = 2 ∧ k = 3) ∨ (i = 3 ∧ k = 2)) ∧
                  (ClosedSeg (pos' a) (pos' b) = ClosedSeg
                    (match i with
                      | ⟨0, _⟩ => baseA (.diamSeg e j)
                      | ⟨1, _⟩ => baseB (.diamSeg e j)
                      | ⟨2, _⟩ => pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0)
                      | ⟨3, _⟩ => pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1))
                    (match k with
                      | ⟨0, _⟩ => baseA (.diamSeg e j)
                      | ⟨1, _⟩ => baseB (.diamSeg e j)
                      | ⟨2, _⟩ => pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0)
                      | ⟨3, _⟩ => pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1))) ∧
                  ((i = 0 → a = segStart D e j ∨ b = segStart D e j) ∧
                   (i = 1 → a = segEnd D e j ∨ b = segEnd D e j) ∧
                   (i = 2 → a = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0 ∨ b = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) ∧
                   (i = 3 → a = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1 ∨ b = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1)) ∧
                  ((k = 0 → a = segStart D e j ∨ b = segStart D e j) ∧
                   (k = 1 → a = segEnd D e j ∨ b = segEnd D e j) ∧
                   (k = 2 → a = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0 ∨ b = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) ∧
                   (k = 3 → a = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1 ∨ b = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1)) := by
              rcases h with (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
              · exact ⟨0, 2, by decide, by simp, by simp [hA_eq], by simp, by simp⟩
              · exact ⟨0, 3, by decide, by simp, by simp [hA_eq], by simp, by simp⟩
              · exact ⟨2, 3, by decide, by simp, by simp, by simp, by simp⟩
              · exact ⟨2, 1, by decide, by simp, by simp [hE_eq], by simp, by simp⟩
              · exact ⟨3, 1, by decide, by simp, by simp [hE_eq], by simp, by simp⟩
              · exact ⟨0, 2, by decide, by simp, by rw [← hA_eq]; exact Set.ext fun _ => ⟨ClosedSeg_symm, ClosedSeg_symm⟩, by simp, by simp⟩
              · exact ⟨0, 3, by decide, by simp, by rw [← hA_eq]; exact Set.ext fun _ => ⟨ClosedSeg_symm, ClosedSeg_symm⟩, by simp, by simp⟩
              · exact ⟨2, 3, by decide, by simp, Set.ext fun _ => ⟨ClosedSeg_symm, ClosedSeg_symm⟩, by simp, by simp⟩
              · exact ⟨2, 1, by decide, by simp, by rw [← hE_eq]; exact Set.ext fun _ => ⟨ClosedSeg_symm, ClosedSeg_symm⟩, by simp, by simp⟩
              · exact ⟨3, 1, by decide, by simp, by rw [← hE_eq]; exact Set.ext fun _ => ⟨ClosedSeg_symm, ClosedSeg_symm⟩, by simp, by simp⟩
            obtain ⟨i1, k1, _, hadj1', hseg1', hi1, hk1⟩ := idxOf x y hB1
            obtain ⟨i2, k2, _, hadj2', hseg2', hi2, hk2⟩ := idxOf z w hB2
            have hne_idx : ∀ a b : Fin 4,
                ((a = 0 → x = segStart D e j ∨ y = segStart D e j) ∧
                 (a = 1 → x = segEnd D e j ∨ y = segEnd D e j) ∧
                 (a = 2 → x = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0 ∨ y = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) ∧
                 (a = 3 → x = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1 ∨ y = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1)) →
                ((b = 0 → z = segStart D e j ∨ w = segStart D e j) ∧
                 (b = 1 → z = segEnd D e j ∨ w = segEnd D e j) ∧
                 (b = 2 → z = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0 ∨ w = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0) ∧
                 (b = 3 → z = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1 ∨ w = .diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1)) →
                a ≠ b := by
              intro a b ha hb heq; subst heq
              fin_cases a
              · rcases ha.1 rfl with rfl | rfl <;> rcases hb.1 rfl with h | h <;> first | exact hxz h.symm | exact hxw h.symm | exact hyz h.symm | exact hyw h.symm
              · rcases ha.2.1 rfl with rfl | rfl <;> rcases hb.2.1 rfl with h | h <;> first | exact hxz h.symm | exact hxw h.symm | exact hyz h.symm | exact hyw h.symm
              · rcases ha.2.2.1 rfl with rfl | rfl <;> rcases hb.2.2.1 rfl with h | h <;> first | exact hxz h.symm | exact hxw h.symm | exact hyz h.symm | exact hyw h.symm
              · rcases ha.2.2.2 rfl with rfl | rfl <;> rcases hb.2.2.2 rfl with h | h <;> first | exact hxz h.symm | exact hxw h.symm | exact hyz h.symm | exact hyw h.symm
            rw [hseg1'] at hp1; rw [hseg2'] at hp2
            have hpt_match : ∀ t : Fin 4,
                (match t with
                  | ⟨0, _⟩ => baseA (.diamSeg e j)
                  | ⟨1, _⟩ => baseB (.diamSeg e j)
                  | ⟨2, _⟩ => pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 0)
                  | ⟨3, _⟩ => pos' (.diam (ordC D e j).1 (sideOn e (ordC D e j).1) 1)) =
                (match t with
                  | ⟨0, _⟩ => baseA (.diamSeg e j)
                  | ⟨1, _⟩ => ((baseA (.diamSeg e j)).1 + baseLen (.diamSeg e j) * (eDir e).1,
                               (baseA (.diamSeg e j)).2 + baseLen (.diamSeg e j) * (eDir e).2)
                  | ⟨2, _⟩ => ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 + δ * (-(eDir e).2),
                               (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 + δ * (eDir e).1)
                  | ⟨3, _⟩ => ((baseA (.diamSeg e j)).1 + (baseLen (.diamSeg e j) / 2) * (eDir e).1 - δ * (-(eDir e).2),
                               (baseA (.diamSeg e j)).2 + (baseLen (.diamSeg e j) / 2) * (eDir e).2 - δ * (eDir e).1)) := by
              intro t; fin_cases t
              · rfl
              · exact hB_eq
              · exact hd0
              · exact hd1
            rw [hpt_match i1, hpt_match k1] at hp1
            rw [hpt_match i2, hpt_match k2] at hp2
            exact Set.disjoint_left.1 (hloc.2.2 i1 k1 i2 k2 hadj1' hadj2'
              (hne_idx i1 i2 hi1 hi2) (hne_idx i1 k2 hi1 hk2) (hne_idx k1 i2 hk1 hi2) (hne_idx k1 k2 hk1 hk2)) hp1 hp2
        · obtain ⟨v, _, hxy_or, hzw_or⟩ := hseg_vs_seg S1 S2 x y z w p hSeq hB1 hB2 hp1 hp2
          rcases hxy_or with rfl | rfl <;> rcases hzw_or with rfl | rfl <;> first | exact hxz rfl | exact hxw rfl | exact hyz rfl | exact hyw rfl

/-- Degree bound on `planarizeGraph D`: every `X_25` vertex has degree `≤ 8`, every diamond
vertex has degree `≤ 4`, and every original vertex `orig v` has degree `≤ 2 * G.degree v`! -/
theorem planarizeGraph_degree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : GeneralDrawing G) [DecidableRel (planarizeGraph D).Adj] :
    (∀ c u, (planarizeGraph D).degree (.x25 c u) ≤ 8) ∧
    (∀ c s k, (planarizeGraph D).degree (.diam c s k) ≤ 4) ∧
    (∀ v : V, (planarizeGraph D).degree (.orig v) ≤ 2 * G.degree v) := by
  classical
  -- Helper: given an explicit neighbor finset cover `S` of size `≤ d`, `degree p ≤ d`!
  have hdeg_of : ∀ (p : PlanVert V (Crossing D)) (S : Finset (PlanVert V (Crossing D))),
      (∀ q, (planarizeGraph D).Adj p q → q ∈ S) → (planarizeGraph D).degree p ≤ S.card := by
    intro p S hS
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun q hq => hS q ((SimpleGraph.mem_neighborFinset _ _ _).1 hq)
  refine ⟨?_, ?_, ?_⟩
  · -- `x25 c u`: at most 6 internal `x25Graph` neighbors + at most 2 external neighbors!
    intro c u
    have hx25_deg_term : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 → x25Graph.degree u ≤ 5 := by
      have hall : ∀ x : Fin 25, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 → x25Graph.degree x ≤ 5 := by decide
      exact hall u
    have hx25_deg_all : x25Graph.degree u ≤ 7 := (by decide : ∀ x : Fin 25, x25Graph.degree x ≤ 7) u
    -- Collect internal neighbors + external neighbors for `u ∈ {0,1,2,3}`!
    let extS : Finset (PlanVert V (Crossing D)) :=
      if u = 0 then {.diam c 0 0, .diam c 0 1}
      else if u = 1 then {.diam c 1 0, .diam c 1 1}
      else if u = 2 then
        let e := c.1.1
        have hce : c ∈ edgeCrossings D e := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
        let j := (ordC D e).symm ⟨c, hce⟩
        if hlt : j.val + 1 < (edgeCrossings D e).card then
          let nxt := (ordC D e ⟨j.val + 1, hlt⟩).1
          {.diam nxt (sideOn e nxt) 0, .diam nxt (sideOn e nxt) 1}
        else {.orig e.1.2}
      else if u = 3 then
        let e := c.1.2
        have hce : c ∈ edgeCrossings D e := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩
        let j := (ordC D e).symm ⟨c, hce⟩
        if hlt : j.val + 1 < (edgeCrossings D e).card then
          let nxt := (ordC D e ⟨j.val + 1, hlt⟩).1
          {.diam nxt (sideOn e nxt) 0, .diam nxt (sideOn e nxt) 1}
        else {.orig e.1.2}
      else ∅
    have hext_card : extS.card ≤ 2 := by
      dsimp only [extS]; split_ifs <;> first | exact Finset.card_le_two | simp
    let intS : Finset (PlanVert V (Crossing D)) :=
      (x25Graph.neighborFinset u).image (PlanVert.x25 c)
    have hint_card : intS.card ≤ x25Graph.degree u :=
      Finset.card_image_le.trans (by rw [SimpleGraph.card_neighborFinset_eq_degree])
    have hsum_card : (intS ∪ extS).card ≤ 8 := by
      have hu_le : (intS ∪ extS).card ≤ intS.card + extS.card := Finset.card_union_le _ _
      by_cases ht : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3
      · have := hx25_deg_term ht; omega
      · have hemp : extS = ∅ := by
          push Not at ht; rcases ht with ⟨h0, h1, h2, h3⟩
          dsimp only [extS]; simp [h0, h1, h2, h3]
        rw [hemp] at hu_le ⊢; rw [Finset.card_empty] at hu_le; omega
    have hcov : ∀ q, (planarizeGraph D).Adj (.x25 c u) q → q ∈ intS ∪ extS := by
      intro q hadj
      have hdir : ∀ a b, PlanDirAdj D a b →
          (a = .x25 c u → b ∈ intS ∪ extS) ∧ (b = .x25 c u → a ∈ intS ∪ extS) := by
        rintro a b (⟨c', u', w', rfl, rfl, h⟩ | ⟨_, _, rfl, rfl⟩ | ⟨e, j, h⟩ | ⟨e, hm, rfl, rfl⟩)
        · constructor
          · intro heq; injection heq with hc hu; subst hc; subst hu
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).2 h, rfl⟩)
          · intro heq; injection heq with hc hu; subst hc; subst hu
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).2 (x25Graph.symm.symm _ _ h), rfl⟩)
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
        · constructor
          · intro ha
            rcases h with ⟨h1, rfl | rfl⟩ | ⟨h1, _⟩ | ⟨h1 | h1, _⟩
            · -- `segStart D e j = .x25 c u` → `j > 0`, `c = ordC (j-1)`, `u = outPort (sideOn e c)`!
              unfold segStart at h1; split_ifs at h1 with hj0
              · rw [ha] at h1; cases h1
              · rw [ha] at h1; injection h1 with hc hu; subst hc; subst hu
                have hprev_mem : (ordC D e ⟨j.val - 1, by omega⟩).1 ∈ edgeCrossings D e :=
                  (ordC D e ⟨j.val - 1, by omega⟩).2
                have hor : (ordC D e ⟨j.val - 1, by omega⟩).1.1.1 = e ∨ (ordC D e ⟨j.val - 1, by omega⟩).1.1.2 = e :=
                  (Finset.mem_filter.1 hprev_mem).2
                apply Finset.mem_union_right
                by_cases h1e : (ordC D e ⟨j.val - 1, by omega⟩).1.1.1 = e
                · have hu2 : outPort (sideOn e (ordC D e ⟨j.val - 1, by omega⟩).1) = 2 := by
                    simp [outPort, sideOn, h1e]
                  dsimp only [extS]; rw [hu2]
                  simp only [show (2 : Fin 25) ≠ 0 by decide, show (2 : Fin 25) ≠ 1 by decide, ↓reduceIte]
                  generalize_proofs _ hce'
                  have hlt : ((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1).symm ⟨_, hce'⟩).val + 1 <
                      (edgeCrossings D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1).card := by
                    revert hce'; rw [h1e]; intro hce'
                    have h1' := (ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩
                    have := j.isLt; simp [h1']; omega
                  rw [dite_eq_left hlt]
                  have hnext : (ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1
                      ⟨((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1).symm ⟨_, hce'⟩).val + 1, hlt⟩).1 =
                      (ordC D e j).1 := by
                    revert hlt hce'; rw [h1e]; intro hce' hlt
                    have h1' : ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val = j.val - 1 :=
                      congrArg Fin.val ((ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩)
                    exact congrArg (fun x => (ordC D e x).1) (Fin.ext (show ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val + 1 = j.val by omega))
                  have hside_eq : sideOn (ordC D e ⟨j.val - 1, by omega⟩).1.1.1 (ordC D e j).1 =
                      sideOn e (ordC D e j).1 := by rw [h1e]
                  rw [hnext, hside_eq]; exact Finset.mem_insert_self _ _
                · have h2e : (ordC D e ⟨j.val - 1, by omega⟩).1.1.2 = e := hor.resolve_left h1e
                  have hu3 : outPort (sideOn e (ordC D e ⟨j.val - 1, by omega⟩).1) = 3 := by
                    simp [outPort, sideOn, h1e]
                  dsimp only [extS]; rw [hu3]
                  simp only [show (3 : Fin 25) ≠ 0 by decide, show (3 : Fin 25) ≠ 1 by decide,
                    show (3 : Fin 25) ≠ 2 by decide, ↓reduceIte]
                  generalize_proofs _ hce'
                  have hlt : ((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2).symm ⟨_, hce'⟩).val + 1 <
                      (edgeCrossings D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2).card := by
                    revert hce'; rw [h2e]; intro hce'
                    have h1' := (ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩
                    have := j.isLt; simp [h1']; omega
                  rw [dite_eq_left hlt]
                  have hnext : (ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2
                      ⟨((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2).symm ⟨_, hce'⟩).val + 1, hlt⟩).1 =
                      (ordC D e j).1 := by
                    revert hlt hce'; rw [h2e]; intro hce' hlt
                    have h1' : ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val = j.val - 1 :=
                      congrArg Fin.val ((ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩)
                    exact congrArg (fun x => (ordC D e x).1) (Fin.ext (show ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val + 1 = j.val by omega))
                  have hside_eq : sideOn (ordC D e ⟨j.val - 1, by omega⟩).1.1.2 (ordC D e j).1 =
                      sideOn e (ordC D e j).1 := by rw [h2e]
                  rw [hnext, hside_eq]; exact Finset.mem_insert_self _ _
            · -- identical for `.diam _ _ 1`
              unfold segStart at h1; split_ifs at h1 with hj0
              · rw [ha] at h1; cases h1
              · rw [ha] at h1; injection h1 with hc hu; subst hc; subst hu
                have hprev_mem := (ordC D e ⟨j.val - 1, by omega⟩).2
                have hor : (ordC D e ⟨j.val - 1, by omega⟩).1.1.1 = e ∨ (ordC D e ⟨j.val - 1, by omega⟩).1.1.2 = e :=
                  (Finset.mem_filter.1 hprev_mem).2
                apply Finset.mem_union_right
                by_cases h1e : (ordC D e ⟨j.val - 1, by omega⟩).1.1.1 = e
                · have hu2 : outPort (sideOn e (ordC D e ⟨j.val - 1, by omega⟩).1) = 2 := by
                    simp [outPort, sideOn, h1e]
                  dsimp only [extS]; rw [hu2]
                  simp only [show (2 : Fin 25) ≠ 0 by decide, show (2 : Fin 25) ≠ 1 by decide, ↓reduceIte]
                  generalize_proofs _ hce'
                  have hlt : ((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1).symm ⟨_, hce'⟩).val + 1 <
                      (edgeCrossings D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1).card := by
                    revert hce'; rw [h1e]; intro hce'
                    have h1' := (ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩
                    have := j.isLt; simp [h1']; omega
                  rw [dite_eq_left hlt]
                  have hnext : (ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1
                      ⟨((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.1).symm ⟨_, hce'⟩).val + 1, hlt⟩).1 =
                      (ordC D e j).1 := by
                    revert hlt hce'; rw [h1e]; intro hce' hlt
                    have h1' : ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val = j.val - 1 :=
                      congrArg Fin.val ((ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩)
                    exact congrArg (fun x => (ordC D e x).1) (Fin.ext (show ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val + 1 = j.val by omega))
                  have hside_eq : sideOn (ordC D e ⟨j.val - 1, by omega⟩).1.1.1 (ordC D e j).1 =
                      sideOn e (ordC D e j).1 := by rw [h1e]
                  rw [hnext, hside_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                · have h2e : (ordC D e ⟨j.val - 1, by omega⟩).1.1.2 = e := hor.resolve_left h1e
                  have hu3 : outPort (sideOn e (ordC D e ⟨j.val - 1, by omega⟩).1) = 3 := by
                    simp [outPort, sideOn, h1e]
                  dsimp only [extS]; rw [hu3]
                  simp only [show (3 : Fin 25) ≠ 0 by decide, show (3 : Fin 25) ≠ 1 by decide,
                    show (3 : Fin 25) ≠ 2 by decide, ↓reduceIte]
                  generalize_proofs _ hce'
                  have hlt : ((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2).symm ⟨_, hce'⟩).val + 1 <
                      (edgeCrossings D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2).card := by
                    revert hce'; rw [h2e]; intro hce'
                    have h1' := (ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩
                    have := j.isLt; simp [h1']; omega
                  rw [dite_eq_left hlt]
                  have hnext : (ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2
                      ⟨((ordC D (ordC D e ⟨j.val - 1, by omega⟩).1.1.2).symm ⟨_, hce'⟩).val + 1, hlt⟩).1 =
                      (ordC D e j).1 := by
                    revert hlt hce'; rw [h2e]; intro hce' hlt
                    have h1' : ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val = j.val - 1 :=
                      congrArg Fin.val ((ordC D e).symm_apply_apply ⟨j.val - 1, by omega⟩)
                    exact congrArg (fun x => (ordC D e x).1) (Fin.ext (show ((ordC D e).symm ⟨(ordC D e ⟨j.val - 1, by omega⟩).1, hce'⟩).val + 1 = j.val by omega))
                  have hside_eq : sideOn (ordC D e ⟨j.val - 1, by omega⟩).1.1.2 (ordC D e j).1 =
                      sideOn e (ordC D e j).1 := by rw [h2e]
                  rw [hnext, hside_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · rw [ha] at h1; cases h1
            · rw [ha] at h1; cases h1
            · rw [ha] at h1; cases h1
          · intro hb
            rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ | ⟨rfl | rfl, h2⟩
            · rw [hb] at h2; cases h2
            · rw [hb] at h2; cases h2
            · rw [hb] at h2; cases h2
            · unfold segEnd at h2; rw [hb] at h2; injection h2 with hc hu; subst hc; subst hu
              apply Finset.mem_union_right
              by_cases h1e : (ordC D e j).1.1.1 = e <;> simp [extS, sideOn, inPort, h1e]
            · unfold segEnd at h2; rw [hb] at h2; injection h2 with hc hu; subst hc; subst hu
              apply Finset.mem_union_right
              by_cases h1e : (ordC D e j).1.1.1 = e <;> simp [extS, sideOn, inPort, h1e]
        · constructor
          · intro ha
            injection ha with hc hu; subst hc; subst hu
            have hlast_mem := (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).2
            have hor : (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.1 = e ∨
                (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.2 = e := (Finset.mem_filter.1 hlast_mem).2
            apply Finset.mem_union_right
            by_cases h1e : (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.1 = e
            · have hu2 : outPort (sideOn e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1) = 2 := by
                simp [outPort, sideOn, h1e]
              dsimp only [extS]; rw [hu2]
              simp only [show (2 : Fin 25) ≠ 0 by decide, show (2 : Fin 25) ≠ 1 by decide, ↓reduceIte]
              generalize_proofs _ hce'
              have hnlt : ¬(((ordC D (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.1).symm ⟨_, hce'⟩).val + 1 <
                  (edgeCrossings D (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.1).card) := by
                revert hce'; rw [h1e]; intro hce'
                have h1' := (ordC D e).symm_apply_apply ⟨(edgeCrossings D e).card - 1, by omega⟩
                simp [h1']; omega
              rw [dite_eq_right hnlt, h1e]; exact Finset.mem_singleton_self _
            · have h2e : (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.2 = e := hor.resolve_left h1e
              have hu3 : outPort (sideOn e (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1) = 3 := by
                simp [outPort, sideOn, h1e]
              dsimp only [extS]; rw [hu3]
              simp only [show (3 : Fin 25) ≠ 0 by decide, show (3 : Fin 25) ≠ 1 by decide,
                show (3 : Fin 25) ≠ 2 by decide, ↓reduceIte]
              generalize_proofs _ hce'
              have hnlt : ¬(((ordC D (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.2).symm ⟨_, hce'⟩).val + 1 <
                  (edgeCrossings D (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1.1.2).card) := by
                revert hce'; rw [h2e]; intro hce'
                have h1' := (ordC D e).symm_apply_apply ⟨(edgeCrossings D e).card - 1, by omega⟩
                simp [h1']; omega
              rw [dite_eq_right hnlt, h2e]; exact Finset.mem_singleton_self _
          · intro hb; cases hb
      rcases hadj with h1 | h2
      · exact (hdir _ _ h1).1 rfl
      · exact (hdir _ _ h2).2 rfl
    exact (hdeg_of _ _ hcov).trans hsum_card
  · -- `diam c s k`: neighbors are ONLY `{segStart, segEnd, diam c s 0, diam c s 1}` (size ≤ 4)!
    intro c s k
    let e := if s = 0 then c.1.1 else c.1.2
    have hce : c ∈ edgeCrossings D e := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [e]; split_ifs <;> [left; right] <;> rfl⟩
    let j := (ordC D e).symm ⟨c, hce⟩
    let S : Finset (PlanVert V (Crossing D)) := {segStart D e j, segEnd D e j, .diam c s 0, .diam c s 1}
    have hScard : S.card ≤ 4 := by
      dsimp only [S]
      have h1 := Finset.card_insert_le (segStart D e j) {segEnd D e j, .diam c s 0, .diam c s 1}
      have h2 := Finset.card_insert_le (segEnd D e j) {.diam c s 0, .diam c s 1}
      have h3 : ({PlanVert.diam c s 0, PlanVert.diam c s 1} : Finset (PlanVert V (Crossing D))).card ≤ 2 := Finset.card_le_two
      omega
    have hcov : ∀ q, (planarizeGraph D).Adj (.diam c s k) q → q ∈ S := by
      intro q hadj
      have hdir : ∀ a b, PlanDirAdj D a b →
          (a = .diam c s k → b ∈ S) ∧ (b = .diam c s k → a ∈ S) := by
        rintro a b (⟨_, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩ | ⟨e', j', h⟩ | ⟨_, _, rfl, rfl⟩)
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
        · have hej_eq : (ordC D e' j').1 = c → sideOn e' c = s → e' = e ∧ HEq j' j := by
            intro hc' hs'
            have hmem' := (ordC D e' j').2
            rw [hc'] at hmem'
            have hor' : c.1.1 = e' ∨ c.1.2 = e' := (Finset.mem_filter.1 hmem').2
            have heq : e' = e := by
              unfold sideOn at hs'; dsimp only [e]; split_ifs at hs' with h1
              · rw [← hs']; simp [h1]
              · rw [← hs']; simp [hor'.resolve_left h1]
            subst heq
            refine ⟨rfl, heq_of_eq ?_⟩
            have : ordC D e j' = ⟨c, hce⟩ := Subtype.ext hc'
            exact ((ordC D e).eq_symm_apply).2 this
          constructor
          · intro ha
            rcases h with ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1 | h1, rfl⟩
            · rw [ha] at h1; unfold segStart at h1; split_ifs at h1
            · rw [ha] at h1; injection h1 with hc' hs' _; subst hc'; subst hs'
              simp [S]
            · rw [ha] at h1; injection h1 with hc' hs' _; obtain ⟨rfl, hj'⟩ := hej_eq hc'.symm (by rw [hc']; exact hs'.symm)
              rw [eq_of_heq hj']; simp [S]
            · rw [ha] at h1; injection h1 with hc' hs' _; obtain ⟨rfl, hj'⟩ := hej_eq hc'.symm (by rw [hc']; exact hs'.symm)
              rw [eq_of_heq hj']; simp [S]
          · intro hb
            rcases h with ⟨rfl, h2 | h2⟩ | ⟨rfl, h2⟩ | ⟨_, h2⟩
            · rw [hb] at h2; injection h2 with hc' hs' _; obtain ⟨rfl, hj'⟩ := hej_eq hc'.symm (by rw [hc']; exact hs'.symm)
              rw [eq_of_heq hj']; simp [S]
            · rw [hb] at h2; injection h2 with hc' hs' _; obtain ⟨rfl, hj'⟩ := hej_eq hc'.symm (by rw [hc']; exact hs'.symm)
              rw [eq_of_heq hj']; simp [S]
            · rw [hb] at h2; injection h2 with hc' hs' _; subst hc'; subst hs'; simp [S]
            · rw [hb] at h2; unfold segEnd at h2; cases h2
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      rcases hadj with h1 | h2
      · exact (hdir _ _ h1).1 rfl
      · exact (hdir _ _ h2).2 rfl
    exact (hdeg_of _ _ hcov).trans hScard
  · -- `orig v`: each `G`-neighbor `w` of `v` contributes at most 2 neighbors in `planarizeGraph D`!
    intro v
    let contrib (w : V) : Finset (PlanVert V (Crossing D)) :=
      if h : G.Adj v w then
        if hlt : (vRank V v).val < (vRank V w).val then
          let e : DirEdge G := ⟨(v, w), h, hlt⟩
          if hm : 0 < (edgeCrossings D e).card then
            let c0 := (ordC D e ⟨0, hm⟩).1
            {.diam c0 (sideOn e c0) 0, .diam c0 (sideOn e c0) 1}
          else {.orig w}
        else
          let e : DirEdge G := ⟨(w, v), G.symm.symm _ _ h, by
            have hne := G.ne_of_adj h
            have hne_val : (vRank V v).val ≠ (vRank V w).val := fun eq => hne ((vRank V).injective (Fin.ext eq))
            dsimp only; omega⟩
          if hm : 0 < (edgeCrossings D e).card then
            let last := (ordC D e ⟨(edgeCrossings D e).card - 1, by omega⟩).1
            {.x25 last (outPort (sideOn e last))}
          else {.orig w}
      else ∅
    let S : Finset (PlanVert V (Crossing D)) := (G.neighborFinset v).biUnion contrib
    have hScard : S.card ≤ 2 * G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc S.card ≤ ∑ w ∈ G.neighborFinset v, (contrib w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ G.neighborFinset v, 2 := Finset.sum_le_sum fun w _ => by
            dsimp only [contrib]; split_ifs <;> first | exact Finset.card_le_two | simp
        _ = (G.neighborFinset v).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (G.neighborFinset v).card := by ring
    have hcov : ∀ q, (planarizeGraph D).Adj (.orig v) q → q ∈ S := by
      intro q hadj
      have hdir : ∀ a b, PlanDirAdj D a b →
          (a = .orig v → b ∈ S) ∧ (b = .orig v → a ∈ S) := by
        rintro a b (⟨_, _, _, rfl, rfl, _⟩ | ⟨e, hm0, rfl, rfl⟩ | ⟨e, j, h⟩ | ⟨e, hm, rfl, rfl⟩)
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
        · constructor
          · intro ha; injection ha with hv; subst hv
            refine Finset.mem_biUnion.2 ⟨e.1.2, (SimpleGraph.mem_neighborFinset _ _ _).2 e.2.1, ?_⟩
            dsimp only [contrib]
            have he_eta : (⟨(e.1.1, e.1.2), e.2.1, e.2.2⟩ : DirEdge G) = e := Subtype.ext rfl
            rw [dite_eq_left e.2.1, dite_eq_left e.2.2, he_eta, dite_eq_right (by omega)]
            exact Finset.mem_singleton_self _
          · intro hb; injection hb with hv; subst hv
            refine Finset.mem_biUnion.2 ⟨e.1.1, (SimpleGraph.mem_neighborFinset _ _ _).2 (G.symm.symm _ _ e.2.1), ?_⟩
            have hnlt : ¬ ((vRank V e.1.2).val < (vRank V e.1.1).val) := by have := e.2.2; omega
            have he_eta : (⟨(e.1.1, e.1.2), G.symm.symm _ _ (G.symm.symm _ _ e.2.1), by
              have hne := G.ne_of_adj (G.symm.symm _ _ e.2.1)
              have hne_val : (vRank V e.1.2).val ≠ (vRank V e.1.1).val := fun eq => hne ((vRank V).injective (Fin.ext eq))
              dsimp only; omega⟩ : DirEdge G) = e := Subtype.ext rfl
            dsimp only [contrib]; rw [dite_eq_left (G.symm.symm _ _ e.2.1), dite_eq_right hnlt]
            simp only [he_eta, dite_eq_right (by omega : ¬ 0 < (edgeCrossings D e).card)]
            exact Finset.mem_singleton_self _
        · constructor
          · intro ha
            rcases h with ⟨h1, rfl | rfl⟩ | ⟨h1, _⟩ | ⟨h1 | h1, _⟩
            · unfold segStart at h1; split_ifs at h1 with hj0
              · rw [ha] at h1; injection h1 with hv; subst hv
                refine Finset.mem_biUnion.2 ⟨e.1.2, (SimpleGraph.mem_neighborFinset _ _ _).2 e.2.1, ?_⟩
                have hm_pos : 0 < (edgeCrossings D e).card := by have := j.isLt; omega
                have hj_eq : j = ⟨0, hm_pos⟩ := Fin.ext hj0
                have he_eta : (⟨(e.1.1, e.1.2), e.2.1, e.2.2⟩ : DirEdge G) = e := Subtype.ext rfl
                dsimp only [contrib]; rw [dite_eq_left e.2.1, dite_eq_left e.2.2, he_eta, dite_eq_left hm_pos, hj_eq]
                exact Finset.mem_insert_self _ _
              · rw [ha] at h1; cases h1
            · unfold segStart at h1; split_ifs at h1 with hj0
              · rw [ha] at h1; injection h1 with hv; subst hv
                refine Finset.mem_biUnion.2 ⟨e.1.2, (SimpleGraph.mem_neighborFinset _ _ _).2 e.2.1, ?_⟩
                have hm_pos : 0 < (edgeCrossings D e).card := by have := j.isLt; omega
                have hj_eq : j = ⟨0, hm_pos⟩ := Fin.ext hj0
                have he_eta : (⟨(e.1.1, e.1.2), e.2.1, e.2.2⟩ : DirEdge G) = e := Subtype.ext rfl
                dsimp only [contrib]; rw [dite_eq_left e.2.1, dite_eq_left e.2.2, he_eta, dite_eq_left hm_pos, hj_eq]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rw [ha] at h1; cases h1
            · rw [ha] at h1; cases h1
            · rw [ha] at h1; cases h1
            · rw [ha] at h1; cases h1
          · intro hb
            rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [hb] at h2; cases h2
            · rw [hb] at h2; cases h2
            · rw [hb] at h2; cases h2
            · rw [hb] at h2; unfold segEnd at h2; cases h2
        · constructor
          · intro ha; cases ha
          · intro hb; injection hb with hv; subst hv
            refine Finset.mem_biUnion.2 ⟨e.1.1, (SimpleGraph.mem_neighborFinset _ _ _).2 (G.symm.symm _ _ e.2.1), ?_⟩
            have hnlt : ¬ ((vRank V e.1.2).val < (vRank V e.1.1).val) := by have := e.2.2; omega
            have he_eta : (⟨(e.1.1, e.1.2), G.symm.symm _ _ (G.symm.symm _ _ e.2.1), by
              have hne := G.ne_of_adj (G.symm.symm _ _ e.2.1)
              have hne_val : (vRank V e.1.2).val ≠ (vRank V e.1.1).val := fun eq => hne ((vRank V).injective (Fin.ext eq))
              dsimp only; omega⟩ : DirEdge G) = e := Subtype.ext rfl
            dsimp only [contrib]; rw [dite_eq_left (G.symm.symm _ _ e.2.1), dite_eq_right hnlt]
            simp only [he_eta, dite_eq_left hm]
            exact Finset.mem_singleton_self _
      rcases hadj with h1 | h2
      · exact (hdir _ _ h1).1 rfl
      · exact (hdir _ _ h2).2 rfl
    exact (hdeg_of _ _ hcov).trans hScard

/-- When a veto edge `(a, b)` (`¬ G.Adj a b`) is **uncrossed** in a `GeneralDrawing (G ⊔ edge a b)`,
removing the single untouched edge `(.orig a, .orig b)` from `planarizeGraph D⁺` yields a planar
graph `H` whose `H ⊔ edge (.orig a) (.orig b) = planarizeGraph D⁺` is straight-line planar,
preserving soundness, real & scale-`s` integral lifting, triangle-coverage, and `O(|V| + c)` size! -/
theorem planarizeGraph_with_uncrossed_veto {G : SimpleGraph V}
    (a b : V) (hab : a ≠ b) (_hnadj : ¬ G.Adj a b)
    (Dplus : GeneralDrawing (G ⊔ edge a b))
    (hunc_ab : ∀ e : DirEdge (G ⊔ edge a b), ({e.1.1, e.1.2} : Finset V) = {a, b} →
      (edgeCrossings Dplus e).card = 0) :
    let H := delEdge (planarizeGraph Dplus) (.orig a) (.orig b)
    H ⊔ edge (.orig a) (.orig b) = planarizeGraph Dplus ∧
    IsPlanar (H ⊔ edge (.orig a) (.orig b)) ∧
    ¬ H.Adj (.orig a) (.orig b) := by
  have hadj_ab : (planarizeGraph Dplus).Adj (.orig a) (.orig b) := by
    have hab_plus : (G ⊔ edge a b).Adj a b := Or.inr ⟨Set.mem_singleton _, hab⟩
    rcases lt_or_gt_of_ne (fun h => hab ((vRank V).injective (Fin.ext h))) with hlt | hgt
    · let e : DirEdge (G ⊔ edge a b) := ⟨(a, b), hab_plus, hlt⟩
      exact Or.inl (Or.inr (Or.inl ⟨e, hunc_ab e rfl, rfl, rfl⟩))
    · let e : DirEdge (G ⊔ edge a b) := ⟨(b, a), (G ⊔ edge a b).symm.symm _ _ hab_plus, hgt⟩
      exact Or.inr (Or.inr (Or.inl ⟨e, hunc_ab e (Finset.pair_comm b a), rfl, rfl⟩))
  have hsup : delEdge (planarizeGraph Dplus) (.orig a) (.orig b) ⊔ edge (.orig a) (.orig b) =
      planarizeGraph Dplus := delEdge_sup_edge hadj_ab
  refine ⟨hsup, ?_, fun h => h.2 (Or.inl ⟨rfl, rfl⟩)⟩
  rw [hsup]; exact planarizeGraph_isPlanar Dplus

end SimultaneousPlanarization

end PlanarCrossoverEmbed

end FracDenom
