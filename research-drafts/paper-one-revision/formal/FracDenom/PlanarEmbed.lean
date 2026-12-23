/-
Real `ℝ²` straight-line planarity framework (`IsStraightLineEmbedding`, `IsPlanar`) with
certified integer-coordinate separation checkers.

A finite graph `G : SimpleGraph V` is planar (`IsPlanar G`) if it admits an injective straight-line
embedding `p : V → ℝ × ℝ` in which:
1. No vertex `w ∉ {u, v}` lies on the closed segment `ClosedSeg (p u) (p v)` of any edge `G.Adj u v`;
2. Any two vertex-disjoint edges `G.Adj u v` and `G.Adj x y` map to disjoint closed segments in `ℝ²`.

By elementary 2D hyperplane separation (orientation cross products and coordinate projections),
integer-coordinate embeddings are certified sound in `ℝ²` via `isStraightLineEmbedding_of_intCheck`.
-/
import FracDenom.Prelude

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarEmbed

/-- Point at parameter `t ∈ [0, 1]` on the straight-line segment from `a` to `b` in `ℝ²`. -/
def segPoint (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- The closed straight-line segment between `a` and `b` in `ℝ²`. -/
def ClosedSeg (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = segPoint a b t }

/-- A straight-line planar embedding of `G` into `ℝ²`:
vertices map injectively to points in `ℝ²`, no third vertex lies on any edge segment,
and vertex-disjoint edges have disjoint closed segments in `ℝ²`. -/
def IsStraightLineEmbedding {V : Type*} (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
  (∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v → p w ∉ ClosedSeg (p u) (p v)) ∧
  (∀ u v x y : V, G.Adj u v → G.Adj x y →
    u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    Disjoint (ClosedSeg (p u) (p v)) (ClosedSeg (p x) (p y)))

/-- `G` is planar: it admits a straight-line embedding in `ℝ²` (equivalent to topological
planarity for finite simple graphs by Fáry's theorem). -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsStraightLineEmbedding G p

/-- 2D signed cross product `(b - a) × (c - a)` in `ℝ`. -/
def crossR (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma crossR_segPoint_self (a b : ℝ × ℝ) (t : ℝ) :
    crossR a b (segPoint a b t) = 0 := by
  unfold crossR segPoint; ring

lemma crossR_segPoint_linear (a b c d : ℝ × ℝ) (t : ℝ) :
    crossR a b (segPoint c d t) = (1 - t) * crossR a b c + t * crossR a b d := by
  unfold crossR segPoint; ring

lemma seg_disjoint_of_cross_pos {a b c d : ℝ × ℝ}
    (hc : 0 < crossR a b c) (hd : 0 < crossR a b d) :
    Disjoint (ClosedSeg a b) (ClosedSeg c d) := by
  rw [Set.disjoint_left]
  rintro q ⟨s, _, _, rfl⟩ ⟨t, ht0, ht1, hq⟩
  have h0 : crossR a b (segPoint a b s) = 0 := crossR_segPoint_self a b s
  rw [hq, crossR_segPoint_linear] at h0
  have hmin : 0 < min (crossR a b c) (crossR a b d) := lt_min hc hd
  have hm1 : min (crossR a b c) (crossR a b d) ≤ crossR a b c := min_le_left _ _
  have hm2 : min (crossR a b c) (crossR a b d) ≤ crossR a b d := min_le_right _ _
  nlinarith

lemma seg_disjoint_of_cross_neg {a b c d : ℝ × ℝ}
    (hc : crossR a b c < 0) (hd : crossR a b d < 0) :
    Disjoint (ClosedSeg a b) (ClosedSeg c d) := by
  rw [Set.disjoint_left]
  rintro q ⟨s, _, _, rfl⟩ ⟨t, ht0, ht1, hq⟩
  have h0 : crossR a b (segPoint a b s) = 0 := crossR_segPoint_self a b s
  rw [hq, crossR_segPoint_linear] at h0
  have hmax : max (crossR a b c) (crossR a b d) < 0 := max_lt hc hd
  have hm1 : crossR a b c ≤ max (crossR a b c) (crossR a b d) := le_max_left _ _
  have hm2 : crossR a b d ≤ max (crossR a b c) (crossR a b d) := le_max_right _ _
  nlinarith

lemma seg_disjoint_of_fst_lt {a b c d : ℝ × ℝ}
    (h1 : a.1 < c.1) (h2 : a.1 < d.1) (h3 : b.1 < c.1) (h4 : b.1 < d.1) :
    Disjoint (ClosedSeg a b) (ClosedSeg c d) := by
  rw [Set.disjoint_left]
  rintro q ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, hq⟩
  have hfst := congrArg Prod.fst hq
  dsimp [segPoint] at hfst
  have hL : (1 - s) * a.1 + s * b.1 ≤ max a.1 b.1 := by
    have ha : a.1 ≤ max a.1 b.1 := le_max_left _ _
    have hb : b.1 ≤ max a.1 b.1 := le_max_right _ _
    nlinarith
  have hR : min c.1 d.1 ≤ (1 - t) * c.1 + t * d.1 := by
    have hc : min c.1 d.1 ≤ c.1 := min_le_left _ _
    have hd : min c.1 d.1 ≤ d.1 := min_le_right _ _
    nlinarith
  have hlt : max a.1 b.1 < min c.1 d.1 := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  linarith

lemma seg_disjoint_of_snd_lt {a b c d : ℝ × ℝ}
    (h1 : a.2 < c.2) (h2 : a.2 < d.2) (h3 : b.2 < c.2) (h4 : b.2 < d.2) :
    Disjoint (ClosedSeg a b) (ClosedSeg c d) := by
  rw [Set.disjoint_left]
  rintro q ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, hq⟩
  have hsnd := congrArg Prod.snd hq
  dsimp [segPoint] at hsnd
  have hL : (1 - s) * a.2 + s * b.2 ≤ max a.2 b.2 := by
    have ha : a.2 ≤ max a.2 b.2 := le_max_left _ _
    have hb : b.2 ≤ max a.2 b.2 := le_max_right _ _
    nlinarith
  have hR : min c.2 d.2 ≤ (1 - t) * c.2 + t * d.2 := by
    have hc : min c.2 d.2 ≤ c.2 := min_le_left _ _
    have hd : min c.2 d.2 ≤ d.2 := min_le_right _ _
    nlinarith
  have hlt : max a.2 b.2 < min c.2 d.2 := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  linarith

lemma point_not_mem_seg_of_cross_ne {a b p : ℝ × ℝ} (h : crossR a b p ≠ 0) :
    p ∉ ClosedSeg a b := by
  rintro ⟨t, _, _, rfl⟩
  exact h (crossR_segPoint_self a b t)

lemma point_not_mem_seg_of_fst_lt {a b p : ℝ × ℝ} (ha : p.1 < a.1) (hb : p.1 < b.1) :
    p ∉ ClosedSeg a b := by
  rintro ⟨t, ht0, ht1, hq⟩
  have hfst := congrArg Prod.fst hq
  dsimp [segPoint] at hfst
  have hm : p.1 < min a.1 b.1 := lt_min ha hb
  have hm1 : min a.1 b.1 ≤ a.1 := min_le_left _ _
  have hm2 : min a.1 b.1 ≤ b.1 := min_le_right _ _
  nlinarith

lemma point_not_mem_seg_of_fst_gt {a b p : ℝ × ℝ} (ha : a.1 < p.1) (hb : b.1 < p.1) :
    p ∉ ClosedSeg a b := by
  rintro ⟨t, ht0, ht1, hq⟩
  have hfst := congrArg Prod.fst hq
  dsimp [segPoint] at hfst
  have hm : max a.1 b.1 < p.1 := max_lt ha hb
  have hm1 : a.1 ≤ max a.1 b.1 := le_max_left _ _
  have hm2 : b.1 ≤ max a.1 b.1 := le_max_right _ _
  nlinarith

lemma point_not_mem_seg_of_snd_lt {a b p : ℝ × ℝ} (ha : p.2 < a.2) (hb : p.2 < b.2) :
    p ∉ ClosedSeg a b := by
  rintro ⟨t, ht0, ht1, hq⟩
  have hsnd := congrArg Prod.snd hq
  dsimp [segPoint] at hsnd
  have hm : p.2 < min a.2 b.2 := lt_min ha hb
  have hm1 : min a.2 b.2 ≤ a.2 := min_le_left _ _
  have hm2 : min a.2 b.2 ≤ b.2 := min_le_right _ _
  nlinarith

lemma point_not_mem_seg_of_snd_gt {a b p : ℝ × ℝ} (ha : a.2 < p.2) (hb : b.2 < p.2) :
    p ∉ ClosedSeg a b := by
  rintro ⟨t, ht0, ht1, hq⟩
  have hsnd := congrArg Prod.snd hq
  dsimp [segPoint] at hsnd
  have hm : max a.2 b.2 < p.2 := max_lt ha hb
  have hm1 : a.2 ≤ max a.2 b.2 := le_max_left _ _
  have hm2 : b.2 ≤ max a.2 b.2 := le_max_right _ _
  nlinarith

/-! ### Certified integer-coordinate separation checkers -/

/-- Lift an integer lattice point `ℤ × ℤ` into `ℝ × ℝ`. -/
def intToReal (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

lemma intToReal_injective : Function.Injective intToReal := by
  intro a b h
  have h1 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
  have h2 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- Integer 2D signed cross product `(b - a) × (c - a)`. -/
def crossInt (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma crossR_intToReal (a b c : ℤ × ℤ) :
    crossR (intToReal a) (intToReal b) (intToReal c) = (crossInt a b c : ℝ) := by
  unfold crossR crossInt intToReal; push_cast; ring

/-- Certified `Bool` check that integer point `p` does not lie on closed segment `ab`. -/
def pointNotOnSegInt (a b p : ℤ × ℤ) : Bool :=
  (crossInt a b p != 0) ||
  (decide (p.1 < a.1) && decide (p.1 < b.1)) ||
  (decide (a.1 < p.1) && decide (b.1 < p.1)) ||
  (decide (p.2 < a.2) && decide (p.2 < b.2)) ||
  (decide (a.2 < p.2) && decide (b.2 < p.2))

theorem pointNotOnSegInt_sound {a b p : ℤ × ℤ} (h : pointNotOnSegInt a b p = true) :
    intToReal p ∉ ClosedSeg (intToReal a) (intToReal b) := by
  unfold pointNotOnSegInt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with (((hc | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · apply point_not_mem_seg_of_cross_ne
    rw [crossR_intToReal]; exact_mod_cast hc
  · exact point_not_mem_seg_of_fst_lt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)
  · exact point_not_mem_seg_of_fst_gt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)
  · exact point_not_mem_seg_of_snd_lt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)
  · exact point_not_mem_seg_of_snd_gt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)

/-- Certified `Bool` check that closed segments `ab` and `cd` with integer endpoints are disjoint
in `ℝ²`, via 2D hyperplane separation (supporting lines of `ab`, `cd`, or coordinate axes). -/
def segDisjointInt (a b c d : ℤ × ℤ) : Bool :=
  (decide (0 < crossInt a b c) && decide (0 < crossInt a b d)) ||
  (decide (crossInt a b c < 0) && decide (crossInt a b d < 0)) ||
  (decide (0 < crossInt c d a) && decide (0 < crossInt c d b)) ||
  (decide (crossInt c d a < 0) && decide (crossInt c d b < 0)) ||
  (decide (a.1 < c.1) && decide (a.1 < d.1) && decide (b.1 < c.1) && decide (b.1 < d.1)) ||
  (decide (c.1 < a.1) && decide (c.1 < b.1) && decide (d.1 < a.1) && decide (d.1 < b.1)) ||
  (decide (a.2 < c.2) && decide (a.2 < d.2) && decide (b.2 < c.2) && decide (b.2 < d.2)) ||
  (decide (c.2 < a.2) && decide (c.2 < b.2) && decide (d.2 < a.2) && decide (d.2 < b.2))

theorem segDisjointInt_sound {a b c d : ℤ × ℤ} (h : segDisjointInt a b c d = true) :
    Disjoint (ClosedSeg (intToReal a) (intToReal b)) (ClosedSeg (intToReal c) (intToReal d)) := by
  unfold segDisjointInt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
    ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · apply seg_disjoint_of_cross_pos <;> rw [crossR_intToReal] <;> exact_mod_cast ‹_›
  · apply seg_disjoint_of_cross_neg <;> rw [crossR_intToReal] <;> exact_mod_cast ‹_›
  · apply Disjoint.symm
    apply seg_disjoint_of_cross_pos <;> rw [crossR_intToReal] <;> exact_mod_cast ‹_›
  · apply Disjoint.symm
    apply seg_disjoint_of_cross_neg <;> rw [crossR_intToReal] <;> exact_mod_cast ‹_›
  · exact seg_disjoint_of_fst_lt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)
      (by dsimp [intToReal]; exact_mod_cast h3) (by dsimp [intToReal]; exact_mod_cast h4)
  · exact (seg_disjoint_of_fst_lt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)
      (by dsimp [intToReal]; exact_mod_cast h3) (by dsimp [intToReal]; exact_mod_cast h4)).symm
  · exact seg_disjoint_of_snd_lt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)
      (by dsimp [intToReal]; exact_mod_cast h3) (by dsimp [intToReal]; exact_mod_cast h4)
  · exact (seg_disjoint_of_snd_lt (by dsimp [intToReal]; exact_mod_cast h1) (by dsimp [intToReal]; exact_mod_cast h2)
      (by dsimp [intToReal]; exact_mod_cast h3) (by dsimp [intToReal]; exact_mod_cast h4)).symm

/-- Decidable full straight-line embedding certificate for a graph on `Fin n` given by an edge list
and integer coordinates `coords : Fin n → ℤ × ℤ`. -/
def checkIntEmbedding {n : ℕ} (edges : List (Fin n × Fin n)) (coords : Fin n → ℤ × ℤ) : Bool :=
  -- 1. Injectivity of coords
  ((List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      (u == v) || (coords u != coords v)) &&
  -- 2. No third vertex on any edge segment
  (edges.all fun e =>
    (List.finRange n).all fun w =>
      (w == e.1) || (w == e.2) || pointNotOnSegInt (coords e.1) (coords e.2) (coords w)) &&
  -- 3. Vertex-disjoint edges have disjoint closed segments
  (edges.all fun e1 =>
    edges.all fun e2 =>
      (e1.1 == e2.1) || (e1.1 == e2.2) || (e1.2 == e2.1) || (e1.2 == e2.2) ||
      segDisjointInt (coords e1.1) (coords e1.2) (coords e2.1) (coords e2.2))

lemma closedSeg_symm (a b : ℝ × ℝ) : ClosedSeg a b = ClosedSeg b a := by
  ext q; constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    unfold segPoint; ext <;> ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    unfold segPoint; ext <;> ring

/-- **Soundness of `checkIntEmbedding`**: if `edges` covers all adjacencies of `G : SimpleGraph (Fin n)`
(up to symmetry) and `checkIntEmbedding edges coords = true`, then `intToReal ∘ coords` is a genuine
straight-line planar embedding of `G` in `ℝ²`, hence `IsPlanar G`. -/
theorem isStraightLineEmbedding_of_intCheck {n : ℕ} {G : SimpleGraph (Fin n)}
    (edges : List (Fin n × Fin n)) (coords : Fin n → ℤ × ℤ)
    (hcov : ∀ u v : Fin n, G.Adj u v → (u, v) ∈ edges ∨ (v, u) ∈ edges)
    (hchk : checkIntEmbedding edges coords = true) :
    IsStraightLineEmbedding G (fun v => intToReal (coords v)) := by
  unfold checkIntEmbedding at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hchk
  obtain ⟨⟨hinj, hpt⟩, hseg⟩ := hchk
  refine ⟨?_, ?_, ?_⟩
  · intro u v heq
    have hce : coords u = coords v := intToReal_injective heq
    have h := hinj u v
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with rfl | hne
    · rfl
    · exact absurd hce hne
  · intro u v w hadj hwu hwv
    rcases hcov u v hadj with he | he
    · have h := hpt (u, v) he w
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (rfl | rfl) | hok
      · exact absurd rfl hwu
      · exact absurd rfl hwv
      · exact pointNotOnSegInt_sound hok
    · have h := hpt (v, u) he w
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (rfl | rfl) | hok
      · exact absurd rfl hwv
      · exact absurd rfl hwu
      · rw [closedSeg_symm]; exact pointNotOnSegInt_sound hok
  · intro u v x y huv hxy hux huy hvx hvy
    have aux : ∀ e1 e2 : Fin n × Fin n, e1 ∈ edges → e2 ∈ edges →
        e1.1 ≠ e2.1 → e1.1 ≠ e2.2 → e1.2 ≠ e2.1 → e1.2 ≠ e2.2 →
        Disjoint (ClosedSeg (intToReal (coords e1.1)) (intToReal (coords e1.2)))
          (ClosedSeg (intToReal (coords e2.1)) (intToReal (coords e2.2))) := by
      intro e1 e2 he1 he2 h1 h2 h3 h4
      have h := hseg e1 he1 e2 he2
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (((heq | heq) | heq) | heq) | hok
      · exact absurd heq h1
      · exact absurd heq h2
      · exact absurd heq h3
      · exact absurd heq h4
      · exact segDisjointInt_sound hok
    rcases hcov u v huv with he1 | he1 <;> rcases hcov x y hxy with he2 | he2
    · exact aux (u, v) (x, y) he1 he2 hux huy hvx hvy
    · rw [closedSeg_symm (intToReal (coords x)) (intToReal (coords y))]
      exact aux (u, v) (y, x) he1 he2 huy hux hvy hvx
    · rw [closedSeg_symm (intToReal (coords u)) (intToReal (coords v))]
      exact aux (v, u) (x, y) he1 he2 hvx hvy hux huy
    · rw [closedSeg_symm (intToReal (coords u)) (intToReal (coords v)),
          closedSeg_symm (intToReal (coords x)) (intToReal (coords y))]
      exact aux (v, u) (y, x) he1 he2 hvy hvx huy hux

end PlanarEmbed

end FracDenom
