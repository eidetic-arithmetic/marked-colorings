/-
General orthogonal tile-grid straight-line planarity composition engine (`TileGrid.isPlanar`),
plus functoriality of `PlanarEmbed.IsPlanar` under subgraphs, graph isomorphisms, and
padding by isolated vertices (`isPlanar_mono`, `isPlanar_of_iso`, `isPlanar_map`).

Any graph `G : SimpleGraph (Σ c, V c)` partitioned into grid cells `c : C` at distinct integer
grid coordinates `cellPos c : ℤ × ℤ` (pitch `M`, margin `B` with `0 < B` and `2 * B < M`) where:
1. Each cell's induced subgraph is straight-line planar inside `[B, M - B] × [B, M - B]`;
2. Every inter-cell edge is a pure horizontal bridge across `(M*cx + M - B, M*(cx+1) + B)` or
   a pure vertical bridge across `(M*cy + M - B, M*(cy+1) + B)` strictly between interior boundary
   ports (`B < p < M - B`),
is automatically straight-line planar in `ℝ²` (`PlanarEmbed.IsPlanar G`) with zero extra
geometric proof per assembly!
-/
import FracDenom.PlanarEmbed

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarTileGrid

open PlanarEmbed

/-! ### Part 1: Translation invariance & functoriality of `IsPlanar` -/

lemma segPoint_add (s a b : ℝ × ℝ) (t : ℝ) :
    segPoint (s.1 + a.1, s.2 + a.2) (s.1 + b.1, s.2 + b.2) t =
      (s.1 + (segPoint a b t).1, s.2 + (segPoint a b t).2) := by
  unfold segPoint; ext <;> ring

lemma mem_closedSeg_add_iff (s a b q : ℝ × ℝ) :
    (s.1 + q.1, s.2 + q.2) ∈ ClosedSeg (s.1 + a.1, s.2 + a.2) (s.1 + b.1, s.2 + b.2) ↔
      q ∈ ClosedSeg a b := by
  constructor
  · rintro ⟨t, ht0, ht1, hq⟩
    rw [segPoint_add] at hq
    refine ⟨t, ht0, ht1, Prod.ext ?_ ?_⟩
    · have := congrArg Prod.fst hq; dsimp at this; linarith
    · have := congrArg Prod.snd hq; dsimp at this; linarith
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨t, ht0, ht1, (segPoint_add s a b t).symm⟩

lemma disjoint_closedSeg_add (s a b c d : ℝ × ℝ)
    (h : Disjoint (ClosedSeg a b) (ClosedSeg c d)) :
    Disjoint (ClosedSeg (s.1 + a.1, s.2 + a.2) (s.1 + b.1, s.2 + b.2))
      (ClosedSeg (s.1 + c.1, s.2 + c.2) (s.1 + d.1, s.2 + d.2)) := by
  rw [Set.disjoint_left] at h ⊢
  intro p hp1 hp2
  let q : ℝ × ℝ := (p.1 - s.1, p.2 - s.2)
  have hpq : p = (s.1 + q.1, s.2 + q.2) := Prod.ext (by dsimp [q]; ring) (by dsimp [q]; ring)
  rw [hpq, mem_closedSeg_add_iff] at hp1 hp2
  exact h hp1 hp2

/-- Any spanning subgraph of a planar graph is planar. -/
theorem isPlanar_mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsPlanar G) :
    IsPlanar H := by
  rcases hG with ⟨p, hinj, hpt, hseg⟩
  exact ⟨p, hinj, fun u v w huv => hpt u v w (hle huv),
    fun u v x y huv hxy => hseg u v x y (hle huv) (hle hxy)⟩

/-- Planarity is preserved under graph isomorphism. -/
theorem isPlanar_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (hG : IsPlanar G) : IsPlanar H := by
  rcases hG with ⟨p, hinj, hpt, hseg⟩
  refine ⟨fun w => p (iso.symm w), ?_, ?_, ?_⟩
  · intro x y h; exact iso.symm.injective (hinj h)
  · intro u v w huv hwu hwv
    exact hpt (iso.symm u) (iso.symm v) (iso.symm w) (iso.symm.map_rel_iff.2 huv)
      (fun h => hwu (iso.symm.injective h)) (fun h => hwv (iso.symm.injective h))
  · intro u v x y huv hxy hux huy hvx hvy
    exact hseg (iso.symm u) (iso.symm v) (iso.symm x) (iso.symm y)
      (iso.symm.map_rel_iff.2 huv) (iso.symm.map_rel_iff.2 hxy)
      (fun h => hux (iso.symm.injective h)) (fun h => huy (iso.symm.injective h))
      (fun h => hvx (iso.symm.injective h)) (fun h => hvy (iso.symm.injective h))

/-- Padding a finite planar graph with isolated vertices along an embedding `e : V ↪ W`
preserves straight-line planarity in `ℝ²` (`SimpleGraph.map e`). -/
theorem isPlanar_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (e : V ↪ W) (hG : IsPlanar G) :
    IsPlanar (G.map e) := by
  classical
  rcases hG with ⟨p, hinj, hpt, hseg⟩
  -- Use `1 + ∑ |p v.1|` as a strict upper bound on `(p v).1`
  let M : ℝ := 1 + ∑ v : V, |(p v).1|
  have hM : ∀ v : V, (p v).1 < M := by
    intro v
    have h1 : (p v).1 ≤ |(p v).1| := le_abs_self _
    have h2 : |(p v).1| ≤ ∑ u : V, |(p u).1| :=
      Finset.single_le_sum (f := fun u : V => |(p u).1|) (fun u _ => abs_nonneg _) (Finset.mem_univ v)
    linarith
  let idxW : W → ℕ := fun w => (Fintype.equivFin W w).val
  have hidxW : Function.Injective idxW := fun a b h =>
    (Fintype.equivFin W).injective (Fin.ext h)
  -- Map `e v ↦ p v`, and isolated vertices `w ∉ range e ↦ (M + idxW w, 0)`
  let q : W → ℝ × ℝ := fun w =>
    if h : ∃ v : V, e v = w then p (Classical.choose h) else (M + (idxW w : ℝ), 0)
  have hq_e : ∀ v : V, q (e v) = p v := by
    intro v
    have hex : ∃ u : V, e u = e v := ⟨v, rfl⟩
    simp only [q, hex, ↓reduceDIte]
    have hc : e (Classical.choose hex) = e v := Classical.choose_spec hex
    rw [e.injective hc]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro w1 w2 heq
    by_cases h1 : ∃ v, e v = w1 <;> by_cases h2 : ∃ v, e v = w2
    · rcases h1 with ⟨v1, rfl⟩; rcases h2 with ⟨v2, rfl⟩
      rw [hq_e, hq_e] at heq; rw [hinj heq]
    · rcases h1 with ⟨v1, rfl⟩
      rw [hq_e] at heq
      simp only [q, h2, ↓reduceDIte] at heq
      have hfst := congrArg Prod.fst heq
      have hlt := hM v1
      have hnn : (0 : ℝ) ≤ (idxW w2 : ℝ) := Nat.cast_nonneg _
      linarith
    · rcases h2 with ⟨v2, rfl⟩
      rw [hq_e] at heq
      simp only [q, h1, ↓reduceDIte] at heq
      have hfst := congrArg Prod.fst heq
      have hlt := hM v2
      have hnn : (0 : ℝ) ≤ (idxW w1 : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [q, h1, h2, ↓reduceDIte] at heq
      have hfst := congrArg Prod.fst heq
      have hnat : (idxW w1 : ℝ) = (idxW w2 : ℝ) := by linarith
      exact hidxW (by exact_mod_cast hnat)
  · intro u v w huv hwu hwv
    rcases huv with ⟨_, a, b, hab, rfl, rfl⟩
    rw [hq_e, hq_e]
    by_cases hw : ∃ c, e c = w
    · rcases hw with ⟨c, rfl⟩
      rw [hq_e]
      exact hpt a b c hab (fun h => hwu (congrArg e h)) (fun h => hwv (congrArg e h))
    · simp only [q, hw, ↓reduceDIte]
      apply point_not_mem_seg_of_fst_gt
      · have := hM a; have : (0 : ℝ) ≤ (idxW w : ℝ) := Nat.cast_nonneg _; dsimp; linarith
      · have := hM b; have : (0 : ℝ) ≤ (idxW w : ℝ) := Nat.cast_nonneg _; dsimp; linarith
  · intro u v x y huv hxy hux huy hvx hvy
    rcases huv with ⟨_, a, b, hab, rfl, rfl⟩
    rcases hxy with ⟨_, c, d, hcd, rfl, rfl⟩
    rw [hq_e, hq_e, hq_e, hq_e]
    exact hseg a b c d hab hcd
      (fun h => hux (congrArg e h)) (fun h => huy (congrArg e h))
      (fun h => hvx (congrArg e h)) (fun h => hvy (congrArg e h))

/-! ### Part 2: Orthogonal Tile-Grid Straight-Line Planarity Theorem -/

/-- Predicate for a strict horizontal corridor bridge from cell `c1` (at `(cx, cy)`) to
cell `c2` (at `(cx + 1, cy)`) at shared interior height `p ∈ (B, M - B)`. -/
def IsHBridge {C : Type*} {V : C → Type*} (M B : ℤ) (cellPos : C → ℤ × ℤ) (loc : ∀ c, V c → ℤ × ℤ)
    (c1 c2 : C) (v1 : V c1) (v2 : V c2) : Prop :=
  (cellPos c2).1 = (cellPos c1).1 + 1 ∧ (cellPos c2).2 = (cellPos c1).2 ∧
  (loc c1 v1).1 = M - B ∧ (loc c2 v2).1 = B ∧
  (loc c1 v1).2 = (loc c2 v2).2 ∧ B < (loc c1 v1).2 ∧ (loc c1 v1).2 < M - B

/-- Predicate for a strict vertical corridor bridge from cell `c1` (at `(cx, cy)`) to
cell `c2` (at `(cx, cy + 1)`) at shared interior width `q ∈ (B, M - B)`. -/
def IsVBridge {C : Type*} {V : C → Type*} (M B : ℤ) (cellPos : C → ℤ × ℤ) (loc : ∀ c, V c → ℤ × ℤ)
    (c1 c2 : C) (v1 : V c1) (v2 : V c2) : Prop :=
  (cellPos c2).1 = (cellPos c1).1 ∧ (cellPos c2).2 = (cellPos c1).2 + 1 ∧
  (loc c1 v1).2 = M - B ∧ (loc c2 v2).2 = B ∧
  (loc c1 v1).1 = (loc c2 v2).1 ∧ B < (loc c1 v1).1 ∧ (loc c1 v1).1 < M - B

/-- A tile-grid assembly of internally straight-line planar graphs placed on `ℤ × ℤ` cells
and linked solely by horizontal/vertical interior corridor bridges. -/
structure TileGrid (C : Type*) (V : C → Type*) where
  M : ℤ
  B : ℤ
  hB : 0 < B
  hBM : 2 * B < M
  cellPos : C → ℤ × ℤ
  cellPos_inj : Function.Injective cellPos
  loc : ∀ c, V c → ℤ × ℤ
  loc_box : ∀ c (v : V c),
    B ≤ (loc c v).1 ∧ (loc c v).1 ≤ M - B ∧
    B ≤ (loc c v).2 ∧ (loc c v).2 ≤ M - B
  G : SimpleGraph (Σ c, V c)
  cell_embed : ∀ c,
    IsStraightLineEmbedding (G.comap (Sigma.mk c)) (fun v => intToReal (loc c v))
  inter_bridge : ∀ {c1 c2 : C} {v1 : V c1} {v2 : V c2},
    c1 ≠ c2 → G.Adj ⟨c1, v1⟩ ⟨c2, v2⟩ →
    IsHBridge M B cellPos loc c1 c2 v1 v2 ∨
    IsHBridge M B cellPos loc c2 c1 v2 v1 ∨
    IsVBridge M B cellPos loc c1 c2 v1 v2 ∨
    IsVBridge M B cellPos loc c2 c1 v2 v1

namespace TileGrid

variable {C : Type*} {V : C → Type*} (T : TileGrid C V)

/-- Global integer coordinates of vertex `⟨c, v⟩` in the tile grid. -/
def globInt (x : Σ c, V c) : ℤ × ℤ :=
  (T.M * (T.cellPos x.1).1 + (T.loc x.1 x.2).1,
   T.M * (T.cellPos x.1).2 + (T.loc x.1 x.2).2)

/-- Global `ℝ²` coordinates of vertex `⟨c, v⟩`. -/
def globReal (x : Σ c, V c) : ℝ × ℝ := intToReal (T.globInt x)

lemma globReal_eq_add (c : C) (v : V c) :
    T.globReal ⟨c, v⟩ =
      ((T.M * (T.cellPos c).1 : ℤ) + (intToReal (T.loc c v)).1,
       (T.M * (T.cellPos c).2 : ℤ) + (intToReal (T.loc c v)).2) := by
  unfold globReal globInt intToReal; ext <;> push_cast <;> rfl

lemma globInt_box (c : C) (v : V c) :
    T.M * (T.cellPos c).1 + T.B ≤ (T.globInt ⟨c, v⟩).1 ∧
    (T.globInt ⟨c, v⟩).1 ≤ T.M * (T.cellPos c).1 + (T.M - T.B) ∧
    T.M * (T.cellPos c).2 + T.B ≤ (T.globInt ⟨c, v⟩).2 ∧
    (T.globInt ⟨c, v⟩).2 ≤ T.M * (T.cellPos c).2 + (T.M - T.B) := by
  have hb := T.loc_box c v
  unfold globInt; dsimp; omega

lemma globInt_injective : Function.Injective T.globInt := by
  intro ⟨c1, v1⟩ ⟨c2, v2⟩ heq
  have hb1 := T.loc_box c1 v1
  have hb2 := T.loc_box c2 v2
  have hx : T.M * (T.cellPos c1).1 + (T.loc c1 v1).1 = T.M * (T.cellPos c2).1 + (T.loc c2 v2).1 :=
    congrArg Prod.fst heq
  have hy : T.M * (T.cellPos c1).2 + (T.loc c1 v1).2 = T.M * (T.cellPos c2).2 + (T.loc c2 v2).2 :=
    congrArg Prod.snd heq
  have hB := T.hB; have hBM := T.hBM
  have hcx : (T.cellPos c1).1 = (T.cellPos c2).1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (T.cellPos c1).1 + 1 ≤ (T.cellPos c2).1 := by omega
      nlinarith
    · have : (T.cellPos c2).1 + 1 ≤ (T.cellPos c1).1 := by omega
      nlinarith
  have hcy : (T.cellPos c1).2 = (T.cellPos c2).2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (T.cellPos c1).2 + 1 ≤ (T.cellPos c2).2 := by omega
      nlinarith
    · have : (T.cellPos c2).2 + 1 ≤ (T.cellPos c1).2 := by omega
      nlinarith
  have hc : c1 = c2 := T.cellPos_inj (Prod.ext hcx hcy)
  subst hc
  have hloc : T.loc c1 v1 = T.loc c1 v2 := Prod.ext (by linarith) (by linarith)
  have hv : v1 = v2 := (T.cell_embed c1).1 (congrArg intToReal hloc)
  subst hv; rfl

/-- Helper: strict integer x-separation implies segment disjointness. -/
private lemma seg_disj_int_fst {a b c d : ℤ × ℤ}
    (h1 : a.1 < c.1) (h2 : a.1 < d.1) (h3 : b.1 < c.1) (h4 : b.1 < d.1) :
    Disjoint (ClosedSeg (intToReal a) (intToReal b)) (ClosedSeg (intToReal c) (intToReal d)) :=
  seg_disjoint_of_fst_lt (by dsimp [intToReal]; exact_mod_cast h1)
    (by dsimp [intToReal]; exact_mod_cast h2)
    (by dsimp [intToReal]; exact_mod_cast h3)
    (by dsimp [intToReal]; exact_mod_cast h4)

/-- Helper: strict integer y-separation implies segment disjointness. -/
private lemma seg_disj_int_snd {a b c d : ℤ × ℤ}
    (h1 : a.2 < c.2) (h2 : a.2 < d.2) (h3 : b.2 < c.2) (h4 : b.2 < d.2) :
    Disjoint (ClosedSeg (intToReal a) (intToReal b)) (ClosedSeg (intToReal c) (intToReal d)) :=
  seg_disjoint_of_snd_lt (by dsimp [intToReal]; exact_mod_cast h1)
    (by dsimp [intToReal]; exact_mod_cast h2)
    (by dsimp [intToReal]; exact_mod_cast h3)
    (by dsimp [intToReal]; exact_mod_cast h4)

/-- Helper: any two distinct cells have strictly disjoint bounding boxes. -/
private lemma cells_disj {c1 c2 : C} (hne : c1 ≠ c2)
    (u1 v1 : V c1) (u2 v2 : V c2) :
    Disjoint (ClosedSeg (T.globReal ⟨c1, u1⟩) (T.globReal ⟨c1, v1⟩))
      (ClosedSeg (T.globReal ⟨c2, u2⟩) (T.globReal ⟨c2, v2⟩)) := by
  have hp : T.cellPos c1 ≠ T.cellPos c2 := fun h => hne (T.cellPos_inj h)
  have hB := T.hB; have hBM := T.hBM
  have bu1 := T.globInt_box c1 u1; have bv1 := T.globInt_box c1 v1
  have bu2 := T.globInt_box c2 u2; have bv2 := T.globInt_box c2 v2
  have hM0 : 0 ≤ T.M := by omega
  by_cases hx : (T.cellPos c1).1 = (T.cellPos c2).1
  · have hy : (T.cellPos c1).2 ≠ (T.cellPos c2).2 := fun h => hp (Prod.ext hx h)
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hstep : T.M * (T.cellPos c1).2 + T.M ≤ T.M * (T.cellPos c2).2 := by
        have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c1).2 + 1 ≤ (T.cellPos c2).2 by omega) hM0; linarith
      exact seg_disj_int_snd (by omega) (by omega) (by omega) (by omega)
    · have hstep : T.M * (T.cellPos c2).2 + T.M ≤ T.M * (T.cellPos c1).2 := by
        have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c2).2 + 1 ≤ (T.cellPos c1).2 by omega) hM0; linarith
      exact (seg_disj_int_snd (by omega) (by omega) (by omega) (by omega)).symm
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hstep : T.M * (T.cellPos c1).1 + T.M ≤ T.M * (T.cellPos c2).1 := by
        have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c1).1 + 1 ≤ (T.cellPos c2).1 by omega) hM0; linarith
      exact seg_disj_int_fst (by omega) (by omega) (by omega) (by omega)
    · have hstep : T.M * (T.cellPos c2).1 + T.M ≤ T.M * (T.cellPos c1).1 := by
        have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c2).1 + 1 ≤ (T.cellPos c1).1 by omega) hM0; linarith
      exact (seg_disj_int_fst (by omega) (by omega) (by omega) (by omega)).symm

/-- Helper: a third vertex never lies on an H-bridge segment. -/
private lemma point_not_on_hbridge {c1 c2 c3 : C} {v1 : V c1} {v2 : V c2} {w : V c3}
    (hb : IsHBridge T.M T.B T.cellPos T.loc c1 c2 v1 v2)
    (hw1 : (⟨c3, w⟩ : Σ c, V c) ≠ ⟨c1, v1⟩) (hw2 : (⟨c3, w⟩ : Σ c, V c) ≠ ⟨c2, v2⟩) :
    T.globReal ⟨c3, w⟩ ∉ ClosedSeg (T.globReal ⟨c1, v1⟩) (T.globReal ⟨c2, v2⟩) := by
  have hB := T.hB; have hBM := T.hBM
  have bw := T.globInt_box c3 w
  have hx1 : (T.globInt ⟨c1, v1⟩).1 = T.M * (T.cellPos c1).1 + (T.M - T.B) := by
    unfold globInt; dsimp; rw [hb.2.2.1]
  have hx2 : (T.globInt ⟨c2, v2⟩).1 = T.M * ((T.cellPos c1).1 + 1) + T.B := by
    unfold globInt; dsimp; rw [hb.1, hb.2.2.2.1]
  have hy1 : (T.globInt ⟨c1, v1⟩).2 = T.M * (T.cellPos c1).2 + (T.loc c1 v1).2 := rfl
  have hy2 : (T.globInt ⟨c2, v2⟩).2 = T.M * (T.cellPos c1).2 + (T.loc c1 v1).2 := by
    unfold globInt; dsimp; rw [hb.2.1, hb.2.2.2.2.1]
  -- If `y` differs, strictly separated in `y`
  by_cases hy : (T.globInt ⟨c3, w⟩).2 ≠ (T.globInt ⟨c1, v1⟩).2
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact point_not_mem_seg_of_snd_lt (by unfold globReal intToReal; dsimp; exact_mod_cast hlt)
        (by unfold globReal intToReal; dsimp; rw [hy2, ← hy1]; exact_mod_cast hlt)
    · exact point_not_mem_seg_of_snd_gt (by unfold globReal intToReal; dsimp; exact_mod_cast hgt)
        (by unfold globReal intToReal; dsimp; rw [hy2, ← hy1]; exact_mod_cast hgt)
  · push Not at hy
    -- Same `y`: check `x` against `[hx1, hx2]`
    by_cases hxlt : (T.globInt ⟨c3, w⟩).1 < (T.globInt ⟨c1, v1⟩).1
    · exact point_not_mem_seg_of_fst_lt (by unfold globReal intToReal; dsimp; exact_mod_cast hxlt)
        (by unfold globReal intToReal; dsimp; exact_mod_cast (show (T.globInt ⟨c3, w⟩).1 < (T.globInt ⟨c2, v2⟩).1 by nlinarith))
    · by_cases hxgt : (T.globInt ⟨c2, v2⟩).1 < (T.globInt ⟨c3, w⟩).1
      · exact point_not_mem_seg_of_fst_gt
          (by unfold globReal intToReal; dsimp; exact_mod_cast (show (T.globInt ⟨c1, v1⟩).1 < (T.globInt ⟨c3, w⟩).1 by nlinarith))
          (by unfold globReal intToReal; dsimp; exact_mod_cast hxgt)
      · -- `hx1 ≤ (globInt w).1 ≤ hx2` forces `(globInt w).1 = hx1` or `(globInt w).1 = hx2`!
        have hcase : (T.globInt ⟨c3, w⟩).1 = (T.globInt ⟨c1, v1⟩).1 ∨
            (T.globInt ⟨c3, w⟩).1 = (T.globInt ⟨c2, v2⟩).1 := by
          by_cases h1 : (T.cellPos c3).1 ≤ (T.cellPos c1).1
          · left
            have : T.M * (T.cellPos c3).1 ≤ T.M * (T.cellPos c1).1 := by nlinarith
            omega
          · right
            have : (T.cellPos c1).1 + 1 ≤ (T.cellPos c3).1 := by omega
            have : T.M * ((T.cellPos c1).1 + 1) ≤ T.M * (T.cellPos c3).1 := by nlinarith
            omega
        rcases hcase with hxeq | hxeq
        · exact absurd (T.globInt_injective (Prod.ext hxeq hy)) hw1
        · exact absurd (T.globInt_injective (Prod.ext hxeq (hy.trans (hy1.trans hy2.symm)))) hw2

/-- Helper: a third vertex never lies on a V-bridge segment. -/
private lemma point_not_on_vbridge {c1 c2 c3 : C} {v1 : V c1} {v2 : V c2} {w : V c3}
    (hb : IsVBridge T.M T.B T.cellPos T.loc c1 c2 v1 v2)
    (hw1 : (⟨c3, w⟩ : Σ c, V c) ≠ ⟨c1, v1⟩) (hw2 : (⟨c3, w⟩ : Σ c, V c) ≠ ⟨c2, v2⟩) :
    T.globReal ⟨c3, w⟩ ∉ ClosedSeg (T.globReal ⟨c1, v1⟩) (T.globReal ⟨c2, v2⟩) := by
  have hB := T.hB; have hBM := T.hBM
  have bw := T.globInt_box c3 w
  have hy1 : (T.globInt ⟨c1, v1⟩).2 = T.M * (T.cellPos c1).2 + (T.M - T.B) := by
    unfold globInt; dsimp; rw [hb.2.2.1]
  have hy2 : (T.globInt ⟨c2, v2⟩).2 = T.M * ((T.cellPos c1).2 + 1) + T.B := by
    unfold globInt; dsimp; rw [hb.2.1, hb.2.2.2.1]
  have hx1 : (T.globInt ⟨c1, v1⟩).1 = T.M * (T.cellPos c1).1 + (T.loc c1 v1).1 := rfl
  have hx2 : (T.globInt ⟨c2, v2⟩).1 = T.M * (T.cellPos c1).1 + (T.loc c1 v1).1 := by
    unfold globInt; dsimp; rw [hb.1, hb.2.2.2.2.1]
  by_cases hx : (T.globInt ⟨c3, w⟩).1 ≠ (T.globInt ⟨c1, v1⟩).1
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact point_not_mem_seg_of_fst_lt (by unfold globReal intToReal; dsimp; exact_mod_cast hlt)
        (by unfold globReal intToReal; dsimp; rw [hx2, ← hx1]; exact_mod_cast hlt)
    · exact point_not_mem_seg_of_fst_gt (by unfold globReal intToReal; dsimp; exact_mod_cast hgt)
        (by unfold globReal intToReal; dsimp; rw [hx2, ← hx1]; exact_mod_cast hgt)
  · push Not at hx
    by_cases hylt : (T.globInt ⟨c3, w⟩).2 < (T.globInt ⟨c1, v1⟩).2
    · exact point_not_mem_seg_of_snd_lt (by unfold globReal intToReal; dsimp; exact_mod_cast hylt)
        (by unfold globReal intToReal; dsimp; exact_mod_cast (show (T.globInt ⟨c3, w⟩).2 < (T.globInt ⟨c2, v2⟩).2 by nlinarith))
    · by_cases hygt : (T.globInt ⟨c2, v2⟩).2 < (T.globInt ⟨c3, w⟩).2
      · exact point_not_mem_seg_of_snd_gt
          (by unfold globReal intToReal; dsimp; exact_mod_cast (show (T.globInt ⟨c1, v1⟩).2 < (T.globInt ⟨c3, w⟩).2 by nlinarith))
          (by unfold globReal intToReal; dsimp; exact_mod_cast hygt)
      · have hcase : (T.globInt ⟨c3, w⟩).2 = (T.globInt ⟨c1, v1⟩).2 ∨
            (T.globInt ⟨c3, w⟩).2 = (T.globInt ⟨c2, v2⟩).2 := by
          by_cases h1 : (T.cellPos c3).2 ≤ (T.cellPos c1).2
          · left
            have : T.M * (T.cellPos c3).2 ≤ T.M * (T.cellPos c1).2 := by nlinarith
            omega
          · right
            have : (T.cellPos c1).2 + 1 ≤ (T.cellPos c3).2 := by omega
            have : T.M * ((T.cellPos c1).2 + 1) ≤ T.M * (T.cellPos c3).2 := by nlinarith
            omega
        rcases hcase with hyeq | hyeq
        · exact absurd (T.globInt_injective (Prod.ext hx hyeq)) hw1
        · exact absurd (T.globInt_injective (Prod.ext (hx.trans (hx1.trans hx2.symm)) hyeq)) hw2

/-- Helper: an intra-cell edge never intersects a vertex-disjoint H-bridge. -/
private lemma intra_disj_hbridge {c c1 c2 : C} {u v : V c} {v1 : V c1} {v2 : V c2}
    (hadj : T.G.Adj ⟨c, u⟩ ⟨c, v⟩)
    (hb : IsHBridge T.M T.B T.cellPos T.loc c1 c2 v1 v2)
    (hu1 : (⟨c, u⟩ : Σ c, V c) ≠ ⟨c1, v1⟩) (hu2 : (⟨c, u⟩ : Σ c, V c) ≠ ⟨c2, v2⟩)
    (hv1 : (⟨c, v⟩ : Σ c, V c) ≠ ⟨c1, v1⟩) (hv2 : (⟨c, v⟩ : Σ c, V c) ≠ ⟨c2, v2⟩) :
    Disjoint (ClosedSeg (T.globReal ⟨c, u⟩) (T.globReal ⟨c, v⟩))
      (ClosedSeg (T.globReal ⟨c1, v1⟩) (T.globReal ⟨c2, v2⟩)) := by
  have hB := T.hB; have hBM := T.hBM
  have bu := T.globInt_box c u; have bv := T.globInt_box c v
  have hx1 : (T.globInt ⟨c1, v1⟩).1 = T.M * (T.cellPos c1).1 + (T.M - T.B) := by
    unfold globInt; dsimp; rw [hb.2.2.1]
  have hx2 : (T.globInt ⟨c2, v2⟩).1 = T.M * ((T.cellPos c1).1 + 1) + T.B := by
    unfold globInt; dsimp; rw [hb.1, hb.2.2.2.1]
  have hy1 : (T.globInt ⟨c1, v1⟩).2 = T.M * (T.cellPos c1).2 + (T.loc c1 v1).2 := rfl
  have hy2 : (T.globInt ⟨c2, v2⟩).2 = T.M * (T.cellPos c1).2 + (T.loc c1 v1).2 := by
    unfold globInt; dsimp; rw [hb.2.1, hb.2.2.2.2.1]
  have hbp := hb.2.2.2.2.2
  by_cases hcy : (T.cellPos c).2 ≠ (T.cellPos c1).2
  · rcases lt_or_gt_of_ne hcy with hlt | hgt
    · have : (T.cellPos c).2 + 1 ≤ (T.cellPos c1).2 := by omega
      exact seg_disj_int_snd (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    · have : (T.cellPos c1).2 + 1 ≤ (T.cellPos c).2 := by omega
      exact (seg_disj_int_snd (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).symm
  · push Not at hcy
    have hM0 : 0 ≤ T.M := by omega
    have hMmul : T.M * ((T.cellPos c1).1 + 1) = T.M * (T.cellPos c1).1 + T.M := by ring
    by_cases hcx1 : (T.cellPos c).1 < (T.cellPos c1).1
    · have hstep : T.M * (T.cellPos c).1 + T.M ≤ T.M * (T.cellPos c1).1 := by
        have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c).1 + 1 ≤ (T.cellPos c1).1 by omega) hM0; linarith
      exact seg_disj_int_fst (by omega) (by omega) (by omega) (by omega)
    · by_cases hcx2 : (T.cellPos c1).1 + 1 < (T.cellPos c).1
      · have hstep : T.M * ((T.cellPos c1).1 + 1) + T.M ≤ T.M * (T.cellPos c).1 := by
          have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c1).1 + 2 ≤ (T.cellPos c).1 by omega) hM0; linarith
        exact (seg_disj_int_fst (by omega) (by omega) (by omega) (by omega)).symm
      · -- Either `c = c1` or `c = c2`: intersection can ONLY happen at `globReal ⟨c1, v1⟩` or `globReal ⟨c2, v2⟩`!
        rw [Set.disjoint_left]
        rintro q ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, hq⟩
        have hfst := congrArg Prod.fst hq
        have hsnd := congrArg Prod.snd hq
        dsimp [segPoint, globReal, intToReal] at hfst hsnd
        by_cases hcc1 : (T.cellPos c).1 = (T.cellPos c1).1
        · have hc_eq : c = c1 := T.cellPos_inj (Prod.ext hcc1 hcy)
          subst hc_eq
          have hL : (1 - s) * ((T.globInt ⟨c, u⟩).1 : ℝ) + s * ((T.globInt ⟨c, v⟩).1 : ℝ) ≤
              ((T.globInt ⟨c, v1⟩).1 : ℝ) := by
            have h1 : ((T.globInt ⟨c, u⟩).1 : ℝ) ≤ ((T.globInt ⟨c, v1⟩).1 : ℝ) := by exact_mod_cast (by omega : (T.globInt ⟨c, u⟩).1 ≤ (T.globInt ⟨c, v1⟩).1)
            have h2 : ((T.globInt ⟨c, v⟩).1 : ℝ) ≤ ((T.globInt ⟨c, v1⟩).1 : ℝ) := by exact_mod_cast (by omega : (T.globInt ⟨c, v⟩).1 ≤ (T.globInt ⟨c, v1⟩).1)
            nlinarith
          have hlt12 : ((T.globInt ⟨c, v1⟩).1 : ℝ) < ((T.globInt ⟨c2, v2⟩).1 : ℝ) := by
            exact_mod_cast (show (T.globInt ⟨c, v1⟩).1 < (T.globInt ⟨c2, v2⟩).1 by nlinarith)
          have htzero : t = 0 := by nlinarith
          subst htzero
          have hpt : T.globReal ⟨c, v1⟩ ∈ ClosedSeg (T.globReal ⟨c, u⟩) (T.globReal ⟨c, v⟩) := by
            refine ⟨s, hs0, hs1, ?_⟩
            rw [hq]; unfold segPoint; ext <;> ring
          rw [T.globReal_eq_add, T.globReal_eq_add, T.globReal_eq_add,
            mem_closedSeg_add_iff (((T.M * (T.cellPos c).1 : ℤ) : ℝ), ((T.M * (T.cellPos c).2 : ℤ) : ℝ))] at hpt
          exact (T.cell_embed c).2.1 u v v1 hadj (fun h => hu1 (by rw [h])) (fun h => hv1 (by rw [h])) hpt
        · have hcc2 : (T.cellPos c).1 = (T.cellPos c1).1 + 1 := by omega
          have hc_eq : c = c2 := T.cellPos_inj (Prod.ext (hcc2.trans hb.1.symm) (hcy.trans hb.2.1.symm))
          subst hc_eq
          have hR : ((T.globInt ⟨c, v2⟩).1 : ℝ) ≤
              (1 - s) * ((T.globInt ⟨c, u⟩).1 : ℝ) + s * ((T.globInt ⟨c, v⟩).1 : ℝ) := by
            have h1 : ((T.globInt ⟨c, v2⟩).1 : ℝ) ≤ ((T.globInt ⟨c, u⟩).1 : ℝ) := by
              exact_mod_cast (show (T.globInt ⟨c, v2⟩).1 ≤ (T.globInt ⟨c, u⟩).1 by rw [hx2, ← hb.1]; omega)
            have h2 : ((T.globInt ⟨c, v2⟩).1 : ℝ) ≤ ((T.globInt ⟨c, v⟩).1 : ℝ) := by
              exact_mod_cast (show (T.globInt ⟨c, v2⟩).1 ≤ (T.globInt ⟨c, v⟩).1 by rw [hx2, ← hb.1]; omega)
            nlinarith
          have hlt12 : ((T.globInt ⟨c1, v1⟩).1 : ℝ) < ((T.globInt ⟨c, v2⟩).1 : ℝ) := by
            exact_mod_cast (show (T.globInt ⟨c1, v1⟩).1 < (T.globInt ⟨c, v2⟩).1 by nlinarith)
          have htone : t = 1 := by nlinarith
          subst htone
          have hpt : T.globReal ⟨c, v2⟩ ∈ ClosedSeg (T.globReal ⟨c, u⟩) (T.globReal ⟨c, v⟩) := by
            refine ⟨s, hs0, hs1, ?_⟩
            rw [hq]; unfold segPoint; ext <;> ring
          rw [T.globReal_eq_add, T.globReal_eq_add, T.globReal_eq_add,
            mem_closedSeg_add_iff (((T.M * (T.cellPos c).1 : ℤ) : ℝ), ((T.M * (T.cellPos c).2 : ℤ) : ℝ))] at hpt
          exact (T.cell_embed c).2.1 u v v2 hadj (fun h => hu2 (by rw [h])) (fun h => hv2 (by rw [h])) hpt

/-- Helper: an intra-cell edge never intersects a vertex-disjoint V-bridge. -/
private lemma intra_disj_vbridge {c c1 c2 : C} {u v : V c} {v1 : V c1} {v2 : V c2}
    (hadj : T.G.Adj ⟨c, u⟩ ⟨c, v⟩)
    (hb : IsVBridge T.M T.B T.cellPos T.loc c1 c2 v1 v2)
    (hu1 : (⟨c, u⟩ : Σ c, V c) ≠ ⟨c1, v1⟩) (hu2 : (⟨c, u⟩ : Σ c, V c) ≠ ⟨c2, v2⟩)
    (hv1 : (⟨c, v⟩ : Σ c, V c) ≠ ⟨c1, v1⟩) (hv2 : (⟨c, v⟩ : Σ c, V c) ≠ ⟨c2, v2⟩) :
    Disjoint (ClosedSeg (T.globReal ⟨c, u⟩) (T.globReal ⟨c, v⟩))
      (ClosedSeg (T.globReal ⟨c1, v1⟩) (T.globReal ⟨c2, v2⟩)) := by
  have hB := T.hB; have hBM := T.hBM
  have bu := T.globInt_box c u; have bv := T.globInt_box c v
  have hy1 : (T.globInt ⟨c1, v1⟩).2 = T.M * (T.cellPos c1).2 + (T.M - T.B) := by
    unfold globInt; dsimp; rw [hb.2.2.1]
  have hy2 : (T.globInt ⟨c2, v2⟩).2 = T.M * ((T.cellPos c1).2 + 1) + T.B := by
    unfold globInt; dsimp; rw [hb.2.1, hb.2.2.2.1]
  have hx1 : (T.globInt ⟨c1, v1⟩).1 = T.M * (T.cellPos c1).1 + (T.loc c1 v1).1 := rfl
  have hx2 : (T.globInt ⟨c2, v2⟩).1 = T.M * (T.cellPos c1).1 + (T.loc c1 v1).1 := by
    unfold globInt; dsimp; rw [hb.1, hb.2.2.2.2.1]
  have hbp := hb.2.2.2.2.2
  by_cases hcx : (T.cellPos c).1 ≠ (T.cellPos c1).1
  · rcases lt_or_gt_of_ne hcx with hlt | hgt
    · have : (T.cellPos c).1 + 1 ≤ (T.cellPos c1).1 := by omega
      exact seg_disj_int_fst (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    · have : (T.cellPos c1).1 + 1 ≤ (T.cellPos c).1 := by omega
      exact (seg_disj_int_fst (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).symm
  · push Not at hcx
    have hM0 : 0 ≤ T.M := by omega
    have hMmul : T.M * ((T.cellPos c1).2 + 1) = T.M * (T.cellPos c1).2 + T.M := by ring
    by_cases hcy1 : (T.cellPos c).2 < (T.cellPos c1).2
    · have hstep : T.M * (T.cellPos c).2 + T.M ≤ T.M * (T.cellPos c1).2 := by
        have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c).2 + 1 ≤ (T.cellPos c1).2 by omega) hM0; linarith
      exact seg_disj_int_snd (by omega) (by omega) (by omega) (by omega)
    · by_cases hcy2 : (T.cellPos c1).2 + 1 < (T.cellPos c).2
      · have hstep : T.M * ((T.cellPos c1).2 + 1) + T.M ≤ T.M * (T.cellPos c).2 := by
          have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos c1).2 + 2 ≤ (T.cellPos c).2 by omega) hM0; linarith
        exact (seg_disj_int_snd (by omega) (by omega) (by omega) (by omega)).symm
      · rw [Set.disjoint_left]
        rintro q ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, hq⟩
        have hsnd := congrArg Prod.snd hq
        dsimp [segPoint, globReal, intToReal] at hsnd
        by_cases hcc1 : (T.cellPos c).2 = (T.cellPos c1).2
        · have hc_eq : c = c1 := T.cellPos_inj (Prod.ext hcx hcc1)
          subst hc_eq
          have hL : (1 - s) * ((T.globInt ⟨c, u⟩).2 : ℝ) + s * ((T.globInt ⟨c, v⟩).2 : ℝ) ≤
              ((T.globInt ⟨c, v1⟩).2 : ℝ) := by
            have h1 : ((T.globInt ⟨c, u⟩).2 : ℝ) ≤ ((T.globInt ⟨c, v1⟩).2 : ℝ) := by exact_mod_cast (by omega : (T.globInt ⟨c, u⟩).2 ≤ (T.globInt ⟨c, v1⟩).2)
            have h2 : ((T.globInt ⟨c, v⟩).2 : ℝ) ≤ ((T.globInt ⟨c, v1⟩).2 : ℝ) := by exact_mod_cast (by omega : (T.globInt ⟨c, v⟩).2 ≤ (T.globInt ⟨c, v1⟩).2)
            nlinarith
          have hlt12 : ((T.globInt ⟨c, v1⟩).2 : ℝ) < ((T.globInt ⟨c2, v2⟩).2 : ℝ) := by
            exact_mod_cast (show (T.globInt ⟨c, v1⟩).2 < (T.globInt ⟨c2, v2⟩).2 by nlinarith)
          have htzero : t = 0 := by nlinarith
          subst htzero
          have hpt : T.globReal ⟨c, v1⟩ ∈ ClosedSeg (T.globReal ⟨c, u⟩) (T.globReal ⟨c, v⟩) := by
            refine ⟨s, hs0, hs1, ?_⟩
            rw [hq]; unfold segPoint; ext <;> ring
          rw [T.globReal_eq_add, T.globReal_eq_add, T.globReal_eq_add,
            mem_closedSeg_add_iff (((T.M * (T.cellPos c).1 : ℤ) : ℝ), ((T.M * (T.cellPos c).2 : ℤ) : ℝ))] at hpt
          exact (T.cell_embed c).2.1 u v v1 hadj (fun h => hu1 (by rw [h])) (fun h => hv1 (by rw [h])) hpt
        · have hcc2 : (T.cellPos c).2 = (T.cellPos c1).2 + 1 := by omega
          have hc_eq : c = c2 := T.cellPos_inj (Prod.ext (hcx.trans hb.1.symm) (hcc2.trans hb.2.1.symm))
          subst hc_eq
          have hR : ((T.globInt ⟨c, v2⟩).2 : ℝ) ≤
              (1 - s) * ((T.globInt ⟨c, u⟩).2 : ℝ) + s * ((T.globInt ⟨c, v⟩).2 : ℝ) := by
            have h1 : ((T.globInt ⟨c, v2⟩).2 : ℝ) ≤ ((T.globInt ⟨c, u⟩).2 : ℝ) := by
              exact_mod_cast (show (T.globInt ⟨c, v2⟩).2 ≤ (T.globInt ⟨c, u⟩).2 by rw [hy2, ← hb.2.1]; omega)
            have h2 : ((T.globInt ⟨c, v2⟩).2 : ℝ) ≤ ((T.globInt ⟨c, v⟩).2 : ℝ) := by
              exact_mod_cast (show (T.globInt ⟨c, v2⟩).2 ≤ (T.globInt ⟨c, v⟩).2 by rw [hy2, ← hb.2.1]; omega)
            nlinarith
          have hlt12 : ((T.globInt ⟨c1, v1⟩).2 : ℝ) < ((T.globInt ⟨c, v2⟩).2 : ℝ) := by
            exact_mod_cast (show (T.globInt ⟨c1, v1⟩).2 < (T.globInt ⟨c, v2⟩).2 by nlinarith)
          have htone : t = 1 := by nlinarith
          subst htone
          have hpt : T.globReal ⟨c, v2⟩ ∈ ClosedSeg (T.globReal ⟨c, u⟩) (T.globReal ⟨c, v⟩) := by
            refine ⟨s, hs0, hs1, ?_⟩
            rw [hq]; unfold segPoint; ext <;> ring
          rw [T.globReal_eq_add, T.globReal_eq_add, T.globReal_eq_add,
            mem_closedSeg_add_iff (((T.M * (T.cellPos c).1 : ℤ) : ℝ), ((T.M * (T.cellPos c).2 : ℤ) : ℝ))] at hpt
          exact (T.cell_embed c).2.1 u v v2 hadj (fun h => hu2 (by rw [h])) (fun h => hv2 (by rw [h])) hpt

/-- Helper: two vertex-disjoint H-bridges are strictly disjoint. -/
private lemma hbridge_disj_hbridge {a1 a2 b1 b2 : C} {u1 : V a1} {u2 : V a2} {v1 : V b1} {v2 : V b2}
    (ha : IsHBridge T.M T.B T.cellPos T.loc a1 a2 u1 u2)
    (hb : IsHBridge T.M T.B T.cellPos T.loc b1 b2 v1 v2)
    (h11 : (⟨a1, u1⟩ : Σ c, V c) ≠ ⟨b1, v1⟩) :
    Disjoint (ClosedSeg (T.globReal ⟨a1, u1⟩) (T.globReal ⟨a2, u2⟩))
      (ClosedSeg (T.globReal ⟨b1, v1⟩) (T.globReal ⟨b2, v2⟩)) := by
  have hB := T.hB; have hBM := T.hBM
  have hxa1 : (T.globInt ⟨a1, u1⟩).1 = T.M * (T.cellPos a1).1 + (T.M - T.B) := by unfold globInt; dsimp; rw [ha.2.2.1]
  have hxa2 : (T.globInt ⟨a2, u2⟩).1 = T.M * ((T.cellPos a1).1 + 1) + T.B := by unfold globInt; dsimp; rw [ha.1, ha.2.2.2.1]
  have hxb1 : (T.globInt ⟨b1, v1⟩).1 = T.M * (T.cellPos b1).1 + (T.M - T.B) := by unfold globInt; dsimp; rw [hb.2.2.1]
  have hxb2 : (T.globInt ⟨b2, v2⟩).1 = T.M * ((T.cellPos b1).1 + 1) + T.B := by unfold globInt; dsimp; rw [hb.1, hb.2.2.2.1]
  have hya1 : (T.globInt ⟨a1, u1⟩).2 = T.M * (T.cellPos a1).2 + (T.loc a1 u1).2 := rfl
  have hya2 : (T.globInt ⟨a2, u2⟩).2 = T.M * (T.cellPos a1).2 + (T.loc a1 u1).2 := by unfold globInt; dsimp; rw [ha.2.1, ha.2.2.2.2.1]
  have hyb1 : (T.globInt ⟨b1, v1⟩).2 = T.M * (T.cellPos b1).2 + (T.loc b1 v1).2 := rfl
  have hyb2 : (T.globInt ⟨b2, v2⟩).2 = T.M * (T.cellPos b1).2 + (T.loc b1 v1).2 := by unfold globInt; dsimp; rw [hb.2.1, hb.2.2.2.2.1]
  have hap := ha.2.2.2.2.2; have hbp := hb.2.2.2.2.2
  by_cases hcy : (T.cellPos a1).2 ≠ (T.cellPos b1).2
  · rcases lt_or_gt_of_ne hcy with hlt | hgt
    · have : (T.cellPos a1).2 + 1 ≤ (T.cellPos b1).2 := by omega
      exact seg_disj_int_snd (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    · have : (T.cellPos b1).2 + 1 ≤ (T.cellPos a1).2 := by omega
      exact (seg_disj_int_snd (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).symm
  · push Not at hcy
    have hM0 : 0 ≤ T.M := by omega
    by_cases hcx : (T.cellPos a1).1 ≠ (T.cellPos b1).1
    · rcases lt_or_gt_of_ne hcx with hlt | hgt
      · have hstep : T.M * (T.cellPos a1).1 + T.M ≤ T.M * (T.cellPos b1).1 := by
          have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos a1).1 + 1 ≤ (T.cellPos b1).1 by omega) hM0; linarith
        exact seg_disj_int_fst (by linarith) (by linarith) (by linarith) (by linarith)
      · have hstep : T.M * (T.cellPos b1).1 + T.M ≤ T.M * (T.cellPos a1).1 := by
          have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos b1).1 + 1 ≤ (T.cellPos a1).1 by omega) hM0; linarith
        exact (seg_disj_int_fst (by linarith) (by linarith) (by linarith) (by linarith)).symm
    · push Not at hcx
      have heqc : a1 = b1 := T.cellPos_inj (Prod.ext hcx hcy)
      subst heqc
      have hne_y : (T.loc a1 u1).2 ≠ (T.loc a1 v1).2 := by
        intro heqy
        have hloc : T.loc a1 u1 = T.loc a1 v1 := Prod.ext (ha.2.2.1.trans hb.2.2.1.symm) heqy
        have hv : u1 = v1 := (T.cell_embed a1).1 (congrArg intToReal hloc)
        exact h11 (by rw [hv])
      rcases lt_or_gt_of_ne hne_y with hlt | hgt
      · exact seg_disj_int_snd (by omega) (by omega) (by omega) (by omega)
      · exact (seg_disj_int_snd (by omega) (by omega) (by omega) (by omega)).symm

/-- Helper: two vertex-disjoint V-bridges are strictly disjoint. -/
private lemma vbridge_disj_vbridge {a1 a2 b1 b2 : C} {u1 : V a1} {u2 : V a2} {v1 : V b1} {v2 : V b2}
    (ha : IsVBridge T.M T.B T.cellPos T.loc a1 a2 u1 u2)
    (hb : IsVBridge T.M T.B T.cellPos T.loc b1 b2 v1 v2)
    (h11 : (⟨a1, u1⟩ : Σ c, V c) ≠ ⟨b1, v1⟩) :
    Disjoint (ClosedSeg (T.globReal ⟨a1, u1⟩) (T.globReal ⟨a2, u2⟩))
      (ClosedSeg (T.globReal ⟨b1, v1⟩) (T.globReal ⟨b2, v2⟩)) := by
  have hB := T.hB; have hBM := T.hBM
  have hya1 : (T.globInt ⟨a1, u1⟩).2 = T.M * (T.cellPos a1).2 + (T.M - T.B) := by unfold globInt; dsimp; rw [ha.2.2.1]
  have hya2 : (T.globInt ⟨a2, u2⟩).2 = T.M * ((T.cellPos a1).2 + 1) + T.B := by unfold globInt; dsimp; rw [ha.2.1, ha.2.2.2.1]
  have hyb1 : (T.globInt ⟨b1, v1⟩).2 = T.M * (T.cellPos b1).2 + (T.M - T.B) := by unfold globInt; dsimp; rw [hb.2.2.1]
  have hyb2 : (T.globInt ⟨b2, v2⟩).2 = T.M * ((T.cellPos b1).2 + 1) + T.B := by unfold globInt; dsimp; rw [hb.2.1, hb.2.2.2.1]
  have hxa1 : (T.globInt ⟨a1, u1⟩).1 = T.M * (T.cellPos a1).1 + (T.loc a1 u1).1 := rfl
  have hxa2 : (T.globInt ⟨a2, u2⟩).1 = T.M * (T.cellPos a1).1 + (T.loc a1 u1).1 := by unfold globInt; dsimp; rw [ha.1, ha.2.2.2.2.1]
  have hxb1 : (T.globInt ⟨b1, v1⟩).1 = T.M * (T.cellPos b1).1 + (T.loc b1 v1).1 := rfl
  have hxb2 : (T.globInt ⟨b2, v2⟩).1 = T.M * (T.cellPos b1).1 + (T.loc b1 v1).1 := by unfold globInt; dsimp; rw [hb.1, hb.2.2.2.2.1]
  have hap := ha.2.2.2.2.2; have hbp := hb.2.2.2.2.2
  by_cases hcx : (T.cellPos a1).1 ≠ (T.cellPos b1).1
  · rcases lt_or_gt_of_ne hcx with hlt | hgt
    · have : (T.cellPos a1).1 + 1 ≤ (T.cellPos b1).1 := by omega
      exact seg_disj_int_fst (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    · have : (T.cellPos b1).1 + 1 ≤ (T.cellPos a1).1 := by omega
      exact (seg_disj_int_fst (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).symm
  · push Not at hcx
    have hM0 : 0 ≤ T.M := by omega
    by_cases hcy : (T.cellPos a1).2 ≠ (T.cellPos b1).2
    · rcases lt_or_gt_of_ne hcy with hlt | hgt
      · have hstep : T.M * (T.cellPos a1).2 + T.M ≤ T.M * (T.cellPos b1).2 := by
          have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos a1).2 + 1 ≤ (T.cellPos b1).2 by omega) hM0; linarith
        exact seg_disj_int_snd (by linarith) (by linarith) (by linarith) (by linarith)
      · have hstep : T.M * (T.cellPos b1).2 + T.M ≤ T.M * (T.cellPos a1).2 := by
          have := Int.mul_le_mul_of_nonneg_left (show (T.cellPos b1).2 + 1 ≤ (T.cellPos a1).2 by omega) hM0; linarith
        exact (seg_disj_int_snd (by linarith) (by linarith) (by linarith) (by linarith)).symm
    · push Not at hcy
      have heqc : a1 = b1 := T.cellPos_inj (Prod.ext hcx hcy)
      subst heqc
      have hne_x : (T.loc a1 u1).1 ≠ (T.loc a1 v1).1 := by
        intro heqx
        have hloc : T.loc a1 u1 = T.loc a1 v1 := Prod.ext heqx (ha.2.2.1.trans hb.2.2.1.symm)
        have hv : u1 = v1 := (T.cell_embed a1).1 (congrArg intToReal hloc)
        exact h11 (by rw [hv])
      rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · exact seg_disj_int_fst (by omega) (by omega) (by omega) (by omega)
      · exact (seg_disj_int_fst (by omega) (by omega) (by omega) (by omega)).symm

/-- Helper: ANY H-bridge and ANY V-bridge are ALWAYS strictly disjoint! -/
private lemma hbridge_disj_vbridge {a1 a2 b1 b2 : C} {u1 : V a1} {u2 : V a2} {v1 : V b1} {v2 : V b2}
    (ha : IsHBridge T.M T.B T.cellPos T.loc a1 a2 u1 u2)
    (hb : IsVBridge T.M T.B T.cellPos T.loc b1 b2 v1 v2) :
    Disjoint (ClosedSeg (T.globReal ⟨a1, u1⟩) (T.globReal ⟨a2, u2⟩))
      (ClosedSeg (T.globReal ⟨b1, v1⟩) (T.globReal ⟨b2, v2⟩)) := by
  have hB := T.hB; have hBM := T.hBM
  have hxa1 : (T.globInt ⟨a1, u1⟩).1 = T.M * (T.cellPos a1).1 + (T.M - T.B) := by unfold globInt; dsimp; rw [ha.2.2.1]
  have hxa2 : (T.globInt ⟨a2, u2⟩).1 = T.M * ((T.cellPos a1).1 + 1) + T.B := by unfold globInt; dsimp; rw [ha.1, ha.2.2.2.1]
  have hxb1 : (T.globInt ⟨b1, v1⟩).1 = T.M * (T.cellPos b1).1 + (T.loc b1 v1).1 := rfl
  have hxb2 : (T.globInt ⟨b2, v2⟩).1 = T.M * (T.cellPos b1).1 + (T.loc b1 v1).1 := by unfold globInt; dsimp; rw [hb.1, hb.2.2.2.2.1]
  have hbp := hb.2.2.2.2.2
  by_cases hle : (T.cellPos b1).1 ≤ (T.cellPos a1).1
  · have : T.M * (T.cellPos b1).1 ≤ T.M * (T.cellPos a1).1 := by nlinarith
    exact (seg_disj_int_fst (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).symm
  · have : (T.cellPos a1).1 + 1 ≤ (T.cellPos b1).1 := by omega
    have : T.M * ((T.cellPos a1).1 + 1) ≤ T.M * (T.cellPos b1).1 := by nlinarith
    exact seg_disj_int_fst (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

/-- **Master Tile-Grid Straight-Line Planarity Theorem**: every `TileGrid` assembly admits
a genuine straight-line planar embedding in `ℝ²` (`PlanarEmbed.IsPlanar T.G`)! -/
theorem isPlanar : IsPlanar T.G := by
  refine ⟨T.globReal, intToReal_injective.comp T.globInt_injective, ?_, ?_⟩
  · -- Condition 2: no third vertex on any edge
    intro ⟨c1, v1⟩ ⟨c2, v2⟩ ⟨c3, w⟩ hadj hw1 hw2
    by_cases hcc : c1 = c2
    · subst hcc
      by_cases hc3 : c3 = c1
      · subst hc3
        let sh : ℝ × ℝ := (((T.M * (T.cellPos c3).1 : ℤ) : ℝ), ((T.M * (T.cellPos c3).2 : ℤ) : ℝ))
        rw [T.globReal_eq_add, T.globReal_eq_add, T.globReal_eq_add]
        change (sh.1 + (intToReal (T.loc c3 w)).1, sh.2 + (intToReal (T.loc c3 w)).2) ∉
          ClosedSeg (sh.1 + (intToReal (T.loc c3 v1)).1, sh.2 + (intToReal (T.loc c3 v1)).2)
            (sh.1 + (intToReal (T.loc c3 v2)).1, sh.2 + (intToReal (T.loc c3 v2)).2)
        rw [mem_closedSeg_add_iff]
        exact (T.cell_embed c3).2.1 v1 v2 w hadj (fun h => hw1 (by rw [h])) (fun h => hw2 (by rw [h]))
      · have hd := T.cells_disj hc3 w w v1 v2
        intro hmem
        have hwself : T.globReal ⟨c3, w⟩ ∈ ClosedSeg (T.globReal ⟨c3, w⟩) (T.globReal ⟨c3, w⟩) :=
          ⟨0, le_rfl, zero_le_one, by unfold segPoint; ext <;> ring⟩
        exact Set.disjoint_left.1 hd hwself hmem
    · rcases T.inter_bridge hcc hadj with hb | hb | hb | hb
      · exact T.point_not_on_hbridge hb hw1 hw2
      · rw [closedSeg_symm]; exact T.point_not_on_hbridge hb hw2 hw1
      · exact T.point_not_on_vbridge hb hw1 hw2
      · rw [closedSeg_symm]; exact T.point_not_on_vbridge hb hw2 hw1
  · -- Condition 3: every two vertex-disjoint edges have disjoint closed segments
    intro ⟨a1, u1⟩ ⟨a2, u2⟩ ⟨b1, v1⟩ ⟨b2, v2⟩ ha hb h11 h12 h21 h22
    by_cases ha_eq : a1 = a2 <;> by_cases hb_eq : b1 = b2
    · -- Intra vs Intra
      subst ha_eq; subst hb_eq
      by_cases hab : a1 = b1
      · subst hab
        let sh : ℝ × ℝ := (((T.M * (T.cellPos a1).1 : ℤ) : ℝ), ((T.M * (T.cellPos a1).2 : ℤ) : ℝ))
        rw [T.globReal_eq_add, T.globReal_eq_add, T.globReal_eq_add, T.globReal_eq_add]
        exact disjoint_closedSeg_add sh _ _ _ _
          ((T.cell_embed a1).2.2 u1 u2 v1 v2 ha hb
            (fun h => h11 (by rw [h])) (fun h => h12 (by rw [h]))
            (fun h => h21 (by rw [h])) (fun h => h22 (by rw [h])))
      · exact T.cells_disj hab u1 u2 v1 v2
    · -- Intra vs Bridge
      subst ha_eq
      rcases T.inter_bridge hb_eq hb with hbr | hbr | hbr | hbr
      · exact T.intra_disj_hbridge ha hbr h11 h12 h21 h22
      · rw [closedSeg_symm (T.globReal ⟨b1, v1⟩)]
        exact T.intra_disj_hbridge ha hbr h12 h11 h22 h21
      · exact T.intra_disj_vbridge ha hbr h11 h12 h21 h22
      · rw [closedSeg_symm (T.globReal ⟨b1, v1⟩)]
        exact T.intra_disj_vbridge ha hbr h12 h11 h22 h21
    · -- Bridge vs Intra
      subst hb_eq
      rcases T.inter_bridge ha_eq ha with hbr | hbr | hbr | hbr
      · exact (T.intra_disj_hbridge hb hbr h11.symm h21.symm h12.symm h22.symm).symm
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩)]
        exact (T.intra_disj_hbridge hb hbr h21.symm h11.symm h22.symm h12.symm).symm
      · exact (T.intra_disj_vbridge hb hbr h11.symm h21.symm h12.symm h22.symm).symm
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩)]
        exact (T.intra_disj_vbridge hb hbr h21.symm h11.symm h22.symm h12.symm).symm
    · -- Bridge vs Bridge
      rcases T.inter_bridge ha_eq ha with hba | hba | hba | hba <;>
      rcases T.inter_bridge hb_eq hb with hbb | hbb | hbb | hbb
      · exact T.hbridge_disj_hbridge hba hbb h11
      · rw [closedSeg_symm (T.globReal ⟨b1, v1⟩)]; exact T.hbridge_disj_hbridge hba hbb h12
      · exact T.hbridge_disj_vbridge hba hbb
      · rw [closedSeg_symm (T.globReal ⟨b1, v1⟩)]; exact T.hbridge_disj_vbridge hba hbb
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩)]; exact T.hbridge_disj_hbridge hba hbb h21
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩), closedSeg_symm (T.globReal ⟨b1, v1⟩)]
        exact T.hbridge_disj_hbridge hba hbb h22
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩)]; exact T.hbridge_disj_vbridge hba hbb
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩), closedSeg_symm (T.globReal ⟨b1, v1⟩)]
        exact T.hbridge_disj_vbridge hba hbb
      · exact (T.hbridge_disj_vbridge hbb hba).symm
      · rw [closedSeg_symm (T.globReal ⟨b1, v1⟩)]; exact (T.hbridge_disj_vbridge hbb hba).symm
      · exact T.vbridge_disj_vbridge hba hbb h11
      · rw [closedSeg_symm (T.globReal ⟨b1, v1⟩)]; exact T.vbridge_disj_vbridge hba hbb h12
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩)]; exact (T.hbridge_disj_vbridge hbb hba).symm
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩), closedSeg_symm (T.globReal ⟨b1, v1⟩)]
        exact (T.hbridge_disj_vbridge hbb hba).symm
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩)]; exact T.vbridge_disj_vbridge hba hbb h21
      · rw [closedSeg_symm (T.globReal ⟨a1, u1⟩), closedSeg_symm (T.globReal ⟨b1, v1⟩)]
        exact T.vbridge_disj_vbridge hba hbb h22

end TileGrid

end PlanarTileGrid

end FracDenom
