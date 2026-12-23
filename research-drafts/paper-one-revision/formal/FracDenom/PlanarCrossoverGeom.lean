/-
Geometric foundations for general `X_25` + skinny-diamond planarization
(`Proposition~\ref{planar-crossover}` and `Proposition~\ref{walsh-planar}(b)`):

1. `x25BoxCoords`: explicit integer straight-line coordinates for `X_25` inside the closed
   L¹-diamond `|x| + |y| ≤ 1000`, placing the four outer terminals at the exact four corners
   `0 = (1000, 0)`, `1 = (0, 1000)`, `2 = (-1000, 0)`, `3 = (0, -1000)` and all 21 internal
   vertices strictly inside `|x| + |y| ≤ 900 < 1000`.
2. `affBox_isStraightLine`: any invertible affine image `q + ε (u w₁ + v w₂)` of `x25BoxCoords`
   is a straight-line planar embedding of `X_25`.
3. `exists_distSq_pos_segs`: positive distance between any two disjoint closed segments in `ℝ²`
   (by compactness of `[0, 1] × [0, 1]`).
4. `cone_disjoint_of_dot_lt`: purely algebraic cone-disjointness of skinny `δ`-diamonds meeting
   at a shared vertex along distinct rays (zero trigonometry!).
5. `exists_pt_avoiding_lines`: every open disk `B(c, r)` in `ℝ²` contains a point avoiding any
   finite union of lines (via a 10-line parabola quadratic-root bound).
6. `GeneralDrawing` and `localGraph_generalDrawing`: turns ANY `M`-local micro-graph `G` over a
   planar macro-graph `M` of bounded degree `≤ D_M` (with `O(1)` vertices per macro-node,
   local triangle tables, and an intra-node veto edge `(a, b)`) into a `GeneralDrawing (G ⊔ edge a b)`
   with `O(|V_M|)` crossings, `(a, b)` uncrossed, and every table triangle uncrossed!
-/
import FracDenom.PlanarCrossover
import FracDenom.PlanarDeg4Embed

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FracDenom

open PlanarEmbed PlanarCrossover PlanarDeg4Embed

namespace PlanarCrossoverGeom

/-! ### Part 1: Diamond-box straight-line coordinates for `X_25` -/

/-- Integer straight-line coordinates for `X_25` inside `|x| + |y| ≤ 1000`, with outer terminals
at the four corners `(1000, 0), (0, 1000), (-1000, 0), (0, -1000)` and all 21 non-terminals
strictly inside `|x| + |y| ≤ 900 < 1000`. -/
def x25BoxCoords : Fin 25 → ℤ × ℤ
  | ⟨0, _⟩  => (1000, 0)
  | ⟨1, _⟩  => (0, 1000)
  | ⟨2, _⟩  => (-1000, 0)
  | ⟨3, _⟩  => (0, -1000)
  | ⟨4, _⟩  => (320, -364)
  | ⟨5, _⟩  => (312, -22)
  | ⟨6, _⟩  => (64, 327)
  | ⟨7, _⟩  => (-49, -336)
  | ⟨8, _⟩  => (-323, 42)
  | ⟨9, _⟩  => (-345, 342)
  | ⟨10, _⟩ => (18, 16)
  | ⟨11, _⟩ => (450, 450)
  | ⟨12, _⟩ => (-450, -450)
  | ⟨13, _⟩ => (600, -300)
  | ⟨14, _⟩ => (300, -600)
  | ⟨15, _⟩ => (-300, 600)
  | ⟨16, _⟩ => (-600, 300)
  | ⟨17, _⟩ => (232, -624)
  | ⟨18, _⟩ => (377, -508)
  | ⟨19, _⟩ => (143, -263)
  | ⟨20, _⟩ => (157, -90)
  | ⟨21, _⟩ => (-53, 177)
  | ⟨22, _⟩ => (-241, 187)
  | ⟨23, _⟩ => (-617, 241)
  | ⟨24, _⟩ => (-506, 380)
  | ⟨_ + 25, h⟩ => absurd h (by omega)

private lemma x25EdgesFin_cov :
    ∀ u v : Fin 25, x25Graph.Adj u v → (u, v) ∈ x25EdgesFin ∨ (v, u) ∈ x25EdgesFin := by
  have h : (List.finRange 25).all (fun u =>
      (List.finRange 25).all (fun v =>
        !(x25Adj u v) || x25EdgesFin.elem (u, v) || x25EdgesFin.elem (v, u))) = true := by
    decide
  intro u v huv
  have h1 := List.all_eq_true.1 h u (List.mem_finRange u)
  have h2 := List.all_eq_true.1 h1 v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_true_eq] at h2
  rcases h2 with (hfalse | hmem) | hmem
  · exact False.elim (Bool.false_ne_true (hfalse.symm.trans huv))
  · exact Or.inl hmem
  · exact Or.inr hmem

private lemma x25Box_intCheck :
    checkIntEmbedding x25EdgesFin x25BoxCoords = true := by
  decide

lemma x25Box_embed :
    IsStraightLineEmbedding x25Graph (fun v => intToReal (x25BoxCoords v)) :=
  isStraightLineEmbedding_of_intCheck x25EdgesFin x25BoxCoords x25EdgesFin_cov x25Box_intCheck

/-- Normalized coordinates `x25Unit u ∈ [-1, 1]²` with `|x| + |y| ≤ 1`, strictly `≤ 9/10` on `4..24`. -/
noncomputable def x25Unit (u : Fin 25) : ℝ × ℝ :=
  (((x25BoxCoords u).1 : ℝ) / 1000, ((x25BoxCoords u).2 : ℝ) / 1000)

lemma x25Unit_terminals :
    x25Unit 0 = (1, 0) ∧ x25Unit 1 = (0, 1) ∧ x25Unit 2 = (-1, 0) ∧ x25Unit 3 = (0, -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold x25Unit x25BoxCoords; ext <;> norm_num)

lemma x25Unit_l1_le (u : Fin 25) :
    |(x25Unit u).1| + |(x25Unit u).2| ≤ 1 := by
  have h : ∀ v : Fin 25, |(x25BoxCoords v).1| + |(x25BoxCoords v).2| ≤ 1000 := by decide
  have hv := h u
  unfold x25Unit; dsimp only
  rw [abs_div, abs_div, show |(1000 : ℝ)| = 1000 by norm_num, ← add_div, div_le_one (by norm_num)]
  exact_mod_cast hv

lemma x25Unit_nonterm_l1 (u : Fin 25) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ 2) (h3 : u ≠ 3) :
    |(x25Unit u).1| + |(x25Unit u).2| ≤ (9 : ℝ) / 10 := by
  have h : ∀ v : Fin 25, 4 ≤ v.val → |(x25BoxCoords v).1| + |(x25BoxCoords v).2| ≤ 900 := by decide
  have hu4 : 4 ≤ u.val := by
    rcases u with ⟨u, hu⟩
    have : u ≠ 0 := fun e => h0 (Fin.ext e)
    have : u ≠ 1 := fun e => h1 (Fin.ext e)
    have : u ≠ 2 := fun e => h2 (Fin.ext e)
    have : u ≠ 3 := fun e => h3 (Fin.ext e)
    omega
  have hv := h u hu4
  unfold x25Unit; dsimp only
  rw [abs_div, abs_div, show |(1000 : ℝ)| = 1000 by norm_num, ← add_div]
  have hvR : (|(x25BoxCoords u).1| : ℝ) + (|(x25BoxCoords u).2| : ℝ) ≤ 900 := by exact_mod_cast hv
  have h1' : (|((x25BoxCoords u).1 : ℝ)|) = ((|(x25BoxCoords u).1| : ℤ) : ℝ) := by exact_mod_cast rfl
  have h2' : (|((x25BoxCoords u).2 : ℝ)|) = ((|(x25BoxCoords u).2| : ℤ) : ℝ) := by exact_mod_cast rfl
  linarith

/-- Affine map placing the unit diamond `[-1, 1]²` at center `q` with scale `ε > 0` and axes `w1, w2`. -/
noncomputable def affBox (q : ℝ × ℝ) (ε : ℝ) (w1 w2 : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + ε * (p.1 * w1.1 + p.2 * w2.1), q.2 + ε * (p.1 * w1.2 + p.2 * w2.2))

lemma affBox_segPoint (q : ℝ × ℝ) (ε : ℝ) (w1 w2 a b : ℝ × ℝ) (t : ℝ) :
    affBox q ε w1 w2 (segPoint a b t) = segPoint (affBox q ε w1 w2 a) (affBox q ε w1 w2 b) t := by
  unfold affBox segPoint; ext <;> ring

lemma affBox_injective {q : ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) {w1 w2 : ℝ × ℝ}
    (hdet : w1.1 * w2.2 - w1.2 * w2.1 ≠ 0) :
    Function.Injective (affBox q ε w1 w2) := by
  intro a b hab
  have hx := congrArg Prod.fst hab; have hy := congrArg Prod.snd hab
  dsimp only [affBox] at hx hy
  have h1 : (a.1 - b.1) * w1.1 + (a.2 - b.2) * w2.1 = 0 := by
    have : ε * ((a.1 - b.1) * w1.1 + (a.2 - b.2) * w2.1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hε
  have h2 : (a.1 - b.1) * w1.2 + (a.2 - b.2) * w2.2 = 0 := by
    have : ε * ((a.1 - b.1) * w1.2 + (a.2 - b.2) * w2.2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hε
  have ha1 : (a.1 - b.1) * (w1.1 * w2.2 - w1.2 * w2.1) = 0 := by linear_combination w2.2 * h1 - w2.1 * h2
  have ha2 : (a.2 - b.2) * (w1.1 * w2.2 - w1.2 * w2.1) = 0 := by linear_combination -w1.2 * h1 + w1.1 * h2
  ext
  · linarith [(mul_eq_zero.1 ha1).resolve_right hdet]
  · linarith [(mul_eq_zero.1 ha2).resolve_right hdet]

/-- Every invertible affine image of `x25Unit` is a straight-line planar embedding of `x25Graph`! -/
lemma affBox_x25_embed {q : ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) {w1 w2 : ℝ × ℝ}
    (hdet : w1.1 * w2.2 - w1.2 * w2.1 ≠ 0) :
    IsStraightLineEmbedding x25Graph (fun u => affBox q ε w1 w2 (x25Unit u)) := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p => affBox q ε w1 w2 (p.1 / 1000, p.2 / 1000)
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have h := affBox_injective hε hdet hab
    ext
    · have := congrArg Prod.fst h; dsimp at this; linarith
    · have := congrArg Prod.snd h; dsimp at this; linarith
  have hψ_seg : ∀ a b t, segPoint (ψ a) (ψ b) t = ψ (segPoint a b t) := by
    intro a b t; unfold ψ affBox segPoint; ext <;> ring
  have hψ_mem : ∀ a b p, ψ p ∈ ClosedSeg (ψ a) (ψ b) ↔ p ∈ ClosedSeg a b := by
    intro a b p; constructor
    · rintro ⟨t, ht0, ht1, hp⟩; rw [hψ_seg] at hp; exact ⟨t, ht0, ht1, hψ_inj hp⟩
    · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ht0, ht1, (hψ_seg a b t).symm⟩
  have hpt : ∀ u : Fin 25, affBox q ε w1 w2 (x25Unit u) = ψ (intToReal (x25BoxCoords u)) := fun _ => rfl
  have hsurj : ∀ r : ℝ × ℝ, ∃ p : ℝ × ℝ, ψ p = r := by
    intro r
    let dx := (r.1 - q.1) / ε
    let dy := (r.2 - q.2) / ε
    let det := w1.1 * w2.2 - w1.2 * w2.1
    refine ⟨(1000 * (dx * w2.2 - dy * w2.1) / det, 1000 * (w1.1 * dy - w1.2 * dx) / det), ?_⟩
    unfold ψ affBox; dsimp only [dx, dy]
    have hdet_ne : det ≠ 0 := hdet
    ext <;> (dsimp only; field_simp [hε, hdet_ne]; dsimp only [det]; ring)
  refine ⟨?_, ?_, ?_⟩
  · intro u v h; dsimp only at h; rw [hpt, hpt] at h; exact x25Box_embed.1 (hψ_inj h)
  · intro u v w huv hwu hwv
    dsimp only; rw [hpt, hpt, hpt, hψ_mem]; exact x25Box_embed.2.1 u v w huv hwu hwv
  · intro u v x y huv hxy hux huy hvx hvy
    dsimp only; rw [hpt, hpt, hpt, hpt, Set.disjoint_left]
    intro r hr1 hr2
    obtain ⟨p, rfl⟩ := hsurj r
    rw [hψ_mem] at hr1 hr2
    exact Set.disjoint_left.1 (x25Box_embed.2.2 u v x y huv hxy hux huy hvx hvy) hr1 hr2

/-! ### Part 2: Compact positive segment-distance & purely algebraic cone disjointness -/

/-- Any two disjoint closed segments in `ℝ²` have a strictly positive squared distance separating them! -/
lemma exists_distSq_pos_segs {a b c d : ℝ × ℝ}
    (hdisj : Disjoint (ClosedSeg a b) (ClosedSeg c d)) :
    ∃ δ > 0, ∀ p ∈ ClosedSeg a b, ∀ q ∈ ClosedSeg c d, δ ≤ distSq p q := by
  have hcs : ∀ u v : ℝ × ℝ, (u.1 * v.2 - u.2 * v.1) ^ 2 ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
    intro u v; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  let D : ℝ := (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)
  by_cases hD : D ≠ 0
  · -- Non-parallel segments: unique line intersection `(s0, t0) ∉ [0, 1]²`.
    let s0 : ℝ := ((c.1 - a.1) * (d.2 - c.2) - (c.2 - a.2) * (d.1 - c.1)) / D
    let t0 : ℝ := ((c.1 - a.1) * (b.2 - a.2) - (c.2 - a.2) * (b.1 - a.1)) / D
    have hnot : ¬ (0 ≤ s0 ∧ s0 ≤ 1 ∧ 0 ≤ t0 ∧ t0 ≤ 1) := by
      rintro ⟨hs0, hs1, ht0, ht1⟩
      have heq : segPoint a b s0 = segPoint c d t0 := by
        unfold segPoint; dsimp only [s0, t0]
        ext <;> (dsimp only; field_simp [hD]; dsimp only [D]; ring)
      exact Set.disjoint_left.1 hdisj ⟨s0, hs0, hs1, rfl⟩ ⟨t0, ht0, ht1, heq⟩
    have hcd_pos : 0 < distSq c d := by
      apply distSq_pos_of_ne; intro heq; apply hD; dsimp only [D]; rw [heq]; ring
    have hab_pos : 0 < distSq a b := by
      apply distSq_pos_of_ne; intro heq; apply hD; dsimp only [D]; rw [heq]; ring
    have hcross_cd : ∀ s t : ℝ,
        ((segPoint a b s).1 - (segPoint c d t).1) * (d.2 - c.2) -
        ((segPoint a b s).2 - (segPoint c d t).2) * (d.1 - c.1) = (s - s0) * D := by
      intro s t; unfold segPoint; dsimp only [s0]; field_simp [hD]; dsimp only [D]; ring
    have hcross_ab : ∀ s t : ℝ,
        ((segPoint a b s).1 - (segPoint c d t).1) * (b.2 - a.2) -
        ((segPoint a b s).2 - (segPoint c d t).2) * (b.1 - a.1) = (t - t0) * D := by
      intro s t; unfold segPoint; dsimp only [t0]; field_simp [hD]; dsimp only [D]; ring
    have hcases : s0 < 0 ∨ 1 < s0 ∨ t0 < 0 ∨ 1 < t0 := by
      by_contra hc; push Not at hc; exact hnot ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    rcases hcases with hs | hs | ht | ht
    · refine ⟨(s0 * D) ^ 2 / distSq c d, div_pos (sq_pos_of_ne_zero (mul_ne_zero hs.ne hD)) hcd_pos, ?_⟩
      rintro _ ⟨s, hs0, _, rfl⟩ _ ⟨t, _, _, rfl⟩
      rw [div_le_iff₀ hcd_pos]
      have h1 := hcs ((segPoint a b s).1 - (segPoint c d t).1, (segPoint a b s).2 - (segPoint c d t).2)
        (d.1 - c.1, d.2 - c.2)
      dsimp only at h1; rw [hcross_cd] at h1
      have h2 : (s0 * D) ^ 2 ≤ ((s - s0) * D) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg D)
      have h3 : distSq (segPoint a b s) (segPoint c d t) * distSq c d =
          (((segPoint a b s).1 - (segPoint c d t).1) ^ 2 + ((segPoint a b s).2 - (segPoint c d t).2) ^ 2) *
          ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2) := by unfold distSq; ring
      linarith
    · refine ⟨((1 - s0) * D) ^ 2 / distSq c d, div_pos (sq_pos_of_ne_zero (mul_ne_zero (by linarith) hD)) hcd_pos, ?_⟩
      rintro _ ⟨s, _, hs1, rfl⟩ _ ⟨t, _, _, rfl⟩
      rw [div_le_iff₀ hcd_pos]
      have h1 := hcs ((segPoint a b s).1 - (segPoint c d t).1, (segPoint a b s).2 - (segPoint c d t).2)
        (d.1 - c.1, d.2 - c.2)
      dsimp only at h1; rw [hcross_cd] at h1
      have h2 : ((1 - s0) * D) ^ 2 ≤ ((s - s0) * D) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg D)
      have h3 : distSq (segPoint a b s) (segPoint c d t) * distSq c d =
          (((segPoint a b s).1 - (segPoint c d t).1) ^ 2 + ((segPoint a b s).2 - (segPoint c d t).2) ^ 2) *
          ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2) := by unfold distSq; ring
      linarith
    · refine ⟨(t0 * D) ^ 2 / distSq a b, div_pos (sq_pos_of_ne_zero (mul_ne_zero ht.ne hD)) hab_pos, ?_⟩
      rintro _ ⟨s, _, _, rfl⟩ _ ⟨t, ht0, _, rfl⟩
      rw [div_le_iff₀ hab_pos]
      have h1 := hcs ((segPoint a b s).1 - (segPoint c d t).1, (segPoint a b s).2 - (segPoint c d t).2)
        (b.1 - a.1, b.2 - a.2)
      dsimp only at h1; rw [hcross_ab] at h1
      have h2 : (t0 * D) ^ 2 ≤ ((t - t0) * D) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg D)
      have h3 : distSq (segPoint a b s) (segPoint c d t) * distSq a b =
          (((segPoint a b s).1 - (segPoint c d t).1) ^ 2 + ((segPoint a b s).2 - (segPoint c d t).2) ^ 2) *
          ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by unfold distSq; ring
      linarith
    · refine ⟨((t0 - 1) * D) ^ 2 / distSq a b, div_pos (sq_pos_of_ne_zero (mul_ne_zero (by linarith) hD)) hab_pos, ?_⟩
      rintro _ ⟨s, _, _, rfl⟩ _ ⟨t, _, ht1, rfl⟩
      rw [div_le_iff₀ hab_pos]
      have h1 := hcs ((segPoint a b s).1 - (segPoint c d t).1, (segPoint a b s).2 - (segPoint c d t).2)
        (b.1 - a.1, b.2 - a.2)
      dsimp only at h1; rw [hcross_ab] at h1
      have h2 : ((t0 - 1) * D) ^ 2 ≤ ((t - t0) * D) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg D)
      have h3 : distSq (segPoint a b s) (segPoint c d t) * distSq a b =
          (((segPoint a b s).1 - (segPoint c d t).1) ^ 2 + ((segPoint a b s).2 - (segPoint c d t).2) ^ 2) *
          ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by unfold distSq; ring
      linarith
  · -- Parallel segments (`D = 0`).
    push Not at hD
    have hpar_aux : ∀ {a1 b1 c1 d1 : ℝ × ℝ},
        Disjoint (ClosedSeg a1 b1) (ClosedSeg c1 d1) →
        (b1.1 - a1.1) * (d1.2 - c1.2) - (b1.2 - a1.2) * (d1.1 - c1.1) = 0 →
        a1 ≠ b1 →
        ∃ δ > 0, ∀ p ∈ ClosedSeg a1 b1, ∀ q ∈ ClosedSeg c1 d1, δ ≤ distSq p q := by
      intro a1 b1 c1 d1 hd hpar hne
      have hab_pos : 0 < distSq a1 b1 := distSq_pos_of_ne hne
      by_cases hcr : crossR a1 b1 c1 ≠ 0
      · refine ⟨(crossR a1 b1 c1) ^ 2 / distSq a1 b1, by positivity, ?_⟩
        rintro _ ⟨s, _, _, rfl⟩ _ ⟨t, _, _, rfl⟩
        rw [div_le_iff₀ hab_pos]
        have h1 := hcs ((segPoint a1 b1 s).1 - (segPoint c1 d1 t).1, (segPoint a1 b1 s).2 - (segPoint c1 d1 t).2)
          (b1.1 - a1.1, b1.2 - a1.2)
        dsimp only at h1
        have h2 : ((segPoint a1 b1 s).1 - (segPoint c1 d1 t).1) * (b1.2 - a1.2) -
            ((segPoint a1 b1 s).2 - (segPoint c1 d1 t).2) * (b1.1 - a1.1) = crossR a1 b1 c1 := by
          unfold segPoint crossR; linear_combination t * hpar
        rw [h2] at h1
        have h3 : distSq (segPoint a1 b1 s) (segPoint c1 d1 t) * distSq a1 b1 =
            (((segPoint a1 b1 s).1 - (segPoint c1 d1 t).1) ^ 2 + ((segPoint a1 b1 s).2 - (segPoint c1 d1 t).2) ^ 2) *
            ((b1.1 - a1.1) ^ 2 + (b1.2 - a1.2) ^ 2) := by unfold distSq; ring
        linarith
      · push Not at hcr
        let L := distSq a1 b1
        let tc := ((c1.1 - a1.1) * (b1.1 - a1.1) + (c1.2 - a1.2) * (b1.2 - a1.2)) / L
        let td := ((d1.1 - a1.1) * (b1.1 - a1.1) + (d1.2 - a1.2) * (b1.2 - a1.2)) / L
        have hc_on : c1 = segPoint a1 b1 tc := by
          unfold segPoint; dsimp only [tc, L]; unfold crossR at hcr
          have hL : distSq a1 b1 ≠ 0 := hab_pos.ne'
          ext
          · dsimp only; field_simp [hL]; unfold distSq; linear_combination -(b1.2 - a1.2) * hcr
          · dsimp only; field_simp [hL]; unfold distSq; linear_combination (b1.1 - a1.1) * hcr
        have hcr_d : crossR a1 b1 d1 = 0 := by
          unfold crossR at hcr ⊢; linear_combination hcr + hpar
        have hd_on : d1 = segPoint a1 b1 td := by
          unfold segPoint; dsimp only [td, L]; unfold crossR at hcr_d
          have hL : distSq a1 b1 ≠ 0 := hab_pos.ne'
          ext
          · dsimp only; field_simp [hL]; unfold distSq; linear_combination -(b1.2 - a1.2) * hcr_d
          · dsimp only; field_simp [hL]; unfold distSq; linear_combination (b1.1 - a1.1) * hcr_d
        have hseg_q : ∀ t : ℝ, segPoint c1 d1 t = segPoint a1 b1 ((1 - t) * tc + t * td) := by
          intro t; rw [hc_on, hd_on]; unfold segPoint; ext <;> ring
        have hdisj_I : max tc td < 0 ∨ 1 < min tc td := by
          by_contra hc; push Not at hc
          rcases hc with ⟨hge0, hle1⟩
          -- Intervals `[0, 1]` and `[min tc td, max tc td]` overlap!
          let m0 := max 0 (min tc td)
          have hm0_0 : 0 ≤ m0 := le_max_left _ _
          have hm0_1 : m0 ≤ 1 := max_le zero_le_one hle1
          have hm0_lo : min tc td ≤ m0 := le_max_right _ _
          have hm0_hi : m0 ≤ max tc td := max_le hge0 (min_le_max)
          have hex_t : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * tc + t * td = m0 := by
            by_cases htd : tc = td
            · refine ⟨0, le_rfl, zero_le_one, ?_⟩
              have : min tc td = tc := by simp [htd]
              have : max tc td = tc := by simp [htd]
              linarith
            · refine ⟨(m0 - tc) / (td - tc), ?_, ?_, ?_⟩
              · by_cases hlt : tc < td
                · rw [div_nonneg_iff]; left; constructor
                  · have : min tc td = tc := min_eq_left hlt.le; linarith
                  · linarith
                · have hgt : td < tc := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm htd)
                  rw [div_nonneg_iff]; right; constructor
                  · have : max tc td = tc := max_eq_left hgt.le; linarith
                  · linarith
              · by_cases hlt : tc < td
                · rw [div_le_one (by linarith)]
                  have : max tc td = td := max_eq_right hlt.le; linarith
                · have hgt : td < tc := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm htd)
                  rw [div_le_iff_of_neg (by linarith)]
                  have : min tc td = td := min_eq_right hgt.le; linarith
              · have hne' : td - tc ≠ 0 := sub_ne_zero.2 (Ne.symm htd)
                field_simp [hne']; ring
          obtain ⟨t, ht0, ht1, ht_eq⟩ := hex_t
          exact Set.disjoint_left.1 hd ⟨m0, hm0_0, hm0_1, rfl⟩
            ⟨t, ht0, ht1, by rw [hseg_q, ht_eq]⟩
        rcases hdisj_I with hlt0 | hgt1
        · refine ⟨(max tc td) ^ 2 * distSq a1 b1, mul_pos (sq_pos_of_ne_zero hlt0.ne) hab_pos, ?_⟩
          rintro _ ⟨s, hs0, _, rfl⟩ _ ⟨t, ht0, ht1, rfl⟩
          rw [hseg_q]
          have htau : (1 - t) * tc + t * td ≤ max tc td := by
            have h1 := le_max_left tc td; have h2 := le_max_right tc td; nlinarith
          have hdist : distSq (segPoint a1 b1 s) (segPoint a1 b1 ((1 - t) * tc + t * td)) =
              (s - ((1 - t) * tc + t * td)) ^ 2 * distSq a1 b1 := by
            unfold distSq segPoint; ring
          rw [hdist]; exact mul_le_mul_of_nonneg_right (by nlinarith) hab_pos.le
        · refine ⟨(min tc td - 1) ^ 2 * distSq a1 b1, mul_pos (sq_pos_of_ne_zero (by linarith)) hab_pos, ?_⟩
          rintro _ ⟨s, _, hs1, rfl⟩ _ ⟨t, ht0, ht1, rfl⟩
          rw [hseg_q]
          have htau : min tc td ≤ (1 - t) * tc + t * td := by
            have h1 := min_le_left tc td; have h2 := min_le_right tc td; nlinarith
          have hdist : distSq (segPoint a1 b1 s) (segPoint a1 b1 ((1 - t) * tc + t * td)) =
              (s - ((1 - t) * tc + t * td)) ^ 2 * distSq a1 b1 := by
            unfold distSq segPoint; ring
          rw [hdist]; exact mul_le_mul_of_nonneg_right (by nlinarith) hab_pos.le
    by_cases hab : a ≠ b
    · exact hpar_aux hdisj hD hab
    · push Not at hab
      by_cases hcd : c ≠ d
      · obtain ⟨δ, hδ, h⟩ := hpar_aux hdisj.symm (by linear_combination -hD) hcd
        exact ⟨δ, hδ, fun p hp q hq => by rw [distSq_symm]; exact h q hq p hp⟩
      · push Not at hcd
        have hac : a ≠ c := fun h => Set.disjoint_left.1 hdisj
          ⟨0, le_rfl, zero_le_one, by subst hab; unfold segPoint; ext <;> ring⟩
          ⟨0, le_rfl, zero_le_one, by subst hcd; rw [h]; unfold segPoint; ext <;> ring⟩
        refine ⟨distSq a c, distSq_pos_of_ne hac, ?_⟩
        rintro _ ⟨s, _, _, rfl⟩ _ ⟨t, _, _, rfl⟩
        subst hab; subst hcd
        have h1 : segPoint a a s = a := by unfold segPoint; ext <;> ring
        have h2 : segPoint c c t = c := by unfold segPoint; ext <;> ring
        rw [h1, h2]

/-- **Purely algebraic cone disjointness** (zero trigonometry!): two narrow cones around distinct
unit directions `e1 ≠ e2` with half-aperture `α` satisfying `2 * α + α ^ 2 < 1 - dot(e1, e2)`
intersect ONLY at the origin `(0, 0)`! -/
lemma cone_disjoint_of_dot_lt {e1 e2 : ℝ × ℝ}
    (he1 : e1.1 ^ 2 + e1.2 ^ 2 = 1) (he2 : e2.1 ^ 2 + e2.2 ^ 2 = 1)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : 2 * α + α ^ 2 < 1 - (e1.1 * e2.1 + e1.2 * e2.2))
    {ξ1 η1 ξ2 η2 : ℝ} (hξ1 : 0 ≤ ξ1) (hξ2 : 0 ≤ ξ2)
    (hη1 : |η1| ≤ α * ξ1) (hη2 : |η2| ≤ α * ξ2)
    (heq : (ξ1 * e1.1 - η1 * e1.2, ξ1 * e1.2 + η1 * e1.1) =
           (ξ2 * e2.1 - η2 * e2.2, ξ2 * e2.2 + η2 * e2.1)) :
    ξ1 = 0 ∧ η1 = 0 ∧ ξ2 = 0 ∧ η2 = 0 := by
  have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
  dsimp only at hx hy
  have hnorm : ξ1 ^ 2 + η1 ^ 2 = ξ2 ^ 2 + η2 ^ 2 := by
    have h1 : (ξ1 * e1.1 - η1 * e1.2) ^ 2 + (ξ1 * e1.2 + η1 * e1.1) ^ 2 =
        (ξ2 * e2.1 - η2 * e2.2) ^ 2 + (ξ2 * e2.2 + η2 * e2.1) ^ 2 := by rw [hx, hy]
    nlinarith
  have hcs1 : |e1.1 * (-e2.2) + e1.2 * e2.1| ≤ 1 := by
    rw [abs_le]
    have hsq : (e1.1 * (-e2.2) + e1.2 * e2.1) ^ 2 ≤ 1 := by
      have : (e1.1 * (-e2.2) + e1.2 * e2.1) ^ 2 + (e1.1 * e2.1 + e1.2 * e2.2) ^ 2 =
          (e1.1 ^ 2 + e1.2 ^ 2) * (e2.1 ^ 2 + e2.2 ^ 2) := by ring
      nlinarith
    constructor <;> nlinarith
  have hcs2 : |(-e1.2) * e2.1 + e1.1 * e2.2| ≤ 1 := by
    rw [abs_le]
    have hsq : ((-e1.2) * e2.1 + e1.1 * e2.2) ^ 2 ≤ 1 := by
      have : ((-e1.2) * e2.1 + e1.1 * e2.2) ^ 2 + (e1.1 * e2.1 + e1.2 * e2.2) ^ 2 =
          (e1.1 ^ 2 + e1.2 ^ 2) * (e2.1 ^ 2 + e2.2 ^ 2) := by ring
      nlinarith
    constructor <;> nlinarith
  have hcs3 : |(-e1.2) * (-e2.2) + e1.1 * e2.1| ≤ 1 := by
    rw [abs_le]
    have hsq : ((-e1.2) * (-e2.2) + e1.1 * e2.1) ^ 2 ≤ 1 := by
      have : ((-e1.2) * (-e2.2) + e1.1 * e2.1) ^ 2 + (e1.1 * (-e2.2) + e1.2 * e2.1) ^ 2 =
          (e1.1 ^ 2 + e1.2 ^ 2) * (e2.1 ^ 2 + e2.2 ^ 2) := by ring
      nlinarith
    constructor <;> nlinarith
  have hdot : ξ1 ^ 2 + η1 ^ 2 =
      ξ1 * ξ2 * (e1.1 * e2.1 + e1.2 * e2.2) +
      ξ1 * η2 * (e1.1 * (-e2.2) + e1.2 * e2.1) +
      η1 * ξ2 * ((-e1.2) * e2.1 + e1.1 * e2.2) +
      η1 * η2 * ((-e1.2) * (-e2.2) + e1.1 * e2.1) := by
    have h1 : (ξ1 * e1.1 - η1 * e1.2) * (ξ1 * e1.1 - η1 * e1.2) +
              (ξ1 * e1.2 + η1 * e1.1) * (ξ1 * e1.2 + η1 * e1.1) =
              (ξ1 * e1.1 - η1 * e1.2) * (ξ2 * e2.1 - η2 * e2.2) +
              (ξ1 * e1.2 + η1 * e1.1) * (ξ2 * e2.2 + η2 * e2.1) := by rw [hx, hy]
    nlinarith
  have ht1 : ξ1 * η2 * (e1.1 * (-e2.2) + e1.2 * e2.1) ≤ α * ξ1 * ξ2 := by
    have h1 : |ξ1 * η2 * (e1.1 * (-e2.2) + e1.2 * e2.1)| ≤ α * ξ1 * ξ2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hξ1]
      calc ξ1 * |η2| * |e1.1 * (-e2.2) + e1.2 * e2.1|
          ≤ ξ1 * (α * ξ2) * 1 := by
            have hle1 : ξ1 * |η2| ≤ ξ1 * (α * ξ2) := mul_le_mul_of_nonneg_left hη2 hξ1
            exact mul_le_mul hle1 hcs1 (abs_nonneg _) (by positivity)
        _ = α * ξ1 * ξ2 := by ring
    exact (le_abs_self _).trans h1
  have ht2 : η1 * ξ2 * ((-e1.2) * e2.1 + e1.1 * e2.2) ≤ α * ξ1 * ξ2 := by
    have h1 : |η1 * ξ2 * ((-e1.2) * e2.1 + e1.1 * e2.2)| ≤ α * ξ1 * ξ2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hξ2]
      calc |η1| * ξ2 * |(-e1.2) * e2.1 + e1.1 * e2.2|
          ≤ (α * ξ1) * ξ2 * 1 := by
            have hle1 : |η1| * ξ2 ≤ (α * ξ1) * ξ2 := mul_le_mul_of_nonneg_right hη1 hξ2
            exact mul_le_mul hle1 hcs2 (abs_nonneg _) (by positivity)
        _ = α * ξ1 * ξ2 := by ring
    exact (le_abs_self _).trans h1
  have ht3 : η1 * η2 * ((-e1.2) * (-e2.2) + e1.1 * e2.1) ≤ α ^ 2 * ξ1 * ξ2 := by
    have h1 : |η1 * η2 * ((-e1.2) * (-e2.2) + e1.1 * e2.1)| ≤ α ^ 2 * ξ1 * ξ2 := by
      rw [abs_mul, abs_mul]
      calc |η1| * |η2| * |(-e1.2) * (-e2.2) + e1.1 * e2.1|
          ≤ (α * ξ1) * (α * ξ2) * 1 := by
            have hle1 : |η1| * |η2| ≤ (α * ξ1) * (α * ξ2) :=
              mul_le_mul hη1 hη2 (abs_nonneg _) (by positivity)
            exact mul_le_mul hle1 hcs3 (abs_nonneg _) (by positivity)
        _ = α ^ 2 * ξ1 * ξ2 := by ring
    exact (le_abs_self _).trans h1
  have hbound : ξ1 ^ 2 + η1 ^ 2 ≤ ((e1.1 * e2.1 + e1.2 * e2.2) + 2 * α + α ^ 2) * (ξ1 * ξ2) := by
    linarith
  have hprod : ξ1 * ξ2 ≤ ξ1 ^ 2 + η1 ^ 2 := by
    nlinarith [sq_nonneg (ξ1 - ξ2), sq_nonneg η1, sq_nonneg η2]
  have hzero : ξ1 ^ 2 + η1 ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ξ1 ^ 2 + η1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hcoeff : (e1.1 * e2.1 + e1.2 * e2.2) + 2 * α + α ^ 2 < 1 := by linarith
    have : ((e1.1 * e2.1 + e1.2 * e2.2) + 2 * α + α ^ 2) * (ξ1 * ξ2) < ξ1 ^ 2 + η1 ^ 2 := by
      rcases le_or_gt ((e1.1 * e2.1 + e1.2 * e2.2) + 2 * α + α ^ 2) 0 with hle0 | hgt0
      · have : ((e1.1 * e2.1 + e1.2 * e2.2) + 2 * α + α ^ 2) * (ξ1 * ξ2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (mul_nonneg hξ1 hξ2)
        linarith
      · calc ((e1.1 * e2.1 + e1.2 * e2.2) + 2 * α + α ^ 2) * (ξ1 * ξ2)
            ≤ ((e1.1 * e2.1 + e1.2 * e2.2) + 2 * α + α ^ 2) * (ξ1 ^ 2 + η1 ^ 2) :=
              mul_le_mul_of_nonneg_left hprod (le_of_lt hgt0)
          _ < 1 * (ξ1 ^ 2 + η1 ^ 2) := mul_lt_mul_of_pos_right hcoeff hpos
          _ = ξ1 ^ 2 + η1 ^ 2 := one_mul _
    linarith
  have hξ1z : ξ1 = 0 := by nlinarith [sq_nonneg ξ1, sq_nonneg η1]
  have hη1z : η1 = 0 := by nlinarith [sq_nonneg ξ1, sq_nonneg η1]
  have hξ2z : ξ2 = 0 := by nlinarith [sq_nonneg ξ2, sq_nonneg η2]
  have hη2z : η2 = 0 := by nlinarith [sq_nonneg ξ2, sq_nonneg η2]
  exact ⟨hξ1z, hη1z, hξ2z, hη2z⟩

/-! ### Part 3: Parabola line-avoidance & general-position drawings -/

/-- A nontrivial affine line `{p : ℝ × ℝ | a * p.1 + b * p.2 = d}` (`(a, b) ≠ (0, 0)`) meets
the parabola `t ↦ (c.1 + t * r / 2, c.2 + t^2 * r / 2)` in at most 2 values of `t : ℝ`. -/
lemma parabola_line_roots_le_two {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    {a b d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ s : Finset ℝ, ∀ t : ℝ,
      a * (c.1 + t * r / 2) + b * (c.2 + t ^ 2 * r / 2) = d → t ∈ s := by
  let A : ℝ := b * r / 2
  let B : ℝ := a * r / 2
  let C : ℝ := a * c.1 + b * c.2 - d
  have hquad : ∀ t : ℝ, a * (c.1 + t * r / 2) + b * (c.2 + t ^ 2 * r / 2) = d ↔
      A * t ^ 2 + B * t + C = 0 := fun t => by
    dsimp only [A, B, C]; constructor <;> intro h <;> linarith
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.2 hb)
    have hB : B ≠ 0 := by dsimp [B]; exact div_ne_zero (mul_ne_zero ha hr.ne') (by norm_num)
    refine ⟨{-C / B}, fun t ht => ?_⟩
    rw [hquad] at ht
    have hA : A = 0 := by simp [A, hb]
    rw [hA, zero_mul, zero_add] at ht
    simp only [Finset.mem_singleton]
    have : B * t = -C := by linarith
    exact eq_div_of_mul_eq hB (by linarith)
  · have hA : A ≠ 0 := div_ne_zero (mul_ne_zero hb hr.ne') (by norm_num)
    let disc : ℝ := B ^ 2 - 4 * A * C
    refine ⟨{(-B + Real.sqrt disc) / (2 * A), (-B - Real.sqrt disc) / (2 * A)}, fun t ht => ?_⟩
    rw [hquad] at ht
    have hsq : (2 * A * t + B) ^ 2 = disc := by dsimp [disc]; linear_combination 4 * A * ht
    have hdisc_nn : 0 ≤ disc := by rw [← hsq]; exact sq_nonneg _
    have hsqrt : (2 * A * t + B) ^ 2 = (Real.sqrt disc) ^ 2 := by rw [hsq, Real.sq_sqrt hdisc_nn]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsqrt with hpos | hneg
    · left; have : (2 * A) * t = -B + Real.sqrt disc := by linarith
      exact eq_div_of_mul_eq (mul_ne_zero (by norm_num) hA) (by linarith)
    · right; have : (2 * A) * t = -B - Real.sqrt disc := by linarith
      exact eq_div_of_mul_eq (mul_ne_zero (by norm_num) hA) (by linarith)

/-- **Disk line-avoidance lemma**: inside ANY open disk `B(c, r)` (`r > 0`) in `ℝ²`, there exists
a point `p` with `distSq c p < r ^ 2` avoiding any finite list of nontrivial affine lines! -/
lemma exists_pt_avoiding_lines (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    (lines : List (ℝ × ℝ × ℝ)) (hvalid : ∀ l ∈ lines, l.1 ≠ 0 ∨ l.2.1 ≠ 0) :
    ∃ p : ℝ × ℝ, distSq c p < r ^ 2 ∧
      ∀ l ∈ lines, l.1 * p.1 + l.2.1 * p.2 ≠ l.2.2 := by
  classical
  have hbad : ∃ S : Finset ℝ, ∀ l ∈ lines, ∀ t : ℝ,
      l.1 * (c.1 + t * r / 2) + l.2.1 * (c.2 + t ^ 2 * r / 2) = l.2.2 → t ∈ S := by
    induction lines with
    | nil => exact ⟨∅, fun _ h => by simp at h⟩
    | cons l ls ih =>
      obtain ⟨S1, hS1⟩ := parabola_line_roots_le_two (c := c) hr (hvalid l (List.mem_cons_self ..))
      obtain ⟨S2, hS2⟩ := ih (fun l' hl' => hvalid l' (List.mem_cons_of_mem _ hl'))
      refine ⟨S1 ∪ S2, fun l' hl' t ht => ?_⟩
      rcases List.mem_cons.1 hl' with rfl | hmem
      · exact Finset.mem_union_left _ (hS1 t ht)
      · exact Finset.mem_union_right _ (hS2 l' hmem t ht)
  obtain ⟨S, hS⟩ := hbad
  -- Pick `n : ℕ` such that `1 / (n + 2 : ℝ) ∉ S` (by injectivity on `ℕ`, `Finset` cannot cover `ℕ`).
  let f : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
  have hf_inj : Function.Injective f := by
    intro m n h
    dsimp only [f] at h
    have hm : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    have hn : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have h1 : ((m + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) :=
      inv_inj.1 (by simpa [one_div] using h)
    have h2 : m + 2 = n + 2 := by exact_mod_cast h1
    omega
  have hex : ∃ n : ℕ, f n ∉ S := by
    by_contra hall
    push Not at hall
    have hle : (Finset.range (S.card + 1)).card ≤ S.card := by
      calc (Finset.range (S.card + 1)).card
          = ((Finset.range (S.card + 1)).image f).card :=
            (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ S.card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.1 hx with ⟨n, _, rfl⟩; exact hall n
    rw [Finset.card_range] at hle; omega
  obtain ⟨n, hn⟩ := hex
  set t : ℝ := f n
  have ht0 : 0 < t := by dsimp [t, f]; positivity
  have ht1 : t < 1 := by
    dsimp [t, f]
    rw [div_lt_one (by positivity)]
    have : (1 : ℕ) < n + 2 := by omega
    exact_mod_cast this
  refine ⟨(c.1 + t * r / 2, c.2 + t ^ 2 * r / 2), ?_, fun l hl hEq => hn (hS l hl t hEq)⟩
  unfold distSq; dsimp only
  have h1 : (t * r / 2) ^ 2 + (t ^ 2 * r / 2) ^ 2 = (t ^ 2 + t ^ 4) / 4 * r ^ 2 := by ring
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4 : t ^ 4 < 1 := by nlinarith
  have h2 : t ^ 2 + t ^ 4 < 2 := by linarith
  have h3 : (t ^ 2 + t ^ 4) / 4 * r ^ 2 < r ^ 2 := by nlinarith
  linarith

/-- A **general-position straight-line drawing** of a graph `G : SimpleGraph V`:
1. `pos` is injective;
2. No three distinct vertices are collinear (`crossR (pos u) (pos v) (pos w) ≠ 0`), which
   automatically forbids vertices on non-incident edges AND guarantees every crossing between
   disjoint edges is strictly interior and transverse;
3. No three pairwise-disjoint edges of `G` share a common intersection point. -/
structure GeneralDrawing {V : Type*} (G : SimpleGraph V) where
  pos : V → ℝ × ℝ
  inj : Function.Injective pos
  noncollinear : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w →
    crossR (pos u) (pos v) (pos w) ≠ 0
  no_triple : ∀ u1 v1 u2 v2 u3 v3 : V,
    G.Adj u1 v1 → G.Adj u2 v2 → G.Adj u3 v3 →
    ({u1, v1} : Set V) ∩ {u2, v2} = ∅ →
    ({u1, v1} : Set V) ∩ {u3, v3} = ∅ →
    ({u2, v2} : Set V) ∩ {u3, v3} = ∅ →
    ∀ p : ℝ × ℝ, p ∈ ClosedSeg (pos u1) (pos v1) →
      p ∈ ClosedSeg (pos u2) (pos v2) → p ∉ ClosedSeg (pos u3) (pos v3)

/-- In a `GeneralDrawing`, no vertex lies on a non-incident edge segment. -/
lemma GeneralDrawing.no_vert_on_edge {V : Type*} {G : SimpleGraph V} (D : GeneralDrawing G)
    {u v w : V} (huv : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    D.pos w ∉ ClosedSeg (D.pos u) (D.pos v) := by
  rintro ⟨t, _, _, hpt⟩
  apply D.noncollinear u v w (G.ne_of_adj huv) hwu.symm hwv.symm
  rw [hpt]; unfold crossR segPoint; ring

/-- In a `GeneralDrawing`, any two intersecting disjoint edges cross **strictly transversely**
at a unique interior point (`0 < t1 < 1`, `0 < t2 < 1`, linearly independent directions)! -/
lemma GeneralDrawing.crossing_interior_transverse {V : Type*} {G : SimpleGraph V}
    (D : GeneralDrawing G) {u1 v1 u2 v2 : V}
    (h1 : G.Adj u1 v1) (h2 : G.Adj u2 v2)
    (h12a : u1 ≠ u2) (h12b : u1 ≠ v2) (h12c : v1 ≠ u2) (h12d : v1 ≠ v2)
    {p : ℝ × ℝ} (hp1 : p ∈ ClosedSeg (D.pos u1) (D.pos v1))
    (hp2 : p ∈ ClosedSeg (D.pos u2) (D.pos v2)) :
    let d1 := (D.pos v1 - D.pos u1)
    let d2 := (D.pos v2 - D.pos u2)
    (d1.1 * d2.2 - d1.2 * d2.1 ≠ 0) ∧
    (∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < 1 ∧ 0 < t2 ∧ t2 < 1 ∧
      segPoint (D.pos u1) (D.pos v1) t1 = p ∧ segPoint (D.pos u2) (D.pos v2) t2 = p) := by
  rcases hp1 with ⟨t1, ht10, ht11, hp1e⟩
  rcases hp2 with ⟨t2, ht20, ht21, hp2e⟩
  have ht1_gt : 0 < t1 := by
    by_contra h; have h0 : t1 = 0 := le_antisymm (not_lt.1 h) ht10
    have hp : p = D.pos u1 := by rw [hp1e, h0]; unfold segPoint; ext <;> ring
    exact D.no_vert_on_edge h2 h12a h12b (hp ▸ ⟨t2, ht20, ht21, hp2e⟩)
  have ht1_lt : t1 < 1 := by
    by_contra h; have h1' : t1 = 1 := le_antisymm ht11 (not_lt.1 h)
    have hp : p = D.pos v1 := by rw [hp1e, h1']; unfold segPoint; ext <;> ring
    exact D.no_vert_on_edge h2 h12c h12d (hp ▸ ⟨t2, ht20, ht21, hp2e⟩)
  have ht2_gt : 0 < t2 := by
    by_contra h; have h0 : t2 = 0 := le_antisymm (not_lt.1 h) ht20
    have hp : p = D.pos u2 := by rw [hp2e, h0]; unfold segPoint; ext <;> ring
    exact D.no_vert_on_edge h1 h12a.symm h12c.symm (hp ▸ ⟨t1, ht10, ht11, hp1e⟩)
  have ht2_lt : t2 < 1 := by
    by_contra h; have h1' : t2 = 1 := le_antisymm ht21 (not_lt.1 h)
    have hp : p = D.pos v2 := by rw [hp2e, h1']; unfold segPoint; ext <;> ring
    exact D.no_vert_on_edge h1 h12b.symm h12d.symm (hp ▸ ⟨t1, ht10, ht11, hp1e⟩)
  refine ⟨?_, t1, t2, ht1_gt, ht1_lt, ht2_gt, ht2_lt, hp1e.symm, hp2e.symm⟩
  intro hdet
  -- If `d1` and `d2` are parallel and `segPoint u1 v1 t1 = segPoint u2 v2 t2`, then `u1, v1, u2` are collinear!
  apply D.noncollinear u1 v1 u2 (G.ne_of_adj h1) h12a h12c
  have hx := congrArg Prod.fst (hp1e.symm.trans hp2e)
  have hy := congrArg Prod.snd (hp1e.symm.trans hp2e)
  unfold segPoint at hx hy; dsimp only at hx hy
  unfold crossR
  dsimp only [Prod.fst_sub, Prod.snd_sub] at hdet
  linear_combination ((D.pos v1).2 - (D.pos u1).2) * hx - ((D.pos v1).1 - (D.pos u1).1) * hy - t2 * hdet

/-- A point configuration `f : V → ℝ × ℝ` in **strict general position** (injective, no 3
distinct points collinear, no 3 pairwise-disjoint pairs of points having concurrent lines). -/
structure GeneralPos {V : Type*} (f : V → ℝ × ℝ) : Prop where
  inj : Function.Injective f
  noncol : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → crossR (f u) (f v) (f w) ≠ 0
  notri : ∀ a b c d e g : V,
    a ≠ b → c ≠ d → e ≠ g →
    ({a, b} : Set V) ∩ {c, d} = ∅ →
    ({a, b} : Set V) ∩ {e, g} = ∅ →
    ({c, d} : Set V) ∩ {e, g} = ∅ →
    ∀ p : ℝ × ℝ, crossR (f a) (f b) p = 0 → crossR (f c) (f d) p = 0 →
      crossR (f e) (f g) p ≠ 0

def GeneralPos.toDrawing {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (h : GeneralPos f) : GeneralDrawing G where
  pos := f
  inj := h.inj
  noncollinear := h.noncol
  no_triple := fun u1 v1 u2 v2 u3 v3 h1 h2 h3 d12 d13 d23 p hp1 hp2 hp3 => by
    have hseg : ∀ {a b q : ℝ × ℝ}, q ∈ ClosedSeg a b → crossR a b q = 0 := by
      rintro a b q ⟨t, _, _, rfl⟩; unfold crossR segPoint; ring
    exact h.notri u1 v1 u2 v2 u3 v3 (G.ne_of_adj h1) (G.ne_of_adj h2) (G.ne_of_adj h3)
      d12 d13 d23 p (hseg hp1) (hseg hp2) (hseg hp3)

/-- **One-step extension of a finite `GeneralPos` configuration** inside ANY open disk `B(c, r)`. -/
lemma extend_generalPos_one {m : ℕ} {f : Fin m → ℝ × ℝ} (hf : GeneralPos f)
    (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ pm : ℝ × ℝ, distSq c pm < r ^ 2 ∧ GeneralPos (Fin.snoc f pm) := by
  classical
  have hinj := hf.inj; have hnoncol := hf.noncol; have hnotri := hf.notri
  let lineOf (p1 p2 : ℝ × ℝ) : ℝ × ℝ × ℝ :=
    (p2.2 - p1.2, -(p2.1 - p1.1), p1.1 * p2.2 - p1.2 * p2.1)
  have hline_eval : ∀ p1 p2 q : ℝ × ℝ,
      (lineOf p1 p2).1 * q.1 + (lineOf p1 p2).2.1 * q.2 = (lineOf p1 p2).2.2 ↔
      crossR p1 p2 q = 0 := fun p1 p2 q => by
    unfold lineOf crossR; dsimp only; constructor <;> intro h <;> linarith
  have hline_valid : ∀ p1 p2 : ℝ × ℝ, p1 ≠ p2 → (lineOf p1 p2).1 ≠ 0 ∨ (lineOf p1 p2).2.1 ≠ 0 := by
    intro p1 p2 hne; by_contra h; push Not at h
    unfold lineOf at h; dsimp only at h
    exact hne (Prod.ext (by linarith) (by linarith))
  let L1 : List (ℝ × ℝ × ℝ) := (List.finRange m).map fun i => (0, 1, (f i).2)
  let pairs : List (Fin m × Fin m) :=
    ((List.finRange m).product (List.finRange m)).filter fun ij => ij.1 != ij.2
  let L2 : List (ℝ × ℝ × ℝ) := pairs.map fun ij => lineOf (f ij.1) (f ij.2)
  let interPt (p1 p2 p3 p4 : ℝ × ℝ) : ℝ × ℝ :=
    let det := (p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1)
    let t := ((p3.1 - p1.1) * (p4.2 - p3.2) - (p3.2 - p1.2) * (p4.1 - p3.1)) / det
    segPoint p1 p2 t
  let triples := ((pairs.product pairs).product (List.finRange m)).filter fun ((ab, cd), e1) =>
    let det := ((f ab.2).1 - (f ab.1).1) * ((f cd.2).2 - (f cd.1).2) -
               ((f ab.2).2 - (f ab.1).2) * ((f cd.2).1 - (f cd.1).1)
    let q := interPt (f ab.1) (f ab.2) (f cd.1) (f cd.2)
    decide (det ≠ 0 ∧ q ≠ f e1)
  let L3 : List (ℝ × ℝ × ℝ) := triples.map fun ((ab, cd), e1) =>
    lineOf (interPt (f ab.1) (f ab.2) (f cd.1) (f cd.2)) (f e1)
  let allLines : List (ℝ × ℝ × ℝ) := L1 ++ L2 ++ L3
  have hvalid : ∀ l ∈ allLines, l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
    intro l hl
    simp only [allLines, List.mem_append] at hl
    rcases hl with (h1 | h2) | h3
    · rcases List.mem_map.1 h1 with ⟨i, _, rfl⟩; right; norm_num
    · rcases List.mem_map.1 h2 with ⟨ij, hij, rfl⟩
      have hne : ij.1 ≠ ij.2 := by have := (List.mem_filter.1 hij).2; simpa using this
      exact hline_valid _ _ (fun h => hne (hinj h))
    · rcases List.mem_map.1 h3 with ⟨⟨⟨ab, cd⟩, e1⟩, hmem, rfl⟩
      have hcond := (List.mem_filter.1 hmem).2
      simp only [decide_eq_true_eq] at hcond
      exact hline_valid _ _ hcond.2
  obtain ⟨pm, hpm_dist, hpm_avoid⟩ := exists_pt_avoiding_lines c hr allLines hvalid
  have hpm_ne : ∀ i : Fin m, pm ≠ f i := by
    intro i hEq
    have hmem : (0, 1, (f i).2) ∈ allLines := by
      simp only [allLines, List.mem_append, L1, List.mem_map]
      exact Or.inl (Or.inl ⟨i, List.mem_finRange i, rfl⟩)
    exact hpm_avoid _ hmem (by rw [hEq]; ring)
  have hpm_noncol : ∀ i j : Fin m, i ≠ j → crossR (f i) (f j) pm ≠ 0 := by
    intro i j hij hcr
    have hij_mem : (i, j) ∈ pairs := by
      simp [pairs, List.mem_finRange, hij]
    have hmem : lineOf (f i) (f j) ∈ allLines := by
      simp only [allLines, List.mem_append, L2, List.mem_map]
      exact Or.inl (Or.inr ⟨(i, j), hij_mem, rfl⟩)
    exact hpm_avoid _ hmem ((hline_eval _ _ pm).2 hcr)
  have hpm_notri : ∀ a b c1 d1 e1 : Fin m,
      a ≠ b → c1 ≠ d1 → ({a, b} : Set (Fin m)) ∩ {c1, d1} = ∅ →
      e1 ≠ a → e1 ≠ b → e1 ≠ c1 → e1 ≠ d1 →
      ∀ p : ℝ × ℝ, crossR (f a) (f b) p = 0 → crossR (f c1) (f d1) p = 0 →
        crossR (f e1) pm p ≠ 0 := by
    intro a b c1 d1 e1 hab hcd hdisj hea heb hec hed p hp1 hp2 hpe
    have hdet : ((f b).1 - (f a).1) * ((f d1).2 - (f c1).2) -
                ((f b).2 - (f a).2) * ((f d1).1 - (f c1).1) ≠ 0 := by
      intro h0
      have hac : a ≠ c1 := fun h => by
        have : a ∈ ({a, b} : Set (Fin m)) ∩ {c1, d1} := ⟨Or.inl rfl, h ▸ Or.inl rfl⟩
        rw [hdisj] at this; exact this
      have hbc : b ≠ c1 := fun h => by
        have : b ∈ ({a, b} : Set (Fin m)) ∩ {c1, d1} := ⟨Or.inr rfl, h ▸ Or.inl rfl⟩
        rw [hdisj] at this; exact this
      apply hnoncol a b c1 hab hac hbc
      unfold crossR at hp1 hp2 ⊢
      have hne_cd : f c1 ≠ f d1 := fun h => hcd (hinj h)
      by_cases hdx : (f d1).1 - (f c1).1 = 0
      · have hdy : (f d1).2 - (f c1).2 ≠ 0 := fun h => hne_cd (Prod.ext (by linarith) (by linarith))
        have h1 : ((f b).1 - (f a).1) * ((f d1).2 - (f c1).2) = 0 := by
          linear_combination h0 + ((f b).2 - (f a).2) * hdx
        have hbx : (f b).1 - (f a).1 = 0 := (mul_eq_zero.1 h1).resolve_right hdy
        have hpx : p.1 = (f c1).1 := by
          have : (p.1 - (f c1).1) * ((f d1).2 - (f c1).2) = 0 := by linear_combination -hp2 + (p.2 - (f c1).2) * hdx
          linarith [(mul_eq_zero.1 this).resolve_right hdy]
        linear_combination hp1 + ((f b).2 - (f a).2) * hpx + ((f c1).2 - p.2) * hbx
      · have hmul : ((f d1).1 - (f c1).1) * (((f b).1 - (f a).1) * ((f c1).2 - (f a).2) -
            ((f b).2 - (f a).2) * ((f c1).1 - (f a).1)) = 0 := by
          linear_combination ((f d1).1 - (f c1).1) * hp1 - ((f b).1 - (f a).1) * hp2 -
            (p.1 - (f c1).1) * h0
        exact (mul_eq_zero.1 hmul).resolve_left hdx
    have hp_eq : p = interPt (f a) (f b) (f c1) (f d1) := by
      unfold interPt segPoint; dsimp only; unfold crossR at hp1 hp2
      set D := ((f b).1 - (f a).1) * ((f d1).2 - (f c1).2) - ((f b).2 - (f a).2) * ((f d1).1 - (f c1).1)
      have hD : D ≠ 0 := hdet
      ext
      · dsimp only; field_simp [hD]; dsimp only [D]
        linear_combination ((f d1).1 - (f c1).1) * hp1 - ((f b).1 - (f a).1) * hp2
      · dsimp only; field_simp [hD]; dsimp only [D]
        linear_combination ((f d1).2 - (f c1).2) * hp1 - ((f b).2 - (f a).2) * hp2
    have hq_ne : interPt (f a) (f b) (f c1) (f d1) ≠ f e1 := by
      rw [← hp_eq]; intro heq; rw [heq] at hp1; exact hnoncol a b e1 hab hea.symm heb.symm hp1
    have hmem_tri : (((a, b), (c1, d1)), e1) ∈ triples := by
      simp [triples, pairs, hab, hcd, hdet, hq_ne]
    have hmem : lineOf (interPt (f a) (f b) (f c1) (f d1)) (f e1) ∈ allLines := by
      simp only [allLines, List.mem_append, L3, List.mem_map]
      exact Or.inr ⟨(((a, b), (c1, d1)), e1), hmem_tri, rfl⟩
    apply hpm_avoid _ hmem; rw [hline_eval, ← hp_eq]; unfold crossR at hpe ⊢; linarith
  have hf'_cast : ∀ i : Fin m, Fin.snoc (α := fun _ => ℝ × ℝ) f pm i.castSucc = f i := fun i => by simp
  have hf'_last : Fin.snoc (α := fun _ => ℝ × ℝ) f pm (Fin.last m) = pm := by simp
  refine ⟨pm, hpm_dist, ⟨?_, ?_, ?_⟩⟩
  · intro i j h
    refine Fin.lastCases (fun h' => ?_) (fun i' h' => ?_) i h
    · refine Fin.lastCases (fun _ => rfl) (fun j' h'' => ?_) j h'
      rw [hf'_last, hf'_cast] at h''; exact absurd h'' (hpm_ne j')
    · refine Fin.lastCases (fun h'' => ?_) (fun j' h'' => ?_) j h'
      · rw [hf'_cast, hf'_last] at h''; exact absurd h''.symm (hpm_ne i')
      · rw [hf'_cast, hf'_cast] at h''; exact congrArg Fin.castSucc (hinj h'')
  · intro i j l
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun hij _ _ => absurd rfl hij) (fun j' => ?_) j
      refine Fin.lastCases (fun _ hil _ => absurd rfl hil) (fun l' _ _ hjl => ?_) l
      rw [hf'_last, hf'_cast, hf'_cast]
      intro h; apply hpm_noncol j' l' (fun e => hjl (congrArg Fin.castSucc e))
      unfold crossR at h ⊢; linarith
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases (fun _ _ hjl => absurd rfl hjl) (fun l' _ hil _ => ?_) l
        rw [hf'_cast, hf'_last, hf'_cast]
        intro h; apply hpm_noncol i' l' (fun e => hil (congrArg Fin.castSucc e))
        unfold crossR at h ⊢; linarith
      · refine Fin.lastCases (fun hij _ _ => ?_) (fun l' hij hil hjl => ?_) l
        · rw [hf'_cast, hf'_cast, hf'_last]
          exact hpm_noncol i' j' (fun e => hij (congrArg Fin.castSucc e))
        · rw [hf'_cast, hf'_cast, hf'_cast]
          exact hnoncol i' j' l' (fun e => hij (congrArg Fin.castSucc e))
            (fun e => hil (congrArg Fin.castSucc e)) (fun e => hjl (congrArg Fin.castSucc e))
  · intro a b c1 d1 e1 g1 hab hcd heg h12 h13 h23 p hp1 hp2 hp3
    have hdisj_ne : ∀ {x y : Fin (m + 1)} {S T : Set (Fin (m + 1))},
        S ∩ T = ∅ → x ∈ S → y ∈ T → x ≠ y := by
      intro x y S T h hx hy heq
      rw [heq] at hx; exact (Set.eq_empty_iff_forall_notMem.1 h y) ⟨hx, hy⟩
    have lift : ∀ x : Fin (m + 1), x ≠ Fin.last m → ∃ x' : Fin m, x = x'.castSucc := fun x hx =>
      ⟨⟨x.val, by have := x.isLt; have : x.val ≠ m := fun h => hx (Fin.ext h); omega⟩, by ext; rfl⟩
    have happly : ∀ (u1 v1 u2 v2 w : Fin m),
        u1 ≠ v1 → u2 ≠ v2 → ({u1, v1} : Set (Fin m)) ∩ {u2, v2} = ∅ →
        w ≠ u1 → w ≠ v1 → w ≠ u2 → w ≠ v2 →
        crossR (f u1) (f v1) p = 0 → crossR (f u2) (f v2) p = 0 →
        crossR (f w) pm p = 0 → False :=
      fun u1 v1 u2 v2 w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hpm_notri u1 v1 u2 v2 w h1 h2 h3 h4 h5 h6 h7 p h8 h9 h10
    by_cases ha : a = Fin.last m
    · subst ha
      have hb : b ≠ Fin.last m := hab.symm
      have hc : c1 ≠ Fin.last m := (hdisj_ne h12 (Or.inl rfl) (Or.inl rfl)).symm
      have hd : d1 ≠ Fin.last m := (hdisj_ne h12 (Or.inl rfl) (Or.inr rfl)).symm
      have he : e1 ≠ Fin.last m := (hdisj_ne h13 (Or.inl rfl) (Or.inl rfl)).symm
      have hg : g1 ≠ Fin.last m := (hdisj_ne h13 (Or.inl rfl) (Or.inr rfl)).symm
      obtain ⟨b', rfl⟩ := lift b hb; obtain ⟨c', rfl⟩ := lift c1 hc; obtain ⟨d', rfl⟩ := lift d1 hd
      obtain ⟨e', rfl⟩ := lift e1 he; obtain ⟨g', rfl⟩ := lift g1 hg
      rw [hf'_last, hf'_cast] at hp1; rw [hf'_cast, hf'_cast] at hp2 hp3
      exact happly c' d' e' g' b' (fun h => hcd (congrArg _ h)) (fun h => heg (congrArg _ h))
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h23 x.castSucc)
          ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
        (fun h => hdisj_ne h12 (Or.inr rfl) (Or.inl rfl) (congrArg _ h))
        (fun h => hdisj_ne h12 (Or.inr rfl) (Or.inr rfl) (congrArg _ h))
        (fun h => hdisj_ne h13 (Or.inr rfl) (Or.inl rfl) (congrArg _ h))
        (fun h => hdisj_ne h13 (Or.inr rfl) (Or.inr rfl) (congrArg _ h))
        hp2 hp3 (by unfold crossR at hp1 ⊢; linarith)
    · by_cases hb : b = Fin.last m
      · subst hb
        have hc : c1 ≠ Fin.last m := (hdisj_ne h12 (Or.inr rfl) (Or.inl rfl)).symm
        have hd : d1 ≠ Fin.last m := (hdisj_ne h12 (Or.inr rfl) (Or.inr rfl)).symm
        have he : e1 ≠ Fin.last m := (hdisj_ne h13 (Or.inr rfl) (Or.inl rfl)).symm
        have hg : g1 ≠ Fin.last m := (hdisj_ne h13 (Or.inr rfl) (Or.inr rfl)).symm
        obtain ⟨a', rfl⟩ := lift a ha; obtain ⟨c', rfl⟩ := lift c1 hc; obtain ⟨d', rfl⟩ := lift d1 hd
        obtain ⟨e', rfl⟩ := lift e1 he; obtain ⟨g', rfl⟩ := lift g1 hg
        rw [hf'_cast, hf'_last] at hp1; rw [hf'_cast, hf'_cast] at hp2 hp3
        exact happly c' d' e' g' a' (fun h => hcd (congrArg _ h)) (fun h => heg (congrArg _ h))
          (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h23 x.castSucc)
            ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
          (fun h => hdisj_ne h12 (Or.inl rfl) (Or.inl rfl) (congrArg _ h))
          (fun h => hdisj_ne h12 (Or.inl rfl) (Or.inr rfl) (congrArg _ h))
          (fun h => hdisj_ne h13 (Or.inl rfl) (Or.inl rfl) (congrArg _ h))
          (fun h => hdisj_ne h13 (Or.inl rfl) (Or.inr rfl) (congrArg _ h))
          hp2 hp3 hp1
      · by_cases hc : c1 = Fin.last m
        · subst hc
          have hd : d1 ≠ Fin.last m := hcd.symm
          have he : e1 ≠ Fin.last m := (hdisj_ne h23 (Or.inl rfl) (Or.inl rfl)).symm
          have hg : g1 ≠ Fin.last m := (hdisj_ne h23 (Or.inl rfl) (Or.inr rfl)).symm
          obtain ⟨a', rfl⟩ := lift a ha; obtain ⟨b', rfl⟩ := lift b hb; obtain ⟨d', rfl⟩ := lift d1 hd
          obtain ⟨e', rfl⟩ := lift e1 he; obtain ⟨g', rfl⟩ := lift g1 hg
          rw [hf'_cast, hf'_cast] at hp1 hp3; rw [hf'_last, hf'_cast] at hp2
          exact happly a' b' e' g' d' (fun h => hab (congrArg _ h)) (fun h => heg (congrArg _ h))
            (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h13 x.castSucc)
              ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
            (fun h => hdisj_ne h12 (Or.inl rfl) (Or.inr rfl) (congrArg _ h).symm)
            (fun h => hdisj_ne h12 (Or.inr rfl) (Or.inr rfl) (congrArg _ h).symm)
            (fun h => hdisj_ne h23 (Or.inr rfl) (Or.inl rfl) (congrArg _ h))
            (fun h => hdisj_ne h23 (Or.inr rfl) (Or.inr rfl) (congrArg _ h))
            hp1 hp3 (by unfold crossR at hp2 ⊢; linarith)
        · by_cases hd : d1 = Fin.last m
          · subst hd
            have he : e1 ≠ Fin.last m := (hdisj_ne h23 (Or.inr rfl) (Or.inl rfl)).symm
            have hg : g1 ≠ Fin.last m := (hdisj_ne h23 (Or.inr rfl) (Or.inr rfl)).symm
            obtain ⟨a', rfl⟩ := lift a ha; obtain ⟨b', rfl⟩ := lift b hb; obtain ⟨c', rfl⟩ := lift c1 hc
            obtain ⟨e', rfl⟩ := lift e1 he; obtain ⟨g', rfl⟩ := lift g1 hg
            rw [hf'_cast, hf'_cast] at hp1 hp3; rw [hf'_cast, hf'_last] at hp2
            exact happly a' b' e' g' c' (fun h => hab (congrArg _ h)) (fun h => heg (congrArg _ h))
              (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h13 x.castSucc)
                ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
              (fun h => hdisj_ne h12 (Or.inl rfl) (Or.inl rfl) (congrArg _ h).symm)
              (fun h => hdisj_ne h12 (Or.inr rfl) (Or.inl rfl) (congrArg _ h).symm)
              (fun h => hdisj_ne h23 (Or.inl rfl) (Or.inl rfl) (congrArg _ h))
              (fun h => hdisj_ne h23 (Or.inl rfl) (Or.inr rfl) (congrArg _ h))
              hp1 hp3 hp2
          · by_cases he : e1 = Fin.last m
            · subst he
              have hg : g1 ≠ Fin.last m := heg.symm
              obtain ⟨a', rfl⟩ := lift a ha; obtain ⟨b', rfl⟩ := lift b hb
              obtain ⟨c', rfl⟩ := lift c1 hc; obtain ⟨d', rfl⟩ := lift d1 hd; obtain ⟨g', rfl⟩ := lift g1 hg
              rw [hf'_cast, hf'_cast] at hp1 hp2; rw [hf'_last, hf'_cast] at hp3
              exact happly a' b' c' d' g' (fun h => hab (congrArg _ h)) (fun h => hcd (congrArg _ h))
                (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h12 x.castSucc)
                  ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
                (fun h => hdisj_ne h13 (Or.inl rfl) (Or.inr rfl) (congrArg _ h).symm)
                (fun h => hdisj_ne h13 (Or.inr rfl) (Or.inr rfl) (congrArg _ h).symm)
                (fun h => hdisj_ne h23 (Or.inl rfl) (Or.inr rfl) (congrArg _ h).symm)
                (fun h => hdisj_ne h23 (Or.inr rfl) (Or.inr rfl) (congrArg _ h).symm)
                hp1 hp2 (by unfold crossR at hp3 ⊢; linarith)
            · by_cases hg : g1 = Fin.last m
              · subst hg
                obtain ⟨a', rfl⟩ := lift a ha; obtain ⟨b', rfl⟩ := lift b hb
                obtain ⟨c', rfl⟩ := lift c1 hc; obtain ⟨d', rfl⟩ := lift d1 hd; obtain ⟨e', rfl⟩ := lift e1 he
                rw [hf'_cast, hf'_cast] at hp1 hp2; rw [hf'_cast, hf'_last] at hp3
                exact happly a' b' c' d' e' (fun h => hab (congrArg _ h)) (fun h => hcd (congrArg _ h))
                  (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h12 x.castSucc)
                    ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
                  (fun h => hdisj_ne h13 (Or.inl rfl) (Or.inl rfl) (congrArg _ h).symm)
                  (fun h => hdisj_ne h13 (Or.inr rfl) (Or.inl rfl) (congrArg _ h).symm)
                  (fun h => hdisj_ne h23 (Or.inl rfl) (Or.inl rfl) (congrArg _ h).symm)
                  (fun h => hdisj_ne h23 (Or.inr rfl) (Or.inl rfl) (congrArg _ h).symm)
                  hp1 hp2 hp3
              · obtain ⟨a', rfl⟩ := lift a ha; obtain ⟨b', rfl⟩ := lift b hb
                obtain ⟨c', rfl⟩ := lift c1 hc; obtain ⟨d', rfl⟩ := lift d1 hd
                obtain ⟨e', rfl⟩ := lift e1 he; obtain ⟨g', rfl⟩ := lift g1 hg
                rw [hf'_cast, hf'_cast] at hp1 hp2 hp3
                exact hnotri a' b' c' d' e' g'
                  (fun h => hab (congrArg _ h)) (fun h => hcd (congrArg _ h)) (fun h => heg (congrArg _ h))
                  (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h12 x.castSucc)
                    ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
                  (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h13 x.castSucc)
                    ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
                  (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 h23 x.castSucc)
                    ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> rfl, by rcases hx.2 with rfl | rfl <;> [left; right] <;> rfl⟩)
                  p hp1 hp2 hp3

/-- **Extend ANY finite `GeneralPos` map `f₀ : V₀ → ℝ × ℝ` to `V₀ ⊕ W`** placing each `w : W`
inside `B(c w, r w)` while keeping `f₀` FIXED! -/
theorem extend_generalPos_in_balls {V₀ W : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype W] [DecidableEq W]
    {f₀ : V₀ → ℝ × ℝ} (hf₀ : GeneralPos f₀)
    (c : W → ℝ × ℝ) (r : W → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ f : V₀ ⊕ W → ℝ × ℝ, GeneralPos f ∧
      (∀ v : V₀, f (.inl v) = f₀ v) ∧
      (∀ w : W, distSq (c w) (f (.inr w)) < (r w) ^ 2) := by
  classical
  let e0 : Fin (Fintype.card V₀) ≃ V₀ := (Fintype.equivFin V₀).symm
  let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let g0 : Fin (Fintype.card V₀) → ℝ × ℝ := fun i => f₀ (e0 i)
  have hg0 : GeneralPos g0 := {
    inj := fun i j h => e0.injective (hf₀.inj h)
    noncol := fun i j l h1 h2 h3 => hf₀.noncol _ _ _ (fun h => h1 (e0.injective h))
      (fun h => h2 (e0.injective h)) (fun h => h3 (e0.injective h))
    notri := fun a b c1 d1 e1 g1 h1 h2 h3 d12 d13 d23 p hp1 hp2 hp3 =>
      hf₀.notri _ _ _ _ _ _ (fun h => h1 (e0.injective h)) (fun h => h2 (e0.injective h))
        (fun h => h3 (e0.injective h))
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 d12 (e0.symm x))
          ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> simp, by rcases hx.2 with rfl | rfl <;> [left; right] <;> simp⟩)
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 d13 (e0.symm x))
          ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> simp, by rcases hx.2 with rfl | rfl <;> [left; right] <;> simp⟩)
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 d23 (e0.symm x))
          ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> simp, by rcases hx.2 with rfl | rfl <;> [left; right] <;> simp⟩)
        p hp1 hp2 hp3 }
  have hind : ∀ k : ℕ, (hk : k ≤ Fintype.card W) →
      ∃ g : Fin (Fintype.card V₀ + k) → ℝ × ℝ, GeneralPos g ∧
        (∀ i : Fin (Fintype.card V₀), g ⟨i.val, by omega⟩ = g0 i) ∧
        (∀ j : Fin k, distSq (c (eW ⟨j.val, by omega⟩)) (g ⟨Fintype.card V₀ + j.val, by omega⟩) <
          (r (eW ⟨j.val, by omega⟩)) ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨g0, hg0, fun _ => rfl, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hms
      obtain ⟨g, hg, hfix, hdist⟩ := ih (by omega)
      obtain ⟨pm, hpm_dist, hgp⟩ := extend_generalPos_one hg (c (eW ⟨m, by omega⟩)) (hr (eW ⟨m, by omega⟩))
      refine ⟨Fin.snoc g pm, hgp, fun i => ?_, fun j => ?_⟩
      · have hcast : (⟨i.val, by omega⟩ : Fin (Fintype.card V₀ + m + 1)) =
            (⟨i.val, by omega⟩ : Fin (Fintype.card V₀ + m)).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]; exact hfix i
      · by_cases hjm : j.val = m
        · have hlast : (⟨Fintype.card V₀ + j.val, by omega⟩ : Fin (Fintype.card V₀ + m + 1)) =
              Fin.last (Fintype.card V₀ + m) := Fin.ext (by dsimp; omega)
          have hjeq : (⟨j.val, by omega⟩ : Fin (Fintype.card W)) = ⟨m, by omega⟩ := Fin.ext hjm
          rw [hlast, hjeq]; simpa using hpm_dist
        · have hcast : (⟨Fintype.card V₀ + j.val, by omega⟩ : Fin (Fintype.card V₀ + m + 1)) =
              (⟨Fintype.card V₀ + j.val, by omega⟩ : Fin (Fintype.card V₀ + m)).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]; exact hdist ⟨j.val, by omega⟩
  obtain ⟨g, hg, hfix, hdist⟩ := hind (Fintype.card W) le_rfl
  let equivSum : V₀ ⊕ W ≃ Fin (Fintype.card V₀ + Fintype.card W) :=
    { toFun := fun
        | Sum.inl v => ⟨(e0.symm v).val, by have := (e0.symm v).isLt; omega⟩
        | Sum.inr w => ⟨Fintype.card V₀ + (eW.symm w).val, by have := (eW.symm w).isLt; omega⟩
      invFun := fun i =>
        if h : i.val < Fintype.card V₀ then Sum.inl (e0 ⟨i.val, h⟩)
        else Sum.inr (eW ⟨i.val - Fintype.card V₀, by omega⟩)
      left_inv := fun x => by
        cases x with
        | inl v => simp [(e0.symm v).isLt]
        | inr w =>
          have hnot : ¬ (Fintype.card V₀ + (eW.symm w).val < Fintype.card V₀) := by omega
          simp [hnot]
      right_inv := fun i => by
        dsimp only; split_ifs with h
        · ext; simp
        · ext; simp; omega }
  let f : V₀ ⊕ W → ℝ × ℝ := fun x => g (equivSum x)
  have hf : GeneralPos f := {
    inj := fun x y h => equivSum.injective (hg.inj h)
    noncol := fun x y z h1 h2 h3 => hg.noncol _ _ _ (fun h => h1 (equivSum.injective h))
      (fun h => h2 (equivSum.injective h)) (fun h => h3 (equivSum.injective h))
    notri := fun a b c1 d1 e1 g1 h1 h2 h3 d12 d13 d23 p hp1 hp2 hp3 =>
      hg.notri _ _ _ _ _ _ (fun h => h1 (equivSum.injective h)) (fun h => h2 (equivSum.injective h))
        (fun h => h3 (equivSum.injective h))
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 d12 (equivSum.symm x))
          ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> simp, by rcases hx.2 with rfl | rfl <;> [left; right] <;> simp⟩)
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 d13 (equivSum.symm x))
          ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> simp, by rcases hx.2 with rfl | rfl <;> [left; right] <;> simp⟩)
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => (Set.eq_empty_iff_forall_notMem.1 d23 (equivSum.symm x))
          ⟨by rcases hx.1 with rfl | rfl <;> [left; right] <;> simp, by rcases hx.2 with rfl | rfl <;> [left; right] <;> simp⟩)
        p hp1 hp2 hp3 }
  refine ⟨f, hf, fun v => ?_, fun w => ?_⟩
  · change g ⟨(e0.symm v).val, _⟩ = f₀ v
    rw [hfix (e0.symm v)]; simp [g0]
  · change distSq (c w) (g ⟨Fintype.card V₀ + (eW.symm w).val, _⟩) < r w ^ 2
    simpa using hdist (eW.symm w)

/-- **General-position perturbation inside prescribed balls**: given ANY finite graph `G` on `V`,
ANY initial centers `c : V → ℝ × ℝ`, and ANY positive radii `r : V → ℝ` (`r v > 0`), there
exists a `GeneralPos f` (hence `GeneralDrawing G`) with `distSq (c v) (f v) < (r v) ^ 2` for EVERY `v : V`! -/
theorem exists_generalPos_in_balls {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → ℝ × ℝ) (r : V → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ f : V → ℝ × ℝ, GeneralPos f ∧ ∀ v : V, distSq (c v) (f v) < (r v) ^ 2 := by
  have hEmpty : GeneralPos (Empty.elim : Empty → ℝ × ℝ) :=
    ⟨fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x⟩
  obtain ⟨f, hf, _, hdist⟩ := extend_generalPos_in_balls hEmpty c r hr
  have hsub : ∀ {x y u v : V}, ({x, y} : Set V) ∩ {u, v} = ∅ →
      ({Sum.inr x, Sum.inr y} : Set (Empty ⊕ V)) ∩ {Sum.inr u, Sum.inr v} = ∅ := by
    intro x y u v h
    refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨h1, h2⟩ => ?_
    rcases h1 with rfl | rfl <;> rcases h2 with h' | h' <;> cases h'
    · exact Set.eq_empty_iff_forall_notMem.1 h x ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Set.eq_empty_iff_forall_notMem.1 h x ⟨Or.inl rfl, Or.inr rfl⟩
    · exact Set.eq_empty_iff_forall_notMem.1 h y ⟨Or.inr rfl, Or.inl rfl⟩
    · exact Set.eq_empty_iff_forall_notMem.1 h y ⟨Or.inr rfl, Or.inr rfl⟩
  refine ⟨fun v => f (.inr v), ⟨fun u v h => Sum.inr.inj (hf.inj h),
    fun u v w h1 h2 h3 => hf.noncol _ _ _ (fun h => h1 (Sum.inr.inj h))
      (fun h => h2 (Sum.inr.inj h)) (fun h => h3 (Sum.inr.inj h)),
    fun a b c1 d1 e1 g1 h1 h2 h3 d12 d13 d23 p hp1 hp2 hp3 =>
      hf.notri (.inr a) (.inr b) (.inr c1) (.inr d1) (.inr e1) (.inr g1)
        (fun h => h1 (Sum.inr.inj h)) (fun h => h2 (Sum.inr.inj h)) (fun h => h3 (Sum.inr.inj h))
        (hsub d12) (hsub d13) (hsub d23)
        p hp1 hp2 hp3⟩, hdist⟩

theorem exists_generalDrawing_in_balls {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V → ℝ × ℝ) (r : V → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ D : GeneralDrawing G, ∀ v : V, distSq (c v) (D.pos v) < (r v) ^ 2 := by
  obtain ⟨f, hf, hdist⟩ := exists_generalPos_in_balls c r hr
  exact ⟨hf.toDrawing, hdist⟩

end PlanarCrossoverGeom

end FracDenom
