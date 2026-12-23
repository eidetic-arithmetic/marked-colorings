/-
General `ℝ²` straight-line planar re-embedding for `S_8`-chain degree-4 spreading
(`Proposition~\ref{planar-deg4}`), plus iterative global spreading `spreadAll_isPlanar_deg4`
of ANY planar triangle-covered graph (with an uncrossed veto edge `edge a b`) to maximum
degree `≤ 4`, preserving genuine `IsPlanar`, `χ_f = 3`, optimal-face event masses, and
scale-`s` integral realizations!

Key geometric mechanism:
1. Embed `splitter8` straight-line planarly in the standard triangle
   `Δ_std = conv{(0,0), (100,0), (0,100)}` with `p_0 = 5 ↦ (0,0)`, `q_0 = 6 ↦ (0,100)`,
   `r_0 = 7 ↦ (100,0)`, and all 5 internal vertices strictly inside the open triangle.
2. Around any vertex `v` of degree `d = m + 2 ≥ 3` in ANY straight-line planar embedding
   `pos : V → ℝ × ℝ`, pick a safe radius `ε > 0` so that the closed ball `B̄(pos v, ε)` meets
   only the edges incident to `v`.
3. Place the `d` outer terminals `P_0, ..., P_{d-1}` on the circle `∂B(pos v, ε)` along the
   outgoing edge rays ordered by strictly increasing counterclockwise angle `Complex.arg`,
   and place the `m - 1` internal junctions `J_j` uniformly along the chord `P_0 P_{d-1}`.
4. By circle convexity (`crossR (P_i) (P_j) (P_k) > 0` for `i < j < k`), the line through
   `J_{a+1}` and `P_{a+1}` strictly separates `Δ_0, ..., Δ_a` from `Δ_{a+1}, ..., Δ_{m-1}`
   (meeting only at `J_{a+1}` for consecutive triangles).  Mapping `Δ_std` affinely onto each
   `Δ_j = △(J_j, J_{j+1}, P_{j+1})` gives a genuine straight-line planar embedding of
   `spreadVertexGraph G v hm slot`!
-/
import FracDenom.PlanarDeg4
import FracDenom.IntegralDefs

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FracDenom

open PlanarEmbed

namespace PlanarDeg4Embed

open PlanarDeg4

/-! ### Part 1: Elementary 2D geometry & algebraic positive-distance lemma -/

/-- Squared Euclidean distance in `ℝ × ℝ`. -/
def distSq (a b : ℝ × ℝ) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

lemma distSq_nonneg (a b : ℝ × ℝ) : 0 ≤ distSq a b := by
  unfold distSq; positivity

lemma distSq_eq_zero_iff {a b : ℝ × ℝ} : distSq a b = 0 ↔ a = b := by
  unfold distSq
  constructor
  · intro h
    have h1 : (a.1 - b.1) ^ 2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    have h2 : (a.2 - b.2) ^ 2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    exact Prod.ext (sub_eq_zero.1 (sq_eq_zero_iff.1 h1)) (sub_eq_zero.1 (sq_eq_zero_iff.1 h2))
  · rintro rfl; ring

lemma distSq_pos_of_ne {a b : ℝ × ℝ} (h : a ≠ b) : 0 < distSq a b :=
  lt_of_le_of_ne (distSq_nonneg a b) (fun he => h (distSq_eq_zero_iff.1 he.symm))

lemma distSq_symm (a b : ℝ × ℝ) : distSq a b = distSq b a := by
  unfold distSq; ring

/-- Purely algebraic positive distance from a point `c` to a closed segment not containing `c`. -/
lemma exists_distSq_pos_seg {c a b : ℝ × ℝ} (hc : c ∉ ClosedSeg a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ ClosedSeg a b, r ≤ distSq c q := by
  by_cases hab : a = b
  · subst hab
    have hne : c ≠ a := fun h => hc ⟨0, le_rfl, zero_le_one, by simp [segPoint, h]⟩
    refine ⟨distSq c a, distSq_pos_of_ne hne, ?_⟩
    rintro q ⟨t, _, _, rfl⟩
    have : segPoint a a t = a := by unfold segPoint; ext <;> ring
    rw [this]
  · set dx : ℝ := b.1 - a.1
    set dy : ℝ := b.2 - a.2
    have hd : 0 < dx ^ 2 + dy ^ 2 := by
      have : distSq b a = dx ^ 2 + dy ^ 2 := rfl
      rw [← this]; exact distSq_pos_of_ne (Ne.symm hab)
    set t0 : ℝ := ((c.1 - a.1) * dx + (c.2 - a.2) * dy) / (dx ^ 2 + dy ^ 2)
    set ts : ℝ := min 1 (max 0 t0)
    have hts0 : 0 ≤ ts := le_min zero_le_one (le_max_left 0 t0)
    have hts1 : ts ≤ 1 := min_le_left 1 _
    set q0 : ℝ × ℝ := segPoint a b ts
    have hq0_mem : q0 ∈ ClosedSeg a b := ⟨ts, hts0, hts1, rfl⟩
    have hne : c ≠ q0 := fun h => hc (h ▸ hq0_mem)
    refine ⟨distSq c q0, distSq_pos_of_ne hne, ?_⟩
    rintro q ⟨t, ht0, ht1, rfl⟩
    have hident : distSq c (segPoint a b t) = distSq c q0 +
        2 * (t - ts) * ((q0.1 - c.1) * dx + (q0.2 - c.2) * dy) +
        (t - ts) ^ 2 * (dx ^ 2 + dy ^ 2) := by
      unfold distSq q0 segPoint; dsimp only [dx, dy]; ring
    have hproj : (q0.1 - c.1) * dx + (q0.2 - c.2) * dy = (ts - t0) * (dx ^ 2 + dy ^ 2) := by
      have hmul : t0 * (dx ^ 2 + dy ^ 2) = (c.1 - a.1) * dx + (c.2 - a.2) * dy :=
        div_mul_cancel₀ _ hd.ne'
      unfold q0 segPoint; dsimp only [dx, dy]; nlinarith
    have hcross : 0 ≤ (t - ts) * (ts - t0) := by
      by_cases h0 : t0 ≤ 0
      · have hts : ts = 0 := by simp [ts, max_eq_left h0]
        rw [hts]; nlinarith
      · push Not at h0
        by_cases h1 : 1 ≤ t0
        · have hts : ts = 1 := by simp [ts, max_eq_right h0.le, min_eq_left h1]
          rw [hts]; nlinarith
        · push Not at h1
          have hts : ts = t0 := by simp [ts, max_eq_right h0.le, min_eq_right h1.le]
          rw [hts]; simp
    rw [hident, hproj]
    have hterm1 : 0 ≤ 2 * (t - ts) * ((ts - t0) * (dx ^ 2 + dy ^ 2)) := by
      have : 2 * (t - ts) * ((ts - t0) * (dx ^ 2 + dy ^ 2)) =
          2 * ((t - ts) * (ts - t0)) * (dx ^ 2 + dy ^ 2) := by ring
      rw [this]; positivity
    have hterm2 : 0 ≤ (t - ts) ^ 2 * (dx ^ 2 + dy ^ 2) := by positivity
    linarith

lemma ClosedSeg_symm {a b p : ℝ × ℝ} (h : p ∈ ClosedSeg a b) : p ∈ ClosedSeg b a := by
  rcases h with ⟨t, ht0, ht1, rfl⟩
  exact ⟨1 - t, by linarith, by linarith, by unfold segPoint; ext <;> ring⟩

/-- Strict convexity of squared distance: any point on `ClosedSeg a b` has `distSq c q ≤ max (distSq c a) (distSq c b)`,
with strict inequality for `0 < t < 1` when `a ≠ b`. -/
lemma distSq_segPoint_le (c a b : ℝ × ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    distSq c (segPoint a b t) ≤ (1 - t) * distSq c a + t * distSq c b := by
  have h : (1 - t) * distSq c a + t * distSq c b - distSq c (segPoint a b t) =
      t * (1 - t) * distSq a b := by
    unfold distSq segPoint; ring
  have hnn : 0 ≤ t * (1 - t) * distSq a b :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (distSq_nonneg a b)
  linarith

lemma distSq_segPoint_lt (c a b : ℝ × ℝ) (hab : a ≠ b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    distSq c (segPoint a b t) < (1 - t) * distSq c a + t * distSq c b := by
  have h : (1 - t) * distSq c a + t * distSq c b - distSq c (segPoint a b t) =
      t * (1 - t) * distSq a b := by
    unfold distSq segPoint; ring
  have hpos : 0 < t * (1 - t) * distSq a b := by
    have := distSq_pos_of_ne hab; positivity
  linarith

/-! ### Part 2: Reference straight-line embedding of `splitter8` inside the standard triangle -/

/-- Integer straight-line coordinates for `splitter8` inside `conv{(0,0), (100,0), (0,100)}`:
`5 = p0 = (0,0)`, `6 = q0 = (0,100)`, `7 = r0 = (100,0)`, and all 5 internal vertices
`0..4` strictly inside `{x > 0, y > 0, x + y < 100}`. -/
def s8TriCoords : Fin 8 → ℤ × ℤ
  | ⟨0, _⟩ => (30, 30)
  | ⟨1, _⟩ => (55, 18)
  | ⟨2, _⟩ => (35, 50)
  | ⟨3, _⟩ => (25, 12)
  | ⟨4, _⟩ => (12, 35)
  | ⟨5, _⟩ => (0, 0)
  | ⟨6, _⟩ => (0, 100)
  | ⟨7, _⟩ => (100, 0)

private lemma s8Tri_edges_cov :
    ∀ u v : Fin 8, splitter8.Adj u v → (u, v) ∈ splitter8Edges ∨ (v, u) ∈ splitter8Edges := by
  decide

private lemma s8Tri_intCheck :
    PlanarEmbed.checkIntEmbedding splitter8Edges s8TriCoords = true := by
  decide

lemma s8Tri_isStraightLine :
    IsStraightLineEmbedding splitter8 (fun i => intToReal (s8TriCoords i)) :=
  isStraightLineEmbedding_of_intCheck splitter8Edges s8TriCoords s8Tri_edges_cov s8Tri_intCheck

/-- Normalized barycentric coordinates `(u, v)` of `splitter8` in `Δ_std = conv{(0,0), (1,0), (0,1)}`. -/
noncomputable def s8Bary (i : Fin 8) : ℝ × ℝ :=
  (((s8TriCoords i).1 : ℝ) / 100, ((s8TriCoords i).2 : ℝ) / 100)

lemma s8Bary_p0 : s8Bary 5 = (0, 0) := by norm_num [s8Bary, s8TriCoords]
lemma s8Bary_q0 : s8Bary 6 = (0, 1) := by norm_num [s8Bary, s8TriCoords]
lemma s8Bary_r0 : s8Bary 7 = (1, 0) := by norm_num [s8Bary, s8TriCoords]

lemma s8Bary_mem_triangle (i : Fin 8) :
    0 ≤ (s8Bary i).1 ∧ 0 ≤ (s8Bary i).2 ∧ (s8Bary i).1 + (s8Bary i).2 ≤ 1 := by
  fin_cases i <;> norm_num [s8Bary, s8TriCoords]

lemma s8Bary_strict_interior (i : Fin 8) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) :
    0 < (s8Bary i).1 ∧ 0 < (s8Bary i).2 ∧ (s8Bary i).1 + (s8Bary i).2 < 1 := by
  fin_cases i
  all_goals first
    | exact absurd rfl h5 | exact absurd rfl h6 | exact absurd rfl h7
    | norm_num [s8Bary, s8TriCoords]

lemma splitter8_term_not_adj (u v : Fin 8) (hu : u = 5 ∨ u = 6 ∨ u = 7)
    (hv : v = 5 ∨ v = 6 ∨ v = 7) : ¬ splitter8.Adj u v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide

/-- Affine map sending `(0,0) ↦ A`, `(1,0) ↦ B`, `(0,1) ↦ C`. -/
def triMap (A B C : ℝ × ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - uv.1 - uv.2) * A.1 + uv.1 * B.1 + uv.2 * C.1,
   (1 - uv.1 - uv.2) * A.2 + uv.1 * B.2 + uv.2 * C.2)

lemma triMap_zero (A B C : ℝ × ℝ) : triMap A B C (0, 0) = A := by
  unfold triMap; ext <;> ring

lemma triMap_e1 (A B C : ℝ × ℝ) : triMap A B C (1, 0) = B := by
  unfold triMap; ext <;> ring

lemma triMap_e2 (A B C : ℝ × ℝ) : triMap A B C (0, 1) = C := by
  unfold triMap; ext <;> ring

lemma triMap_segPoint (A B C p q : ℝ × ℝ) (t : ℝ) :
    triMap A B C (segPoint p q t) = segPoint (triMap A B C p) (triMap A B C q) t := by
  unfold triMap segPoint; ext <;> ring

lemma triMap_injective {A B C : ℝ × ℝ} (hdet : crossR A B C ≠ 0) :
    Function.Injective (triMap A B C) := by
  intro p q h
  have h1 : (p.1 - q.1) * (B.1 - A.1) + (p.2 - q.2) * (C.1 - A.1) = 0 := by
    have := congrArg Prod.fst h; unfold triMap at this; linarith
  have h2 : (p.1 - q.1) * (B.2 - A.2) + (p.2 - q.2) * (C.2 - A.2) = 0 := by
    have := congrArg Prod.snd h; unfold triMap at this; linarith
  have hx : (p.1 - q.1) * crossR A B C = 0 := by
    unfold crossR; linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2
  have hy : (p.2 - q.2) * crossR A B C = 0 := by
    unfold crossR; linear_combination (B.1 - A.1) * h2 - (B.2 - A.2) * h1
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right hdet))
    (sub_eq_zero.1 ((mul_eq_zero.1 hy).resolve_right hdet))

lemma s8Bary_isStraightLine : IsStraightLineEmbedding splitter8 s8Bary := by
  have hscale : ∀ p : ℝ × ℝ, (p.1 / 100, p.2 / 100) = triMap (0, 0) (1/100, 0) (0, 1/100) p := by
    intro p; unfold triMap; ext <;> ring
  have hdet : crossR (0, 0) (1/100, 0) (0, 1/100) ≠ 0 := by unfold crossR; norm_num
  have hinj := triMap_injective hdet
  have hf : s8Bary = fun i => triMap (0, 0) (1/100, 0) (0, 1/100) (intToReal (s8TriCoords i)) := by
    ext i <;> simp [s8Bary, intToReal, triMap] <;> ring
  rw [hf]
  refine ⟨hinj.comp s8Tri_isStraightLine.1, ?_, ?_⟩
  · intro u v w huv hwu hwv ⟨t, ht0, ht1, hq⟩
    rw [← triMap_segPoint] at hq
    exact s8Tri_isStraightLine.2.1 u v w huv hwu hwv ⟨t, ht0, ht1, hinj hq⟩
  · intro u v x y huv hxy hux huy hvx hvy
    rw [Set.disjoint_left]
    rintro q ⟨t, ht0, ht1, rfl⟩ ⟨s, hs0, hs1, hq⟩
    rw [← triMap_segPoint, ← triMap_segPoint] at hq
    exact Set.disjoint_left.1 (s8Tri_isStraightLine.2.2 u v x y huv hxy hux huy hvx hvy)
      ⟨t, ht0, ht1, rfl⟩ ⟨s, hs0, hs1, hinj hq⟩

lemma triMap_isStraightLine {V : Type*} {G : SimpleGraph V} {p : V → ℝ × ℝ}
    (hp : IsStraightLineEmbedding G p) {A B C : ℝ × ℝ} (hdet : crossR A B C ≠ 0) :
    IsStraightLineEmbedding G (fun v => triMap A B C (p v)) := by
  have hinj := triMap_injective hdet
  refine ⟨hinj.comp hp.1, ?_, ?_⟩
  · intro u v w huv hwu hwv ⟨t, ht0, ht1, hq⟩
    rw [← triMap_segPoint] at hq
    exact hp.2.1 u v w huv hwu hwv ⟨t, ht0, ht1, hinj hq⟩
  · intro u v x y huv hxy hux huy hvx hvy
    rw [Set.disjoint_left]
    rintro q ⟨t, ht0, ht1, rfl⟩ ⟨s, hs0, hs1, hq⟩
    rw [← triMap_segPoint, ← triMap_segPoint] at hq
    exact Set.disjoint_left.1 (hp.2.2 u v x y huv hxy hux huy hvx hvy)
      ⟨t, ht0, ht1, rfl⟩ ⟨s, hs0, hs1, hinj hq⟩

/-- Linear evaluation of `crossR p q` on `triMap A B C uv`! -/
lemma crossR_triMap (p q A B C uv : ℝ × ℝ) :
    crossR p q (triMap A B C uv) =
      (1 - uv.1 - uv.2) * crossR p q A + uv.1 * crossR p q B + uv.2 * crossR p q C := by
  unfold crossR triMap; ring

/-! ### Part 3: Circle convexity & zigzag triangulation of `d = m + 2` rays -/

/-- Counterclockwise unit circle point for angle `θ : ℝ`. -/
noncomputable def unitPt (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

lemma unitPt_distSq (θ : ℝ) : distSq (0, 0) (unitPt θ) = 1 := by
  unfold distSq unitPt
  have := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Key trigonometric identity: any three angles `α < β < γ` within a span `< 2π` have
strictly positive orientation `crossR (unitPt α) (unitPt β) (unitPt γ) > 0`! -/
lemma crossR_unitPt_pos {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ - α < 2 * Real.pi) :
    0 < crossR (unitPt α) (unitPt β) (unitPt γ) := by
  have hident : crossR (unitPt α) (unitPt β) (unitPt γ) =
      4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
    unfold crossR unitPt
    have s1 : Real.sin (β - α) = Real.sin β * Real.cos α - Real.cos β * Real.sin α := Real.sin_sub β α
    have s2 : Real.sin (γ - β) = Real.sin γ * Real.cos β - Real.cos γ * Real.sin β := Real.sin_sub γ β
    have s3 : Real.sin (γ - α) = Real.sin γ * Real.cos α - Real.cos γ * Real.sin α := Real.sin_sub γ α
    have hsum : crossR (Real.cos α, Real.sin α) (Real.cos β, Real.sin β) (Real.cos γ, Real.sin γ) =
        Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
      unfold crossR; linarith
    have hprod : Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) =
        4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
      set u := (β - α) / 2
      set v := (γ - β) / 2
      have hba : β - α = 2 * u := by ring
      have hgb : γ - β = 2 * v := by ring
      have hga : γ - α = 2 * (u + v) := by ring
      have hga2 : 2 * (u + v) / 2 = u + v := by ring
      rw [hba, hgb, hga, hga2, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
        Real.sin_add, Real.cos_add]
      have cu := Real.cos_sq_add_sin_sq u
      have cv := Real.cos_sq_add_sin_sq v
      linear_combination -2 * Real.sin u * Real.cos u * cv - 2 * Real.sin v * Real.cos v * cu
    exact hsum.trans hprod
  rw [hident]
  have hs1 : 0 < Real.sin ((β - α) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin ((γ - α) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Convert a nonzero vector `v : ℝ × ℝ` to its angle `θ ∈ (-π, π]` via `Complex.arg`,
satisfying `(v.1, v.2) = r • unitPt θ` with `r = √(v.1² + v.2²) > 0`. -/
noncomputable def vecAngle (v : ℝ × ℝ) : ℝ :=
  Complex.arg (⟨v.1, v.2⟩ : ℂ)

lemma vecAngle_range (v : ℝ × ℝ) : -Real.pi < vecAngle v ∧ vecAngle v ≤ Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

lemma vec_eq_norm_unitPt {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
    0 < r ∧ v = (r * (unitPt (vecAngle v)).1, r * (unitPt (vecAngle v)).2) := by
  set z : ℂ := ⟨v.1, v.2⟩
  have hz : z ≠ 0 := fun h => hv (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hnorm : ‖z‖ = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; dsimp [z]; ring
  have hrpos : 0 < Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
    rw [← hnorm]; exact norm_pos_iff.2 hz
  refine ⟨hrpos, ?_⟩
  have hcos := Complex.cos_arg hz
  have hsin := Complex.sin_arg z
  rw [hnorm] at hcos hsin
  dsimp only [z] at hcos hsin
  unfold unitPt vecAngle
  ext
  · dsimp only; rw [hcos]; exact (mul_div_cancel₀ _ hrpos.ne').symm
  · dsimp only; rw [hsin]; exact (mul_div_cancel₀ _ hrpos.ne').symm

/-- Two distinct neighbors `w1 ≠ w2` of `v` in a straight-line planar embedding CANNOT have the
same ray angle from `pos v` (otherwise one vertex would lie on the other's edge segment!). -/
lemma neighbor_vecAngle_injective {V : Type*} {G : SimpleGraph V} {pos : V → ℝ × ℝ}
    (hpos : IsStraightLineEmbedding G pos) (v : V) :
    Function.Injective (fun w : {u : V // G.Adj v u} =>
      vecAngle (pos w.1 - pos v)) := by
  intro w1 w2 harg
  by_contra hne
  have hne' : w1.1 ≠ w2.1 := fun h => hne (Subtype.ext h)
  have hv1 : pos w1.1 - pos v ≠ (0, 0) := by
    intro h
    have heq : pos w1.1 = pos v := Prod.ext (sub_eq_zero.1 (congrArg Prod.fst h))
      (sub_eq_zero.1 (congrArg Prod.snd h))
    exact G.ne_of_adj w1.2 (hpos.1 heq).symm
  have hv2 : pos w2.1 - pos v ≠ (0, 0) := by
    intro h
    have heq : pos w2.1 = pos v := Prod.ext (sub_eq_zero.1 (congrArg Prod.fst h))
      (sub_eq_zero.1 (congrArg Prod.snd h))
    exact G.ne_of_adj w2.2 (hpos.1 heq).symm
  set r1 := Real.sqrt ((pos w1.1 - pos v).1 ^ 2 + (pos w1.1 - pos v).2 ^ 2)
  set r2 := Real.sqrt ((pos w2.1 - pos v).1 ^ 2 + (pos w2.1 - pos v).2 ^ 2)
  obtain ⟨hr1, h1⟩ := vec_eq_norm_unitPt hv1
  obtain ⟨hr2, h2⟩ := vec_eq_norm_unitPt hv2
  dsimp only at harg
  rw [harg] at h1
  rcases le_total r1 r2 with hle | hle
  · -- `pos w1` lies on `ClosedSeg (pos v) (pos w2)`!
    refine hpos.2.1 v w2.1 w1.1 w2.2 (G.ne_of_adj w1.2).symm hne' ⟨r1 / r2, by positivity, (div_le_one hr2).2 hle, ?_⟩
    have h1x : (pos w1.1).1 - (pos v).1 = r1 * (unitPt (vecAngle (pos w2.1 - pos v))).1 := by
      simpa [r1] using congrArg Prod.fst h1
    have h1y : (pos w1.1).2 - (pos v).2 = r1 * (unitPt (vecAngle (pos w2.1 - pos v))).2 := by
      simpa [r1] using congrArg Prod.snd h1
    have h2x : (pos w2.1).1 - (pos v).1 = r2 * (unitPt (vecAngle (pos w2.1 - pos v))).1 := by
      simpa [r2] using congrArg Prod.fst h2
    have h2y : (pos w2.1).2 - (pos v).2 = r2 * (unitPt (vecAngle (pos w2.1 - pos v))).2 := by
      simpa [r2] using congrArg Prod.snd h2
    have hr2ne : r2 ≠ 0 := hr2.ne'
    unfold segPoint; ext
    · dsimp only; field_simp [hr2ne]; linear_combination r2 * h1x - r1 * h2x
    · dsimp only; field_simp [hr2ne]; linear_combination r2 * h1y - r1 * h2y
  · -- `pos w2` lies on `ClosedSeg (pos v) (pos w1)`!
    refine hpos.2.1 v w1.1 w2.1 w1.2 (G.ne_of_adj w2.2).symm hne'.symm ⟨r2 / r1, by positivity, (div_le_one hr1).2 hle, ?_⟩
    have h1x : (pos w1.1).1 - (pos v).1 = r1 * (unitPt (vecAngle (pos w2.1 - pos v))).1 := by
      simpa [r1] using congrArg Prod.fst h1
    have h1y : (pos w1.1).2 - (pos v).2 = r1 * (unitPt (vecAngle (pos w2.1 - pos v))).2 := by
      simpa [r1] using congrArg Prod.snd h1
    have h2x : (pos w2.1).1 - (pos v).1 = r2 * (unitPt (vecAngle (pos w2.1 - pos v))).1 := by
      simpa [r2] using congrArg Prod.fst h2
    have h2y : (pos w2.1).2 - (pos v).2 = r2 * (unitPt (vecAngle (pos w2.1 - pos v))).2 := by
      simpa [r2] using congrArg Prod.snd h2
    have hr1ne : r1 ≠ 0 := hr1.ne'
    unfold segPoint; ext
    · dsimp only; field_simp [hr1ne]; linear_combination r1 * h2x - r2 * h1x
    · dsimp only; field_simp [hr1ne]; linear_combination r1 * h2y - r2 * h1y

/-! ### Part 4: Single-vertex `S_8`-chain straight-line planar embedding (`spreadVertexGraph_isPlanar`) -/

section SingleVertexPlanar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Given a center `c`, radius `ε > 0`, and `m + 2` strictly increasing angles
`θ : Fin (m + 2) → ℝ` in `(-π, π]`, define the outer terminal points `P i = c + ε • unitPt (θ i)`
and chord junctions `J j = segPoint (P 0) (P (m + 1)) (j / m)`. -/
noncomputable def circlePt (c : ℝ × ℝ) (ε : ℝ) (θ : ℝ) : ℝ × ℝ :=
  (c.1 + ε * (unitPt θ).1, c.2 + ε * (unitPt θ).2)

noncomputable def chordPt {m : ℕ} (P0 PL : ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  segPoint P0 PL ((j : ℝ) / (m : ℝ))

/-- Straight-line position of every vertex of `ChainVert m` inside `B̄(c, ε)`! -/
noncomputable def chainPos {m : ℕ} (hm : 1 ≤ m) (c : ℝ × ℝ) (ε : ℝ) (θ : Fin (m + 2) → ℝ) :
    ChainVert m → ℝ × ℝ
  | .init => circlePt c ε (θ ⟨0, by omega⟩)
  | .body j u =>
      let P0 := circlePt c ε (θ ⟨0, by omega⟩)
      let PL := circlePt c ε (θ ⟨m + 1, by omega⟩)
      let A := chordPt (m := m) P0 PL j.val
      let B := chordPt (m := m) P0 PL (j.val + 1)
      let C := circlePt c ε (θ ⟨j.val + 1, by omega⟩)
      triMap A B C (s8Bary (bodyIdx u))

lemma chainPos_copy {m : ℕ} (hm : 1 ≤ m) (c : ℝ × ℝ) (ε : ℝ) (θ : Fin (m + 2) → ℝ)
    (j : Fin m) (u : Fin 8) :
    let P0 := circlePt c ε (θ ⟨0, by omega⟩)
    let PL := circlePt c ε (θ ⟨m + 1, by omega⟩)
    chainPos hm c ε θ (chainCopy j u) =
      triMap (chordPt (m := m) P0 PL j.val)
             (chordPt (m := m) P0 PL (j.val + 1))
             (circlePt c ε (θ ⟨j.val + 1, by omega⟩))
             (s8Bary u) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  fin_cases u
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · -- `u = 5`: `chainCopy j 5 = if j = 0 then init else body (j - 1) 6`!
    dsimp only [chainCopy]
    split_ifs with hj0
    · have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
      subst hj_eq
      change circlePt c ε (θ ⟨0, by omega⟩) =
        triMap (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) 0)
               (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) 1)
               (circlePt c ε (θ ⟨1, by omega⟩)) (s8Bary 5)
      rw [s8Bary_p0, triMap_zero]
      unfold chordPt segPoint; ext <;> simp
    · change triMap (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) (j.val - 1))
               (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) (j.val - 1 + 1))
               (circlePt c ε (θ ⟨j.val - 1 + 1, by omega⟩)) (s8Bary 7) =
        triMap (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) j.val)
               (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) (j.val + 1))
               (circlePt c ε (θ ⟨j.val + 1, by omega⟩)) (s8Bary 5)
      rw [s8Bary_r0, s8Bary_p0, triMap_e1, triMap_zero]
      congr 1; omega
  · rfl
  · rfl

lemma chainPos_term {m : ℕ} (hm : 1 ≤ m) (c : ℝ × ℝ) (ε : ℝ) (θ : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) :
    chainPos hm c ε θ (chainTerm hm k) = circlePt c ε (θ k) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k' =>
    dsimp only [chainTerm]
    split_ifs with hlt
    · simp only [chainPos, bodyIdx, s8Bary_q0, triMap_e2]
    · have hk_eq : (⟨k' + 1, hk⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      simp only [chainPos, bodyIdx, s8Bary_r0, triMap_e1, chordPt]
      have h1 : ((m - 1 + 1 : ℕ) : ℝ) / (m : ℝ) = 1 := by
        rw [show m - 1 + 1 = m by omega]; exact div_self hm0
      rw [h1]; unfold segPoint; ext <;> ring

lemma crossR_circlePt (c : ℝ × ℝ) (ε : ℝ) (α β γ : ℝ) :
    crossR (circlePt c ε α) (circlePt c ε β) (circlePt c ε γ) =
      ε ^ 2 * crossR (unitPt α) (unitPt β) (unitPt γ) := by
  unfold crossR circlePt; ring

lemma crossR_circlePt_pos {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ - α < 2 * Real.pi) :
    0 < crossR (circlePt c ε α) (circlePt c ε β) (circlePt c ε γ) := by
  rw [crossR_circlePt]; exact mul_pos (sq_pos_of_pos hε) (crossR_unitPt_pos h1 h2 h3)

/-- Key separation identity: for any `a : Fin m` with `a.val + 1 < m`, the line from `J_{a+1}`
to `P_{a+1}` evaluates `< 0` on `J_j` (`j ≤ a`) and `P_i` (`1 ≤ i ≤ a`), `= 0` on `J_{a+1}` and
`P_{a+1}`, and `> 0` on `J_j` (`j ≥ a+2`) and `P_i` (`a + 2 ≤ i ≤ m + 1`)! -/
lemma zigzag_sep_signs {m : ℕ} (hm : 1 ≤ m) {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ : Fin (m + 2) → ℝ}
    (hmono : StrictMono θ)
    (hspan : ∀ i : Fin (m + 2), -Real.pi < θ i ∧ θ i ≤ Real.pi)
    (a : Fin m) (ha : a.val + 1 < m) :
    let P := fun i : Fin (m + 2) => circlePt c ε (θ i)
    let J := fun j : ℕ => chordPt (m := m) (P ⟨0, by omega⟩) (P ⟨m + 1, by omega⟩) j
    let L := fun q : ℝ × ℝ => crossR (J (a.val + 1)) (P ⟨a.val + 1, by omega⟩) q
    (∀ j ≤ a.val, L (J j) < 0) ∧
    (L (J (a.val + 1)) = 0) ∧
    (L (P ⟨a.val + 1, by omega⟩) = 0) ∧
    (∀ j, a.val + 2 ≤ j → 0 < L (J j)) ∧
    (∀ i : Fin (m + 2), a.val + 2 ≤ i.val → 0 < L (P i)) := by
  intro P J L
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hspan2 : ∀ i k : Fin (m + 2), i < k → θ k - θ i < 2 * Real.pi := fun i k _ => by
    have := (hspan i).1; have := (hspan k).2; linarith
  have hP0_Pa_PL : 0 < crossR (P ⟨0, by omega⟩) (P ⟨a.val + 1, by omega⟩) (P ⟨m + 1, by omega⟩) :=
    crossR_circlePt_pos hε (hmono (Fin.mk_lt_mk.2 (by omega)))
      (hmono (Fin.mk_lt_mk.2 (by omega)))
      (hspan2 _ _ (Fin.mk_lt_mk.2 (by omega)))
  have hLJ : ∀ j : ℕ, L (J j) =
      (((j : ℝ) - ((a.val + 1 : ℕ) : ℝ)) / (m : ℝ)) *
        crossR (P ⟨0, by omega⟩) (P ⟨a.val + 1, by omega⟩) (P ⟨m + 1, by omega⟩) := by
    intro j
    unfold L J chordPt crossR segPoint
    field_simp [hmR.ne']; ring
  refine ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_, fun i hi => ?_⟩
  · rw [hLJ j]
    have hltR : (j : ℝ) < ((a.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j < a.val + 1)
    have hneg : ((j : ℝ) - ((a.val + 1 : ℕ) : ℝ)) / (m : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hmR
    exact mul_neg_of_neg_of_pos hneg hP0_Pa_PL
  · rw [hLJ (a.val + 1)]; simp
  · unfold L crossR; ring
  · rw [hLJ j]
    have hltR : ((a.val + 1 : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : a.val + 1 < j)
    have hpos : 0 < ((j : ℝ) - ((a.val + 1 : ℕ) : ℝ)) / (m : ℝ) :=
      div_pos (by linarith) hmR
    exact mul_pos hpos hP0_Pa_PL
  · set lam : ℝ := ((a.val + 1 : ℕ) : ℝ) / (m : ℝ)
    have hlam0 : 0 < lam := div_pos (by exact_mod_cast (by omega : 0 < a.val + 1)) hmR
    have hlam1 : lam < 1 := (div_lt_one hmR).2 (by exact_mod_cast ha)
    have hdecomp : L (P i) =
        (1 - lam) * crossR (P ⟨0, by omega⟩) (P ⟨a.val + 1, by omega⟩) (P i) +
        lam * crossR (P ⟨a.val + 1, by omega⟩) (P i) (P ⟨m + 1, by omega⟩) := by
      unfold L J chordPt lam crossR segPoint; ring
    rw [hdecomp]
    have ht1 : 0 < crossR (P ⟨0, by omega⟩) (P ⟨a.val + 1, by omega⟩) (P i) :=
      crossR_circlePt_pos hε
        (hmono (Fin.mk_lt_mk.2 (by omega)))
        (hmono (show (⟨a.val + 1, by omega⟩ : Fin (m + 2)) < i from Fin.lt_def.2 (by dsimp; omega)))
        (hspan2 _ _ (Fin.lt_def.2 (by dsimp; omega)))
    by_cases him : i.val = m + 1
    · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext him
      have ht2 : crossR (P ⟨a.val + 1, by omega⟩) (P i) (P ⟨m + 1, by omega⟩) = 0 := by
        rw [show P i = P ⟨m + 1, by omega⟩ from congrArg P hi_eq]; unfold crossR; ring
      nlinarith
    · have ht2 : 0 < crossR (P ⟨a.val + 1, by omega⟩) (P i) (P ⟨m + 1, by omega⟩) :=
        crossR_circlePt_pos hε
          (hmono (Fin.lt_def.2 (by dsimp; omega)))
          (hmono (Fin.lt_def.2 (by dsimp; omega)))
          (hspan2 _ _ (Fin.mk_lt_mk.2 (by omega)))
      nlinarith

/-! ### Part 4b: Exact strict convexity of the disk `B̄(c, ε)` and copy separation -/

lemma distSq_segPoint (c A B : ℝ × ℝ) (t : ℝ) :
    distSq c (segPoint A B t) =
      (1 - t) * distSq c A + t * distSq c B - t * (1 - t) * distSq A B := by
  unfold distSq segPoint; ring

lemma distSq_triMap (c A B C : ℝ × ℝ) (u v : ℝ) :
    distSq c (triMap A B C (u, v)) =
      (1 - u - v) * distSq c A + u * distSq c B + v * distSq c C -
      u * (1 - u - v) * distSq A B - v * (1 - u - v) * distSq A C - u * v * distSq B C := by
  unfold distSq triMap; ring

lemma distSq_circlePt (c : ℝ × ℝ) (ε α : ℝ) :
    distSq c (circlePt c ε α) = ε ^ 2 := by
  unfold distSq circlePt unitPt
  have h := Real.cos_sq_add_sin_sq α
  nlinarith

lemma distSq_circlePt_pos {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {α β : ℝ} (h1 : α < β) (h2 : β - α < 2 * Real.pi) :
    0 < distSq (circlePt c ε α) (circlePt c ε β) := by
  have hident : distSq (circlePt c ε α) (circlePt c ε β) =
      4 * ε ^ 2 * (Real.sin ((β - α) / 2)) ^ 2 := by
    unfold distSq circlePt unitPt
    have hc1 := Real.cos_sq_add_sin_sq α
    have hc2 := Real.cos_sq_add_sin_sq β
    have hsub : Real.cos (β - α) = Real.cos β * Real.cos α + Real.sin β * Real.sin α :=
      Real.cos_sub β α
    have hdbl : Real.cos (β - α) = 1 - 2 * (Real.sin ((β - α) / 2)) ^ 2 := by
      have := Real.cos_two_mul ((β - α) / 2)
      have hs := Real.cos_sq_add_sin_sq ((β - α) / 2)
      rw [show 2 * ((β - α) / 2) = β - α by ring] at this
      linarith
    nlinarith
  rw [hident]
  have hs : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

lemma s8Bary_simplex (u : Fin 8) :
    0 ≤ (s8Bary u).1 ∧ 0 ≤ (s8Bary u).2 ∧ (s8Bary u).1 + (s8Bary u).2 ≤ 1 := by
  fin_cases u <;> norm_num [s8Bary, s8TriCoords]

lemma s8Bary_eq_e1_iff (u : Fin 8) : s8Bary u = (1, 0) ↔ u = 7 := by
  fin_cases u <;> norm_num [s8Bary, s8TriCoords]

lemma s8Bary_eq_zero_iff (u : Fin 8) : s8Bary u = (0, 0) ↔ u = 5 := by
  fin_cases u <;> norm_num [s8Bary, s8TriCoords]

lemma s8Bary_interior (u : Fin 8) (h5 : u ≠ 5) (h6 : u ≠ 6) (h7 : u ≠ 7) :
    0 < (s8Bary u).1 ∧ 0 < (s8Bary u).2 ∧ (s8Bary u).1 + (s8Bary u).2 < 1 := by
  fin_cases u <;> first | exact absurd rfl h5 | exact absurd rfl h6 | exact absurd rfl h7 | norm_num [s8Bary, s8TriCoords]

lemma tri_nondeg_copy {m : ℕ} (hm : 1 ≤ m) {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ : Fin (m + 2) → ℝ} (hmono : StrictMono θ)
    (hspan : ∀ i : Fin (m + 2), -Real.pi < θ i ∧ θ i ≤ Real.pi)
    (j : Fin m) :
    let P := fun i : Fin (m + 2) => circlePt c ε (θ i)
    let J := fun k : ℕ => chordPt (m := m) (P ⟨0, by omega⟩) (P ⟨m + 1, by omega⟩) k
    crossR (J j.val) (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) ≠ 0 := by
  intro P J
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hident : crossR (J j.val) (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) =
      -(1 / (m : ℝ)) * crossR (P ⟨0, by omega⟩) (P ⟨j.val + 1, by omega⟩) (P ⟨m + 1, by omega⟩) := by
    unfold J chordPt crossR segPoint; field_simp [hmR.ne']; push_cast; ring
  rw [hident]
  have hpos : 0 < crossR (P ⟨0, by omega⟩) (P ⟨j.val + 1, by omega⟩) (P ⟨m + 1, by omega⟩) :=
    crossR_circlePt_pos hε
      (hmono (Fin.mk_lt_mk.2 (by omega)))
      (hmono (Fin.mk_lt_mk.2 (by have := j.isLt; omega)))
      (by have := (hspan ⟨0, by omega⟩).1; have := (hspan ⟨m + 1, by omega⟩).2; linarith)
  have hneg : -(1 / (m : ℝ)) * crossR (P ⟨0, by omega⟩) (P ⟨j.val + 1, by omega⟩) (P ⟨m + 1, by omega⟩) < 0 := by
    have : 0 < 1 / (m : ℝ) := by positivity
    nlinarith
  exact ne_of_lt hneg

/-- **Disjointness of distinct zigzag triangles**: for `a < b`, the closed triangles `Δ_a` and
`Δ_b` intersect ONLY when `b = a + 1`, and then ONLY at the single shared junction `J_{a+1}`
(barycentric `(1, 0)` in `Δ_a` and `(0, 0)` in `Δ_b`)! -/
lemma copy_tri_inter {m : ℕ} (hm : 1 ≤ m) {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ : Fin (m + 2) → ℝ} (hmono : StrictMono θ)
    (hspan : ∀ i : Fin (m + 2), -Real.pi < θ i ∧ θ i ≤ Real.pi)
    {a b : Fin m} (hab : a.val < b.val)
    {p1 p2 : ℝ × ℝ}
    (hp1 : 0 ≤ p1.1 ∧ 0 ≤ p1.2 ∧ p1.1 + p1.2 ≤ 1)
    (hp2 : 0 ≤ p2.1 ∧ 0 ≤ p2.2 ∧ p2.1 + p2.2 ≤ 1)
    (heq :
      let P := fun i : Fin (m + 2) => circlePt c ε (θ i)
      let J := fun k : ℕ => chordPt (m := m) (P ⟨0, by omega⟩) (P ⟨m + 1, by omega⟩) k
      triMap (J a.val) (J (a.val + 1)) (P ⟨a.val + 1, by omega⟩) p1 =
      triMap (J b.val) (J (b.val + 1)) (P ⟨b.val + 1, by omega⟩) p2) :
    b.val = a.val + 1 ∧ p1 = (1, 0) ∧ p2 = (0, 0) := by
  set P := fun i : Fin (m + 2) => circlePt c ε (θ i)
  set J := fun k : ℕ => chordPt (m := m) (P ⟨0, by omega⟩) (P ⟨m + 1, by omega⟩) k
  set L := fun q : ℝ × ℝ => crossR (J (a.val + 1)) (P ⟨a.val + 1, by omega⟩) q
  have ha : a.val + 1 < m := by omega
  obtain ⟨hJlt, hJeq, hPeq, hJgt, hPgt⟩ := zigzag_sep_signs hm hε hmono hspan a ha
  have h1_le : L (triMap (J a.val) (J (a.val + 1)) (P ⟨a.val + 1, by omega⟩) p1) ≤ 0 := by
    rw [show L (triMap (J a.val) (J (a.val + 1)) (P ⟨a.val + 1, by omega⟩) p1) =
        (1 - p1.1 - p1.2) * L (J a.val) + p1.1 * L (J (a.val + 1)) + p1.2 * L (P ⟨a.val + 1, by omega⟩) from
      crossR_triMap _ _ _ _ _ p1]
    have hJa : L (J a.val) < 0 := hJlt a.val le_rfl
    have hJa1 : L (J (a.val + 1)) = 0 := hJeq
    have hPa1 : L (P ⟨a.val + 1, by omega⟩) = 0 := hPeq
    nlinarith
  have h2_ge : 0 ≤ L (triMap (J b.val) (J (b.val + 1)) (P ⟨b.val + 1, by omega⟩) p2) := by
    rw [show L (triMap (J b.val) (J (b.val + 1)) (P ⟨b.val + 1, by omega⟩) p2) =
        (1 - p2.1 - p2.2) * L (J b.val) + p2.1 * L (J (b.val + 1)) + p2.2 * L (P ⟨b.val + 1, by omega⟩) from
      crossR_triMap _ _ _ _ _ p2]
    have hJb : 0 ≤ L (J b.val) := by
      by_cases hb1 : b.val = a.val + 1
      · rw [hb1]; exact le_of_eq hJeq.symm
      · exact le_of_lt (hJgt b.val (by omega))
    have hJb1 : 0 < L (J (b.val + 1)) := hJgt (b.val + 1) (by omega)
    have hPb1 : 0 < L (P ⟨b.val + 1, by omega⟩) := hPgt ⟨b.val + 1, by omega⟩ (by dsimp; omega)
    nlinarith
  have hL2_zero : L (triMap (J b.val) (J (b.val + 1)) (P ⟨b.val + 1, by omega⟩) p2) = 0 := by
    dsimp only at heq; rw [← heq] at h2_ge ⊢; linarith
  rw [show L (triMap (J b.val) (J (b.val + 1)) (P ⟨b.val + 1, by omega⟩) p2) =
      (1 - p2.1 - p2.2) * L (J b.val) + p2.1 * L (J (b.val + 1)) + p2.2 * L (P ⟨b.val + 1, by omega⟩) from
    crossR_triMap _ _ _ _ _ p2] at hL2_zero
  have hJb_ge : 0 ≤ L (J b.val) := by
    by_cases hb1 : b.val = a.val + 1
    · rw [hb1]; exact le_of_eq hJeq.symm
    · exact le_of_lt (hJgt b.val (by omega))
  have hJb1 : 0 < L (J (b.val + 1)) := hJgt (b.val + 1) (by omega)
  have hPb1 : 0 < L (P ⟨b.val + 1, by omega⟩) := hPgt ⟨b.val + 1, by omega⟩ (by dsimp; omega)
  have hp21 : p2.1 = 0 := by nlinarith
  have hp22 : p2.2 = 0 := by nlinarith
  have hJb_zero : L (J b.val) = 0 := by nlinarith
  have hb_eq : b.val = a.val + 1 := by
    by_contra hne
    have := hJgt b.val (by omega)
    linarith
  have hp2_eq : p2 = (0, 0) := Prod.ext hp21 hp22
  have hpt : triMap (J a.val) (J (a.val + 1)) (P ⟨a.val + 1, by omega⟩) p1 =
      triMap (J a.val) (J (a.val + 1)) (P ⟨a.val + 1, by omega⟩) (1, 0) := by
    dsimp only at heq
    rw [heq, hp2_eq, triMap_zero, triMap_e1, hb_eq]
  have hnd := tri_nondeg_copy (c := c) hm hε hmono hspan a
  have hp1_eq : p1 = (1, 0) := triMap_injective hnd hpt
  exact ⟨hb_eq, hp1_eq, hp2_eq⟩

/-- Every vertex of `ChainVert m` belongs to some copy `j : Fin m`. -/
lemma exists_chainCopy {m : ℕ} (hm : 1 ≤ m) (z : ChainVert m) :
    ∃ j : Fin m, ∃ u : Fin 8, chainCopy j u = z := by
  cases z with
  | init => exact ⟨⟨0, hm⟩, 5, by simp [chainCopy]⟩
  | body j u =>
    rcases u with ⟨u, hu⟩
    interval_cases u
    · exact ⟨j, 0, rfl⟩
    · exact ⟨j, 1, rfl⟩
    · exact ⟨j, 2, rfl⟩
    · exact ⟨j, 3, rfl⟩
    · exact ⟨j, 4, rfl⟩
    · exact ⟨j, 6, rfl⟩
    · exact ⟨j, 7, rfl⟩

/-- Every point of `chainPos` lies in `B̄(c, ε)`, and lies on the boundary circle `∂B(c, ε)`
if and only if the vertex is one of the `m + 2` outer terminals `chainTerm hm k`. -/
lemma chainPos_distSq_le {m : ℕ} (hm : 1 ≤ m) {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ : Fin (m + 2) → ℝ} (hmono : StrictMono θ)
    (hspan : ∀ i : Fin (m + 2), -Real.pi < θ i ∧ θ i ≤ Real.pi)
    (z : ChainVert m) :
    distSq c (chainPos hm c ε θ z) ≤ ε ^ 2 ∧
    (distSq c (chainPos hm c ε θ z) = ε ^ 2 → ∃ k : Fin (m + 2), z = chainTerm hm k) := by
  have hP0PL : 0 < distSq (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) :=
    distSq_circlePt_pos hε
      (hmono (show (⟨0, by omega⟩ : Fin (m + 2)) < ⟨m + 1, by omega⟩ by simp [Fin.lt_def]))
      (by have := (hspan ⟨0, by omega⟩).1; have := (hspan ⟨m + 1, by omega⟩).2; linarith)
  have hJ_le : ∀ k ≤ m,
      distSq c (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) k) ≤ ε ^ 2 := by
    intro k hk
    unfold chordPt
    rw [distSq_segPoint, distSq_circlePt, distSq_circlePt]
    have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have ht0 : 0 ≤ (k : ℝ) / m := by positivity
    have ht1 : (k : ℝ) / m ≤ 1 := (div_le_one hmR).2 (by exact_mod_cast hk)
    have hterm : 0 ≤ ((k : ℝ) / m) * (1 - (k : ℝ) / m) * distSq (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (le_of_lt hP0PL)
    linarith
  have hJ_lt : ∀ k, 0 < k → k < m →
      distSq c (chordPt (m := m) (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) k) < ε ^ 2 := by
    intro k hk0 hkm
    unfold chordPt
    rw [distSq_segPoint, distSq_circlePt, distSq_circlePt]
    have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have ht0 : 0 < (k : ℝ) / m := div_pos (by exact_mod_cast hk0) hmR
    have ht1 : (k : ℝ) / m < 1 := (div_lt_one hmR).2 (by exact_mod_cast hkm)
    have hterm : 0 < ((k : ℝ) / m) * (1 - (k : ℝ) / m) * distSq (circlePt c ε (θ ⟨0, by omega⟩)) (circlePt c ε (θ ⟨m + 1, by omega⟩)) :=
      mul_pos (mul_pos ht0 (sub_pos.2 ht1)) hP0PL
    linarith
  obtain ⟨j, u, rfl⟩ := exists_chainCopy hm z
  rw [chainPos_copy]
  set P := fun i : Fin (m + 2) => circlePt c ε (θ i)
  set J := fun k : ℕ => chordPt (m := m) (P ⟨0, by omega⟩) (P ⟨m + 1, by omega⟩) k
  have hA : distSq c (J j.val) ≤ ε ^ 2 := hJ_le j.val (by omega)
  have hB : distSq c (J (j.val + 1)) ≤ ε ^ 2 := hJ_le (j.val + 1) (by omega)
  have hC : distSq c (P ⟨j.val + 1, by omega⟩) = ε ^ 2 := distSq_circlePt c ε _
  obtain ⟨hu1, hu2, hu12⟩ := s8Bary_simplex u
  have hAB : 0 ≤ distSq (J j.val) (J (j.val + 1)) := distSq_nonneg _ _
  have hAC : 0 ≤ distSq (J j.val) (P ⟨j.val + 1, by omega⟩) := distSq_nonneg _ _
  have hBC : 0 ≤ distSq (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) := distSq_nonneg _ _
  have hle : distSq c (triMap (J j.val) (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) (s8Bary u)) ≤ ε ^ 2 := by
    rw [show s8Bary u = ((s8Bary u).1, (s8Bary u).2) from rfl, distSq_triMap]
    have h1 : 0 ≤ (s8Bary u).1 * (1 - (s8Bary u).1 - (s8Bary u).2) * distSq (J j.val) (J (j.val + 1)) :=
      mul_nonneg (mul_nonneg hu1 (by linarith)) hAB
    have h2 : 0 ≤ (s8Bary u).2 * (1 - (s8Bary u).1 - (s8Bary u).2) * distSq (J j.val) (P ⟨j.val + 1, by omega⟩) :=
      mul_nonneg (mul_nonneg hu2 (by linarith)) hAC
    have h3 : 0 ≤ (s8Bary u).1 * (s8Bary u).2 * distSq (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) :=
      mul_nonneg (mul_nonneg hu1 hu2) hBC
    nlinarith
  refine ⟨hle, fun heq => ?_⟩
  by_cases h5 : u = 5
  · subst h5
    rw [s8Bary_p0, triMap_zero] at heq
    by_cases hj0 : j.val = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩; simp [chainCopy, chainTerm, hj0]
    · exfalso; have := hJ_lt j.val (by omega) j.isLt; linarith
  · by_cases h6 : u = 6
    · subst h6
      refine ⟨⟨j.val + 1, by omega⟩, ?_⟩; simp [chainCopy, chainTerm, j.isLt]
    · by_cases h7 : u = 7
      · subst h7
        rw [s8Bary_r0, triMap_e1] at heq
        by_cases hjm : j.val + 1 = m
        · refine ⟨⟨m + 1, by omega⟩, ?_⟩
          have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [chainCopy, chainTerm, hj_eq]
        · exfalso; have := hJ_lt (j.val + 1) (by omega) (by omega); linarith
      · exfalso
        obtain ⟨hp1, hp2, hp12⟩ := s8Bary_interior u h5 h6 h7
        have hnd := tri_nondeg_copy (c := c) hm hε hmono hspan j
        have hAB_pos : 0 < distSq (J j.val) (J (j.val + 1)) := by
          apply distSq_pos_of_ne
          intro hEq
          apply hnd
          change crossR (J j.val) (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) = 0
          rw [hEq]; unfold crossR; ring
        rw [show s8Bary u = ((s8Bary u).1, (s8Bary u).2) from rfl, distSq_triMap] at heq
        have h1 : 0 < (s8Bary u).1 * (1 - (s8Bary u).1 - (s8Bary u).2) * distSq (J j.val) (J (j.val + 1)) :=
          mul_pos (mul_pos hp1 (by linarith)) hAB_pos
        have h2 : 0 ≤ (s8Bary u).2 * (1 - (s8Bary u).1 - (s8Bary u).2) * distSq (J j.val) (P ⟨j.val + 1, by omega⟩) :=
          mul_nonneg (mul_nonneg hp2.le (by linarith)) hAC
        have h3 : 0 ≤ (s8Bary u).1 * (s8Bary u).2 * distSq (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) :=
          mul_nonneg (mul_nonneg hp1.le hp2.le) hBC
        nlinarith

/-- Straight-line embedding of the standalone `m`-copy `S_8` chain (`chainAdj`). -/
lemma chainPos_isStraightLine {m : ℕ} (hm : 1 ≤ m) {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ : Fin (m + 2) → ℝ} (hmono : StrictMono θ)
    (hspan : ∀ i : Fin (m + 2), -Real.pi < θ i ∧ θ i ≤ Real.pi) :
    Function.Injective (chainPos hm c ε θ) ∧
    (∀ x y w : ChainVert m, chainAdj x y → w ≠ x → w ≠ y →
      chainPos hm c ε θ w ∉ ClosedSeg (chainPos hm c ε θ x) (chainPos hm c ε θ y)) ∧
    (∀ x y z w : ChainVert m, chainAdj x y → chainAdj z w →
      x ≠ z → x ≠ w → y ≠ z → y ≠ w →
      Disjoint (ClosedSeg (chainPos hm c ε θ x) (chainPos hm c ε θ y))
               (ClosedSeg (chainPos hm c ε θ z) (chainPos hm c ε θ w))) := by
  set P := fun i : Fin (m + 2) => circlePt c ε (θ i)
  set J := fun k : ℕ => chordPt (m := m) (P ⟨0, by omega⟩) (P ⟨m + 1, by omega⟩) k
  have hcopy_emb : ∀ j : Fin m,
      IsStraightLineEmbedding splitter8 (fun u => chainPos hm c ε θ (chainCopy j u)) := by
    intro j
    have heq : (fun u => chainPos hm c ε θ (chainCopy j u)) =
        fun u => triMap (J j.val) (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) (s8Bary u) := by
      funext u; exact chainPos_copy hm c ε θ j u
    rw [heq]
    exact triMap_isStraightLine s8Bary_isStraightLine (tri_nondeg_copy hm hε hmono hspan j)
  have hseg_tri : ∀ (j : Fin m) (u1 u2 : Fin 8) (p : ℝ × ℝ),
      p ∈ ClosedSeg (chainPos hm c ε θ (chainCopy j u1)) (chainPos hm c ε θ (chainCopy j u2)) →
      ∃ q : ℝ × ℝ, (0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1) ∧
        p = triMap (J j.val) (J (j.val + 1)) (P ⟨j.val + 1, by omega⟩) q := by
    intro j u1 u2 p ⟨t, ht0, ht1, hp⟩
    rw [chainPos_copy, chainPos_copy] at hp
    refine ⟨segPoint (s8Bary u1) (s8Bary u2) t, ?_, ?_⟩
    · obtain ⟨a1, a2, a12⟩ := s8Bary_simplex u1
      obtain ⟨b1, b2, b12⟩ := s8Bary_simplex u2
      unfold segPoint; dsimp only; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [triMap_segPoint, hp]
  have hinj : Function.Injective (chainPos hm c ε θ) := by
    intro z1 z2 hpos
    obtain ⟨j1, u1, rfl⟩ := exists_chainCopy hm z1
    obtain ⟨j2, u2, rfl⟩ := exists_chainCopy hm z2
    rcases lt_trichotomy j1.val j2.val with hlt | heq | hgt
    · rw [chainPos_copy, chainPos_copy] at hpos
      obtain ⟨hj, h1, h2⟩ := copy_tri_inter hm hε hmono hspan hlt (s8Bary_simplex u1) (s8Bary_simplex u2) hpos
      have hu1 : u1 = 7 := (s8Bary_eq_e1_iff u1).1 h1
      have hu2 : u2 = 5 := (s8Bary_eq_zero_iff u2).1 h2
      subst hu1; subst hu2
      simp only [chainCopy]
      have hj20 : j2.val ≠ 0 := by omega
      simp only [hj20, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · have hj : j1 = j2 := Fin.ext heq
      subst hj
      exact congrArg (chainCopy j1) ((hcopy_emb j1).1 hpos)
    · rw [chainPos_copy, chainPos_copy] at hpos
      obtain ⟨hj, h2, h1⟩ := copy_tri_inter hm hε hmono hspan hgt (s8Bary_simplex u2) (s8Bary_simplex u1) hpos.symm
      have hu2 : u2 = 7 := (s8Bary_eq_e1_iff u2).1 h2
      have hu1 : u1 = 5 := (s8Bary_eq_zero_iff u1).1 h1
      subst hu1; subst hu2
      simp only [chainCopy]
      have hj10 : j1.val ≠ 0 := by omega
      simp only [hj10, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  refine ⟨hinj, ?_, ?_⟩
  · -- No vertex on non-incident chain edge
    rintro x y w ⟨j, ux, uy, hadj, rfl, rfl⟩ hwx hwy hmem
    obtain ⟨k, uw, rfl⟩ := exists_chainCopy hm w
    rcases lt_trichotomy j.val k.val with hlt | heq | hgt
    · obtain ⟨q, hq, hp⟩ := hseg_tri j ux uy _ hmem
      rw [chainPos_copy] at hp
      obtain ⟨hjk, hq1, huw⟩ := copy_tri_inter hm hε hmono hspan hlt hq (s8Bary_simplex uw) hp.symm
      have huw5 : uw = 5 := (s8Bary_eq_zero_iff uw).1 huw
      subst huw5
      have hshared : chainCopy k 5 = chainCopy j 7 := by
        simp only [chainCopy]
        have hk0 : k.val ≠ 0 := by omega
        simp only [hk0, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hshared] at hmem hwx hwy
      exact (hcopy_emb j).2.1 ux uy 7 hadj (fun h => hwx (congrArg (chainCopy j) h))
        (fun h => hwy (congrArg (chainCopy j) h)) hmem
    · have hj : j = k := Fin.ext heq; subst hj
      exact (hcopy_emb j).2.1 ux uy uw hadj (fun h => hwx (congrArg (chainCopy j) h))
        (fun h => hwy (congrArg (chainCopy j) h)) hmem
    · obtain ⟨q, hq, hp⟩ := hseg_tri j ux uy _ hmem
      rw [chainPos_copy] at hp
      obtain ⟨hkj, huw, hq0⟩ := copy_tri_inter hm hε hmono hspan hgt (s8Bary_simplex uw) hq hp
      have huw7 : uw = 7 := (s8Bary_eq_e1_iff uw).1 huw
      subst huw7
      have hshared : chainCopy k 7 = chainCopy j 5 := by
        simp only [chainCopy]
        have hj0 : j.val ≠ 0 := by omega
        simp only [hj0, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hshared] at hmem hwx hwy
      exact (hcopy_emb j).2.1 ux uy 5 hadj (fun h => hwx (congrArg (chainCopy j) h))
        (fun h => hwy (congrArg (chainCopy j) h)) hmem
  · -- Disjoint chain edges do not intersect
    rintro x y z w ⟨j, ux, uy, hadj1, rfl, rfl⟩ ⟨k, uz, uw, hadj2, rfl, rfl⟩ hxz hxw hyz hyw
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases lt_trichotomy j.val k.val with hlt | heq | hgt
    · obtain ⟨q1, hq1, hp1'⟩ := hseg_tri j ux uy p hp1
      obtain ⟨q2, hq2, hp2'⟩ := hseg_tri k uz uw p hp2
      obtain ⟨hjk, hq1e, hq2e⟩ := copy_tri_inter hm hε hmono hspan hlt hq1 hq2 (hp1'.symm.trans hp2')
      have hp_eq1 : p = chainPos hm c ε θ (chainCopy j 7) := by
        rw [hp1', hq1e, chainPos_copy, s8Bary_r0]
      have hp_eq2 : p = chainPos hm c ε θ (chainCopy k 5) := by
        rw [hp2', hq2e, chainPos_copy, s8Bary_p0]
      have hshared : chainCopy j 7 = chainCopy k 5 := hinj (hp_eq1.symm.trans hp_eq2)
      have h7_mem : (7 : Fin 8) = ux ∨ (7 : Fin 8) = uy := by
        by_contra h
        push Not at h
        exact (hcopy_emb j).2.1 ux uy 7 hadj1 h.1 h.2 (by simpa [← hp_eq1] using hp1)
      have h5_mem : (5 : Fin 8) = uz ∨ (5 : Fin 8) = uw := by
        by_contra h
        push Not at h
        exact (hcopy_emb k).2.1 uz uw 5 hadj2 h.1 h.2 (by simpa [← hp_eq2] using hp2)
      rcases h7_mem with rfl | rfl <;> rcases h5_mem with rfl | rfl
      · exact hxz hshared
      · exact hxw hshared
      · exact hyz hshared
      · exact hyw hshared
    · have hj : j = k := Fin.ext heq; subst hj
      exact Set.disjoint_left.1 ((hcopy_emb j).2.2 ux uy uz uw hadj1 hadj2
        (fun h => hxz (congrArg (chainCopy j) h))
        (fun h => hxw (congrArg (chainCopy j) h))
        (fun h => hyz (congrArg (chainCopy j) h))
        (fun h => hyw (congrArg (chainCopy j) h))) hp1 hp2
    · obtain ⟨q1, hq1, hp1'⟩ := hseg_tri j ux uy p hp1
      obtain ⟨q2, hq2, hp2'⟩ := hseg_tri k uz uw p hp2
      obtain ⟨hkj, hq2e, hq1e⟩ := copy_tri_inter hm hε hmono hspan hgt hq2 hq1 (hp2'.symm.trans hp1')
      have hp_eq1 : p = chainPos hm c ε θ (chainCopy j 5) := by
        rw [hp1', hq1e, chainPos_copy, s8Bary_p0]
      have hp_eq2 : p = chainPos hm c ε θ (chainCopy k 7) := by
        rw [hp2', hq2e, chainPos_copy, s8Bary_r0]
      have hshared : chainCopy j 5 = chainCopy k 7 := hinj (hp_eq1.symm.trans hp_eq2)
      have h5_mem : (5 : Fin 8) = ux ∨ (5 : Fin 8) = uy := by
        by_contra h
        push Not at h
        exact (hcopy_emb j).2.1 ux uy 5 hadj1 h.1 h.2 (by simpa [← hp_eq1] using hp1)
      have h7_mem : (7 : Fin 8) = uz ∨ (7 : Fin 8) = uw := by
        by_contra h
        push Not at h
        exact (hcopy_emb k).2.1 uz uw 7 hadj2 h.1 h.2 (by simpa [← hp_eq2] using hp2)
      rcases h5_mem with rfl | rfl <;> rcases h7_mem with rfl | rfl
      · exact hxz hshared
      · exact hxw hshared
      · exact hyz hshared
      · exact hyw hshared

/-- **Single-vertex `S_8`-chain straight-line planarity** (`Proposition~\ref{planar-deg4}`):
for ANY finite planar graph `G` and ANY vertex `v` of degree `m + 2 ≥ 3`, there exists a
neighbor-angle ordering `slot : { u : V // G.Adj v u } ≃ Fin (m + 2)` such that
`spreadVertexGraph G v hm slot` is genuinely straight-line planar in `ℝ²`! -/
theorem spreadVertexGraph_isPlanar
    {G : SimpleGraph V} [DecidableRel G.Adj] (hplan : IsPlanar G) (v : V) {m : ℕ} (hm : 1 ≤ m)
    (hdeg : Fintype.card { u : V // G.Adj v u } = m + 2) :
    ∃ slot : { u : V // G.Adj v u } ≃ Fin (m + 2),
      IsPlanar (spreadVertexGraph G v hm slot) := by
  classical
  obtain ⟨pos, hpos⟩ := hplan
  -- Step 1: Order the `m + 2` neighbors of `v` by strictly increasing ray angle in `(-π, π]`.
  let ang : { u : V // G.Adj v u } → ℝ := fun w => vecAngle (pos w.1 - pos v)
  have hang_inj : Function.Injective ang := neighbor_vecAngle_injective hpos v
  let S : Finset ℝ := Finset.univ.image ang
  have hScard : S.card = m + 2 := by
    rw [Finset.card_image_of_injective _ hang_inj, Finset.card_univ, hdeg]
  let ord : Fin (m + 2) ↪o ℝ := S.orderEmbOfFin hScard
  have hord_mem : ∀ k : Fin (m + 2), ord k ∈ S := fun k => S.orderEmbOfFin_mem hScard k
  -- Build `slot : { u // G.Adj v u } ≃ Fin (m + 2)` with `ord (slot w) = ang w`.
  have hsurj : ∀ k : Fin (m + 2), ∃ w : { u : V // G.Adj v u }, ang w = ord k := by
    intro k; obtain ⟨w, _, hw⟩ := Finset.mem_image.1 (hord_mem k); exact ⟨w, hw⟩
  let invFun : Fin (m + 2) → { u : V // G.Adj v u } := fun k => Classical.choose (hsurj k)
  have hinv_ang : ∀ k : Fin (m + 2), ang (invFun k) = ord k := fun k => Classical.choose_spec (hsurj k)
  have hinv_inj : Function.Injective invFun := fun k1 k2 h =>
    ord.injective ((hinv_ang k1).symm.trans ((congrArg ang h).trans (hinv_ang k2)))
  have hinv_bij : Function.Bijective invFun :=
    (Fintype.bijective_iff_injective_and_card invFun).2 ⟨hinv_inj, by rw [Fintype.card_fin, hdeg]⟩
  let slot : { u : V // G.Adj v u } ≃ Fin (m + 2) := (Equiv.ofBijective invFun hinv_bij).symm
  let θ : Fin (m + 2) → ℝ := fun k => ord k
  have hθ_mono : StrictMono θ := ord.strictMono
  have hθ_span : ∀ k : Fin (m + 2), -Real.pi < θ k ∧ θ k ≤ Real.pi := fun k => by
    rw [show θ k = ang (invFun k) from (hinv_ang k).symm]; exact vecAngle_range _
  have hslot_ang : ∀ w : { u : V // G.Adj v u }, θ (slot w) = ang w := by
    intro w
    change ord (slot w) = ang w
    rw [← hinv_ang (slot w)]
    change ang ((Equiv.ofBijective invFun hinv_bij) ((Equiv.ofBijective invFun hinv_bij).symm w)) = ang w
    rw [Equiv.apply_symm_apply]
  -- Step 2: Choose `ε > 0` strictly smaller than distances from `pos v` to all other vertices
  -- and all non-incident edge segments of `G`.
  let c : ℝ × ℝ := pos v
  let badPairs : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter fun xy =>
      (xy.1 ≠ v ∧ xy.2 ≠ v) ∧ (xy.1 = xy.2 ∨ G.Adj xy.1 xy.2)
  have hbad_pos : ∀ xy ∈ badPairs, ∃ δ > 0, ∀ p ∈ ClosedSeg (pos xy.1) (pos xy.2), δ ≤ distSq c p := by
    intro xy hxy
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hc_not : c ∉ ClosedSeg (pos xy.1) (pos xy.2) := by
      rcases hxy.2 with heq | hadj
      · rintro ⟨t, _, _, hpt⟩
        rw [heq] at hpt
        have hseg : segPoint (pos xy.2) (pos xy.2) t = pos xy.2 := by unfold segPoint; ext <;> ring
        rw [hseg] at hpt
        exact hxy.1.2 (hpos.1 hpt.symm)
      · exact hpos.2.1 xy.1 xy.2 v hadj hxy.1.1.symm hxy.1.2.symm
    exact exists_distSq_pos_seg hc_not
  choose δ_fn hδ_pos hδ_le using hbad_pos
  -- Take `r2 = min (1, min_{xy ∈ badPairs} δ_fn xy) / 2 > 0`, and `ε = √r2 > 0`.
  let r2 : ℝ :=
    if hne : badPairs.Nonempty then
      min 1 (badPairs.inf' hne fun xy => if h : xy ∈ badPairs then δ_fn xy h else 1) / 2
    else 1 / 2
  have hr2_pos : 0 < r2 := by
    dsimp only [r2]
    split_ifs with hne
    · have hinf_pos : 0 < badPairs.inf' hne (fun xy => if h : xy ∈ badPairs then δ_fn xy h else 1) := by
        rw [Finset.lt_inf'_iff]
        intro xy hxy; simp only [hxy, ↓reduceDIte]; exact hδ_pos xy hxy
      have : 0 < min 1 (badPairs.inf' hne (fun xy => if h : xy ∈ badPairs then δ_fn xy h else 1)) :=
        lt_min one_pos hinf_pos
      linarith
    · norm_num
  let ε : ℝ := Real.sqrt r2
  have hε_pos : 0 < ε := Real.sqrt_pos.2 hr2_pos
  have hε_sq : ε ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  have hε_lt_bad : ∀ (x y : V), x ≠ v → y ≠ v → (x = y ∨ G.Adj x y) →
      ∀ p ∈ ClosedSeg (pos x) (pos y), ε ^ 2 < distSq c p := by
    intro x y hx hy hxy p hp
    have hmem : (x, y) ∈ badPairs :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hx, hy⟩, hxy⟩
    have hne : badPairs.Nonempty := ⟨(x, y), hmem⟩
    have hle1 : badPairs.inf' hne (fun ab => if h : ab ∈ badPairs then δ_fn ab h else 1) ≤ δ_fn (x, y) hmem := by
      have := Finset.inf'_le (f := fun ab => if h : ab ∈ badPairs then δ_fn ab h else 1) hmem
      simp only [hmem, ↓reduceDIte] at this
      exact this
    have hle2 : r2 ≤ δ_fn (x, y) hmem / 2 := by
      dsimp only [r2]; simp only [hne, ↓reduceDIte]
      have : min 1 (badPairs.inf' hne fun ab => if h : ab ∈ badPairs then δ_fn ab h else 1) ≤ δ_fn (x, y) hmem :=
        (min_le_right _ _).trans hle1
      linarith
    have hdp := hδ_le (x, y) hmem p hp
    have hposd := hδ_pos (x, y) hmem
    linarith
  have hε_lt_vert : ∀ u : V, u ≠ v → ε ^ 2 < distSq c (pos u) := fun u hu =>
    hε_lt_bad u u hu hu (Or.inl rfl) (pos u) ⟨0, le_rfl, zero_le_one, by unfold segPoint; ext <;> ring⟩
  -- Step 3: Key properties of external edges `ClosedSeg (P (slot w)) (pos w)`.
  have hext_ray : ∀ (w : { u : V // G.Adj v u }),
      let Pw := circlePt c ε (θ (slot w))
      (∀ p ∈ ClosedSeg Pw (pos w.1), p ∈ ClosedSeg (pos v) (pos w.1)) ∧
      (∀ p ∈ ClosedSeg Pw (pos w.1), ε ^ 2 ≤ distSq c p ∧ (distSq c p = ε ^ 2 → p = Pw)) ∧
      (∀ p ∈ ClosedSeg Pw (pos w.1), ∃ s > 0, p = circlePt c s (θ (slot w))) := by
    intro w
    have hne : pos w.1 - pos v ≠ (0, 0) := fun h =>
      G.ne_of_adj w.2 (hpos.1 (Prod.ext (sub_eq_zero.1 (congrArg Prod.fst h))
        (sub_eq_zero.1 (congrArg Prod.snd h)))).symm
    set r := Real.sqrt ((pos w.1 - pos v).1 ^ 2 + (pos w.1 - pos v).2 ^ 2)
    obtain ⟨hr_pos, hr_eq⟩ := vec_eq_norm_unitPt hne
    have hr_sq : r ^ 2 = distSq c (pos w.1) := by
      change (Real.sqrt ((pos w.1 - pos v).1 ^ 2 + (pos w.1 - pos v).2 ^ 2)) ^ 2 = distSq (pos v) (pos w.1)
      rw [Real.sq_sqrt (by positivity)]
      unfold distSq; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hε_lt_r : ε < r := by
      have hsq : ε ^ 2 < r ^ 2 := by rw [hr_sq]; exact hε_lt_vert w.1 (G.ne_of_adj w.2).symm
      nlinarith
    have hPw_eq : circlePt c ε (θ (slot w)) = segPoint (pos v) (pos w.1) (ε / r) := by
      have h1 : pos w.1 = circlePt c r (θ (slot w)) := by
        rw [hslot_ang w]
        have hx : (pos w.1).1 - (pos v).1 = r * (unitPt (vecAngle (pos w.1 - pos v))).1 := by
          simpa [r] using congrArg Prod.fst hr_eq
        have hy : (pos w.1).2 - (pos v).2 = r * (unitPt (vecAngle (pos w.1 - pos v))).2 := by
          simpa [r] using congrArg Prod.snd hr_eq
        unfold circlePt c ang; ext <;> dsimp only <;> linarith
      have hrne : r ≠ 0 := hr_pos.ne'
      rw [h1]; unfold circlePt segPoint c; ext <;> (dsimp only; field_simp [hrne]; ring)
    have hpt_form : ∀ p ∈ ClosedSeg (circlePt c ε (θ (slot w))) (pos w.1),
        ∃ t ∈ Set.Icc (0 : ℝ) 1, p = circlePt c ((1 - t) * ε + t * r) (θ (slot w)) := by
      rintro p ⟨t, ht0, ht1, rfl⟩
      refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
      have h1 : pos w.1 = circlePt c r (θ (slot w)) := by
        rw [hslot_ang w]
        have hx : (pos w.1).1 - (pos v).1 = r * (unitPt (vecAngle (pos w.1 - pos v))).1 := by
          simpa [r] using congrArg Prod.fst hr_eq
        have hy : (pos w.1).2 - (pos v).2 = r * (unitPt (vecAngle (pos w.1 - pos v))).2 := by
          simpa [r] using congrArg Prod.snd hr_eq
        unfold circlePt c ang; ext <;> dsimp only <;> linarith
      rw [h1]; unfold circlePt segPoint; ext <;> dsimp only <;> ring
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨t, ht0, ht1, rfl⟩
      refine ⟨(1 - t) * (ε / r) + t, ?_, ?_, ?_⟩
      · have : 0 < ε / r := div_pos hε_pos hr_pos; nlinarith
      · have : ε / r < 1 := (div_lt_one hr_pos).2 hε_lt_r; nlinarith
      · rw [hPw_eq]; unfold segPoint; ext <;> ring
    · intro p hp
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hpt_form p hp
      rw [distSq_circlePt]
      have hs_ge : ε ≤ (1 - t) * ε + t * r := by nlinarith
      refine ⟨by nlinarith, fun heq => ?_⟩
      have hs_eq : (1 - t) * ε + t * r = ε := by nlinarith
      have ht_zero : t = 0 := by nlinarith
      rw [ht_zero]; simp
    · intro p hp
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hpt_form p hp
      exact ⟨(1 - t) * ε + t * r, by nlinarith, rfl⟩
  -- Step 4: Define the straight-line embedding `pos'` of `spreadVertexGraph G v hm slot`.
  let pos' : SpreadVert V v m → ℝ × ℝ
    | Sum.inl u => pos u.1
    | Sum.inr z => chainPos hm c ε θ z
  obtain ⟨hch_inj, hch_voe, hch_disj⟩ := chainPos_isStraightLine (c := c) hm hε_pos hθ_mono hθ_span
  have hch_seg_le : ∀ z1 z2 : ChainVert m, z1 ≠ z2 → ∀ p ∈ ClosedSeg (chainPos hm c ε θ z1) (chainPos hm c ε θ z2),
      distSq c p ≤ ε ^ 2 ∧ (distSq c p = ε ^ 2 → p = chainPos hm c ε θ z1 ∨ p = chainPos hm c ε θ z2) := by
    rintro z1 z2 hne p ⟨t, ht0, ht1, rfl⟩
    have h1 := (chainPos_distSq_le (c := c) hm hε_pos hθ_mono hθ_span z1).1
    have h2 := (chainPos_distSq_le (c := c) hm hε_pos hθ_mono hθ_span z2).1
    have hd : 0 < distSq (chainPos hm c ε θ z1) (chainPos hm c ε θ z2) :=
      distSq_pos_of_ne (fun h => hne (hch_inj h))
    rw [distSq_segPoint]
    have hterm_nn : 0 ≤ t * (1 - t) * distSq (chainPos hm c ε θ z1) (chainPos hm c ε θ z2) :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) hd.le
    refine ⟨by nlinarith, fun heq => ?_⟩
    have hterm0 : t * (1 - t) * distSq (chainPos hm c ε θ z1) (chainPos hm c ε θ z2) = 0 := by nlinarith
    have ht01 : t * (1 - t) = 0 := (mul_eq_zero.1 hterm0).resolve_right hd.ne'
    rcases mul_eq_zero.1 ht01 with ht0' | ht1'
    · left; rw [ht0']; unfold segPoint; ext <;> ring
    · right
      have ht1'' : t = 1 := by linarith
      rw [ht1'']; unfold segPoint; ext <;> ring
  have hcircle_ray_inj : ∀ {s1 s2 : ℝ} {α β : ℝ}, 0 < s1 → 0 < s2 →
      -Real.pi < α → α ≤ Real.pi → -Real.pi < β → β ≤ Real.pi →
      circlePt c s1 α = circlePt c s2 β → α = β := by
    intro s1 s2 α β hs1 hs2 hα1 hα2 hβ1 hβ2 hEq
    have hsq : s1 ^ 2 = s2 ^ 2 := by
      have h1 := distSq_circlePt c s1 α; have h2 := distSq_circlePt c s2 β
      rw [hEq] at h1; linarith
    have hs : s1 = s2 := by nlinarith
    subst hs
    have hux : Real.cos α = Real.cos β := by
      have hx := congrArg Prod.fst hEq; dsimp [circlePt, unitPt] at hx; nlinarith
    have huy : Real.sin α = Real.sin β := by
      have hy := congrArg Prod.snd hEq; dsimp [circlePt, unitPt] at hy; nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := distSq_circlePt_pos (c := c) hs1 hlt (by linarith)
      rw [hEq] at this; unfold distSq at this; linarith
    · have := distSq_circlePt_pos (c := c) hs1 hgt (by linarith)
      rw [hEq] at this; unfold distSq at this; linarith
  refine ⟨slot, pos', ?_, ?_, ?_⟩
  · -- Injectivity of `pos'`
    intro x y hxy
    cases x with
    | inl u1 =>
      cases y with
      | inl u2 => exact congrArg Sum.inl (Subtype.ext (hpos.1 hxy))
      | inr z2 =>
        exfalso
        have h1 := hε_lt_vert u1.1 u1.2
        have h2 := (chainPos_distSq_le (c := c) hm hε_pos hθ_mono hθ_span z2).1
        dsimp only [pos'] at hxy; rw [hxy] at h1; linarith
    | inr z1 =>
      cases y with
      | inl u2 =>
        exfalso
        have h1 := hε_lt_vert u2.1 u2.2
        have h2 := (chainPos_distSq_le (c := c) hm hε_pos hθ_mono hθ_span z1).1
        dsimp only [pos'] at hxy; rw [← hxy] at h1; linarith
      | inr z2 => exact congrArg Sum.inr (hch_inj hxy)
  · -- No vertex on non-incident edge
    intro x y w hxy hwx hwy hmem
    cases x with
    | inl u1 =>
      cases y with
      | inl u2 =>
        cases w with
        | inl uw =>
          exact hpos.2.1 u1.1 u2.1 uw.1 hxy
            (fun h => hwx (congrArg Sum.inl (Subtype.ext h)))
            (fun h => hwy (congrArg Sum.inl (Subtype.ext h))) hmem
        | inr zw =>
          have h1 := hε_lt_bad u1.1 u2.1 u1.2 u2.2 (Or.inr hxy) _ hmem
          have h2 := (chainPos_distSq_le (c := c) hm hε_pos hθ_mono hθ_span zw).1
          dsimp only [pos'] at h1; linarith
      | inr z2 =>
        rcases hxy with ⟨hu1, rfl⟩
        have hmem' : pos' w ∈ ClosedSeg (circlePt c ε (θ (slot ⟨u1.1, hu1⟩))) (pos u1.1) := by
          dsimp only [pos'] at hmem; rw [chainPos_term] at hmem; exact ClosedSeg_symm hmem
        cases w with
        | inl uw =>
          have hsub := (hext_ray ⟨u1.1, hu1⟩).1 _ hmem'
          exact hpos.2.1 v u1.1 uw.1 hu1 uw.2
            (fun h => hwx (congrArg Sum.inl (Subtype.ext h))) hsub
        | inr zw =>
          have hge := ((hext_ray ⟨u1.1, hu1⟩).2.1 _ hmem').1
          have hle := (chainPos_distSq_le (c := c) hm hε_pos hθ_mono hθ_span zw).1
          have heq := ((hext_ray ⟨u1.1, hu1⟩).2.1 _ hmem').2 (le_antisymm hle hge)
          rw [← chainPos_term hm c ε θ (slot ⟨u1.1, hu1⟩)] at heq
          exact hwy (congrArg Sum.inr (hch_inj heq))
    | inr z1 =>
      cases y with
      | inl u2 =>
        rcases hxy with ⟨hu2, rfl⟩
        have hmem' : pos' w ∈ ClosedSeg (circlePt c ε (θ (slot ⟨u2.1, hu2⟩))) (pos u2.1) := by
          dsimp only [pos'] at hmem; rwa [chainPos_term] at hmem
        cases w with
        | inl uw =>
          have hsub := (hext_ray ⟨u2.1, hu2⟩).1 _ hmem'
          exact hpos.2.1 v u2.1 uw.1 hu2 uw.2
            (fun h => hwy (congrArg Sum.inl (Subtype.ext h))) hsub
        | inr zw =>
          have hge := ((hext_ray ⟨u2.1, hu2⟩).2.1 _ hmem').1
          have hle := (chainPos_distSq_le (c := c) hm hε_pos hθ_mono hθ_span zw).1
          have heq := ((hext_ray ⟨u2.1, hu2⟩).2.1 _ hmem').2 (le_antisymm hle hge)
          rw [← chainPos_term hm c ε θ (slot ⟨u2.1, hu2⟩)] at heq
          exact hwx (congrArg Sum.inr (hch_inj heq))
      | inr z2 =>
        cases w with
        | inl uw =>
          have hz_ne : z1 ≠ z2 := fun h => by
            subst h; rcases hxy with ⟨j, a, b, ha, h1, h2⟩
            exact splitter8.loopless.irrefl a (chainCopy_injective j (h1.trans h2.symm) ▸ ha)
          have hle := (hch_seg_le z1 z2 hz_ne _ hmem).1
          have hgt := hε_lt_vert uw.1 uw.2
          dsimp only [pos'] at hle; linarith
        | inr zw =>
          exact hch_voe z1 z2 zw hxy
            (fun h => hwx (congrArg Sum.inr h))
            (fun h => hwy (congrArg Sum.inr h)) hmem
  · -- Disjoint edges do not intersect
    intro x y z w hxy hzw hxz hxw hyz hyw
    rw [Set.disjoint_left]
    intro p hp1 hp2
    -- Helper: normalize any `inl`/`inr` external edge to `ClosedSeg (P (slot u)) (pos u)`.
    have hnorm : ∀ (u : { a : V // a ≠ v }) (c0 : ChainVert m) (hu : G.Adj v u.1),
        c0 = chainTerm hm (slot ⟨u.1, hu⟩) →
        ClosedSeg (pos' (Sum.inr c0)) (pos' (Sum.inl u)) =
          ClosedSeg (circlePt c ε (θ (slot ⟨u.1, hu⟩))) (pos u.1) := by
      intro u c0 hu rfl; dsimp only [pos']; rw [chainPos_term]
    -- Helper: any point in an internal chain edge satisfies `distSq c p ≤ ε²` and hits `∂B` only at endpoints.
    have hch_ne : ∀ {a b : ChainVert m}, chainAdj a b → a ≠ b := by
      intro a b ⟨j, u1, u2, ha, h1, h2⟩ heq
      exact splitter8.loopless.irrefl u1 (chainCopy_injective j (h1.trans (heq.trans h2.symm)) ▸ ha)
    cases x with
    | inl ux =>
      cases y with
      | inl uy =>
        cases z with
        | inl uz =>
          cases w with
          | inl uw =>
            exact Set.disjoint_left.1 (hpos.2.2 ux.1 uy.1 uz.1 uw.1 hxy hzw
              (fun h => hxz (congrArg Sum.inl (Subtype.ext h)))
              (fun h => hxw (congrArg Sum.inl (Subtype.ext h)))
              (fun h => hyz (congrArg Sum.inl (Subtype.ext h)))
              (fun h => hyw (congrArg Sum.inl (Subtype.ext h)))) hp1 hp2
          | inr cw =>
            rcases hzw with ⟨huz, rfl⟩
            have hp2' := (hext_ray ⟨uz.1, huz⟩).1 p (by
              dsimp only [pos'] at hp2; rw [chainPos_term] at hp2; exact ClosedSeg_symm hp2)
            exact Set.disjoint_left.1 (hpos.2.2 ux.1 uy.1 v uz.1 hxy huz
              ux.2 (fun h => hxz (congrArg Sum.inl (Subtype.ext h)))
              uy.2 (fun h => hyz (congrArg Sum.inl (Subtype.ext h)))) hp1 hp2'
        | inr cz =>
          cases w with
          | inl uw =>
            rcases hzw with ⟨huw, rfl⟩
            have hp2' := (hext_ray ⟨uw.1, huw⟩).1 p (by
              dsimp only [pos'] at hp2; rwa [chainPos_term] at hp2)
            exact Set.disjoint_left.1 (hpos.2.2 ux.1 uy.1 v uw.1 hxy huw
              ux.2 (fun h => hxw (congrArg Sum.inl (Subtype.ext h)))
              uy.2 (fun h => hyw (congrArg Sum.inl (Subtype.ext h)))) hp1 hp2'
          | inr cw =>
            have h1 := hε_lt_bad ux.1 uy.1 ux.2 uy.2 (Or.inr hxy) p hp1
            have h2 := (hch_seg_le cz cw (hch_ne hzw) p hp2).1
            linarith
      | inr cy =>
        rcases hxy with ⟨hux, rfl⟩
        have hp1e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨ux.1, hux⟩))) (pos ux.1) := by
          dsimp only [pos'] at hp1; rw [chainPos_term] at hp1; exact ClosedSeg_symm hp1
        cases z with
        | inl uz =>
          cases w with
          | inl uw =>
            exact Set.disjoint_left.1 (hpos.2.2 v ux.1 uz.1 uw.1 hux hzw
              uz.2.symm uw.2.symm
              (fun h => hxz (congrArg Sum.inl (Subtype.ext h)))
              (fun h => hxw (congrArg Sum.inl (Subtype.ext h)))) ((hext_ray ⟨ux.1, hux⟩).1 p hp1e) hp2
          | inr cw =>
            rcases hzw with ⟨huz, rfl⟩
            have hp2e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨uz.1, huz⟩))) (pos uz.1) := by
              dsimp only [pos'] at hp2; rw [chainPos_term] at hp2; exact ClosedSeg_symm hp2
            obtain ⟨s1, hs1, h1⟩ := (hext_ray ⟨ux.1, hux⟩).2.2 p hp1e
            obtain ⟨s2, hs2, h2⟩ := (hext_ray ⟨uz.1, huz⟩).2.2 p hp2e
            have hθeq := hcircle_ray_inj hs1 hs2 (hθ_span _).1 (hθ_span _).2 (hθ_span _).1 (hθ_span _).2 (h1.symm.trans h2)
            have hkeq := hθ_mono.injective hθeq
            have hweq : ux.1 = uz.1 := congrArg (Subtype.val : {u // G.Adj v u} → V) (slot.injective hkeq)
            exact hxz (congrArg Sum.inl (Subtype.ext hweq))
        | inr cz =>
          cases w with
          | inl uw =>
            rcases hzw with ⟨huw, rfl⟩
            have hp2e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨uw.1, huw⟩))) (pos uw.1) := by
              dsimp only [pos'] at hp2; rwa [chainPos_term] at hp2
            obtain ⟨s1, hs1, h1⟩ := (hext_ray ⟨ux.1, hux⟩).2.2 p hp1e
            obtain ⟨s2, hs2, h2⟩ := (hext_ray ⟨uw.1, huw⟩).2.2 p hp2e
            have hθeq := hcircle_ray_inj hs1 hs2 (hθ_span _).1 (hθ_span _).2 (hθ_span _).1 (hθ_span _).2 (h1.symm.trans h2)
            have hweq : ux.1 = uw.1 := congrArg (Subtype.val : {u // G.Adj v u} → V) (slot.injective (hθ_mono.injective hθeq))
            exact hxw (congrArg Sum.inl (Subtype.ext hweq))
          | inr cw =>
            have hge := ((hext_ray ⟨ux.1, hux⟩).2.1 p hp1e).1
            have hle := (hch_seg_le cz cw (hch_ne hzw) p hp2).1
            have hpP := ((hext_ray ⟨ux.1, hux⟩).2.1 p hp1e).2 (le_antisymm hle hge)
            rw [← chainPos_term hm c ε θ (slot ⟨ux.1, hux⟩)] at hpP
            rcases (hch_seg_le cz cw (hch_ne hzw) p hp2).2 (le_antisymm hle hge) with hcz | hcw
            · exact hyz (congrArg Sum.inr (hch_inj (hpP.symm.trans hcz)))
            · exact hyw (congrArg Sum.inr (hch_inj (hpP.symm.trans hcw)))
    | inr cx =>
      cases y with
      | inl uy =>
        rcases hxy with ⟨huy, rfl⟩
        have hp1e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨uy.1, huy⟩))) (pos uy.1) := by
          dsimp only [pos'] at hp1; rwa [chainPos_term] at hp1
        cases z with
        | inl uz =>
          cases w with
          | inl uw =>
            exact Set.disjoint_left.1 (hpos.2.2 v uy.1 uz.1 uw.1 huy hzw
              uz.2.symm uw.2.symm
              (fun h => hyz (congrArg Sum.inl (Subtype.ext h)))
              (fun h => hyw (congrArg Sum.inl (Subtype.ext h)))) ((hext_ray ⟨uy.1, huy⟩).1 p hp1e) hp2
          | inr cw =>
            rcases hzw with ⟨huz, rfl⟩
            have hp2e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨uz.1, huz⟩))) (pos uz.1) := by
              dsimp only [pos'] at hp2; rw [chainPos_term] at hp2; exact ClosedSeg_symm hp2
            obtain ⟨s1, hs1, h1⟩ := (hext_ray ⟨uy.1, huy⟩).2.2 p hp1e
            obtain ⟨s2, hs2, h2⟩ := (hext_ray ⟨uz.1, huz⟩).2.2 p hp2e
            have hθeq := hcircle_ray_inj hs1 hs2 (hθ_span _).1 (hθ_span _).2 (hθ_span _).1 (hθ_span _).2 (h1.symm.trans h2)
            have hweq : uy.1 = uz.1 := congrArg (Subtype.val : {u // G.Adj v u} → V) (slot.injective (hθ_mono.injective hθeq))
            exact hyz (congrArg Sum.inl (Subtype.ext hweq))
        | inr cz =>
          cases w with
          | inl uw =>
            rcases hzw with ⟨huw, rfl⟩
            have hp2e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨uw.1, huw⟩))) (pos uw.1) := by
              dsimp only [pos'] at hp2; rwa [chainPos_term] at hp2
            obtain ⟨s1, hs1, h1⟩ := (hext_ray ⟨uy.1, huy⟩).2.2 p hp1e
            obtain ⟨s2, hs2, h2⟩ := (hext_ray ⟨uw.1, huw⟩).2.2 p hp2e
            have hθeq := hcircle_ray_inj hs1 hs2 (hθ_span _).1 (hθ_span _).2 (hθ_span _).1 (hθ_span _).2 (h1.symm.trans h2)
            have hweq : uy.1 = uw.1 := congrArg (Subtype.val : {u // G.Adj v u} → V) (slot.injective (hθ_mono.injective hθeq))
            exact hyw (congrArg Sum.inl (Subtype.ext hweq))
          | inr cw =>
            have hge := ((hext_ray ⟨uy.1, huy⟩).2.1 p hp1e).1
            have hle := (hch_seg_le cz cw (hch_ne hzw) p hp2).1
            have hpP := ((hext_ray ⟨uy.1, huy⟩).2.1 p hp1e).2 (le_antisymm hle hge)
            rw [← chainPos_term hm c ε θ (slot ⟨uy.1, huy⟩)] at hpP
            rcases (hch_seg_le cz cw (hch_ne hzw) p hp2).2 (le_antisymm hle hge) with hcz | hcw
            · exact hxz (congrArg Sum.inr (hch_inj (hpP.symm.trans hcz)))
            · exact hxw (congrArg Sum.inr (hch_inj (hpP.symm.trans hcw)))
      | inr cy =>
        cases z with
        | inl uz =>
          cases w with
          | inl uw =>
            have h2 := hε_lt_bad uz.1 uw.1 uz.2 uw.2 (Or.inr hzw) p hp2
            have h1 := (hch_seg_le cx cy (hch_ne hxy) p hp1).1
            linarith
          | inr cw =>
            rcases hzw with ⟨huz, rfl⟩
            have hp2e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨uz.1, huz⟩))) (pos uz.1) := by
              dsimp only [pos'] at hp2; rw [chainPos_term] at hp2; exact ClosedSeg_symm hp2
            have hge := ((hext_ray ⟨uz.1, huz⟩).2.1 p hp2e).1
            have hle := (hch_seg_le cx cy (hch_ne hxy) p hp1).1
            have hpP := ((hext_ray ⟨uz.1, huz⟩).2.1 p hp2e).2 (le_antisymm hle hge)
            rw [← chainPos_term hm c ε θ (slot ⟨uz.1, huz⟩)] at hpP
            rcases (hch_seg_le cx cy (hch_ne hxy) p hp1).2 (le_antisymm hle hge) with hcx | hcy
            · exact hxw (congrArg Sum.inr (hch_inj (hcx.symm.trans hpP)))
            · exact hyw (congrArg Sum.inr (hch_inj (hcy.symm.trans hpP)))
        | inr cz =>
          cases w with
          | inl uw =>
            rcases hzw with ⟨huw, rfl⟩
            have hp2e : p ∈ ClosedSeg (circlePt c ε (θ (slot ⟨uw.1, huw⟩))) (pos uw.1) := by
              dsimp only [pos'] at hp2; rwa [chainPos_term] at hp2
            have hge := ((hext_ray ⟨uw.1, huw⟩).2.1 p hp2e).1
            have hle := (hch_seg_le cx cy (hch_ne hxy) p hp1).1
            have hpP := ((hext_ray ⟨uw.1, huw⟩).2.1 p hp2e).2 (le_antisymm hle hge)
            rw [← chainPos_term hm c ε θ (slot ⟨uw.1, huw⟩)] at hpP
            rcases (hch_seg_le cx cy (hch_ne hxy) p hp1).2 (le_antisymm hle hge) with hcx | hcy
            · exact hxz (congrArg Sum.inr (hch_inj (hcx.symm.trans hpP)))
            · exact hyz (congrArg Sum.inr (hch_inj (hcy.symm.trans hpP)))
          | inr cw =>
            exact Set.disjoint_left.1 (hch_disj cx cy cz cw hxy hzw
              (fun h => hxz (congrArg Sum.inr h))
              (fun h => hxw (congrArg Sum.inr h))
              (fun h => hyz (congrArg Sum.inr h))
              (fun h => hyw (congrArg Sum.inr h))) hp1 hp2

end SingleVertexPlanar

/-! ### Part 5: Homomorphism pullbacks, iterative degree-4 spreading, and treewidth bound -/

section GlobalSpread

/-- Pull back a fractional coloring along ANY graph homomorphism `Φ : H →g G`, preserving weight
and exact `{a', b'}` event mass whenever `Φ a' = a` and `Φ b' = b`. -/
noncomputable def pullbackFrac {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (Φ : H →g G) (f : FracColoring G) :
    FracColoring H where
  w J := ∑ I ∈ Finset.univ.filter (fun I : Finset W => Finset.univ.filter (fun x : V => Φ x ∈ I) = J), f.w I
  nonneg J := Finset.sum_nonneg fun I _ => f.nonneg I
  indep J hJ := by
    refine Finset.sum_eq_zero fun I hI => ?_
    have hpre : Finset.univ.filter (fun x : V => Φ x ∈ I) = J := (Finset.mem_filter.1 hI).2
    by_contra h0
    have hindG : G.IsIndepSet (I : Set W) := by by_contra hn; exact h0 (f.indep I hn)
    apply hJ
    intro x hx y hy hxy hadj
    rw [← hpre, Finset.mem_coe, Finset.mem_filter] at hx hy
    have hadjG : G.Adj (Φ x) (Φ y) := Φ.map_rel hadj
    exact hindG (Finset.mem_coe.2 hx.2) (Finset.mem_coe.2 hy.2) (G.ne_of_adj hadjG) hadjG
  cover x := by
    have hcov : cov (fun J : Finset V =>
        ∑ I ∈ Finset.univ.filter (fun I : Finset W => Finset.univ.filter (fun y : V => Φ y ∈ I) = J), f.w I) x =
        cov f.w (Φ x) := by
      unfold cov
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext I; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨J, hxJ, rfl⟩; exact (Finset.mem_filter.1 hxJ).2
        · intro hΦ; exact ⟨Finset.univ.filter (fun y : V => Φ y ∈ I),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hΦ⟩, rfl⟩
      · intro J1 _ J2 _ hne
        exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
    change 1 ≤ cov (fun J : Finset V =>
        ∑ I ∈ Finset.univ.filter (fun I : Finset W => Finset.univ.filter (fun y : V => Φ y ∈ I) = J), f.w I) x
    rw [hcov]; exact f.cover (Φ x)

lemma pullbackFrac_weight {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (Φ : H →g G) (f : FracColoring G) :
    (pullbackFrac Φ f).weight = f.weight := by
  unfold FracColoring.weight pullbackFrac; dsimp only
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f.w

lemma pullbackFrac_event {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (Φ : H →g G) (f : FracColoring G) (a' b' : V) :
    eventMass (pullbackFrac Φ f).w {a'} {b'} = eventMass f.w {Φ a'} {Φ b'} := by
  unfold eventMass pullbackFrac; dsimp only
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext I
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right]
    constructor
    · rintro ⟨J, ⟨haJ, hbJ⟩, rfl⟩
      exact ⟨(Finset.mem_filter.1 haJ).2, (Finset.mem_filter.1 hbJ).2⟩
    · rintro ⟨ha, hb⟩
      exact ⟨Finset.univ.filter (fun y : V => Φ y ∈ I),
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
  · intro J1 _ J2 _ hne
    exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)

/-- Pull back a scale-`s` integral weight-`b` coloring along ANY graph homomorphism `Φ : H →g G`,
preserving exact integer event count `intEvent`. -/
noncomputable def pullbackInt {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (Φ : H →g G) {b s : ℕ} (f : IntColoring G b s) :
    IntColoring H b s where
  w J := ∑ I ∈ Finset.univ.filter (fun I : Finset W => Finset.univ.filter (fun x : V => Φ x ∈ I) = J), f.w I
  indep J hJ := by
    have hex : ∃ I ∈ Finset.univ.filter (fun I : Finset W => Finset.univ.filter (fun x : V => Φ x ∈ I) = J),
        f.w I ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hJ (Finset.sum_eq_zero hall)
    obtain ⟨I, hI, hfI⟩ := hex
    have hpre : Finset.univ.filter (fun x : V => Φ x ∈ I) = J := (Finset.mem_filter.1 hI).2
    have hindG : G.IsIndepSet (I : Set W) := f.indep I hfI
    intro x hx y hy _ hadj
    rw [← hpre, Finset.mem_coe, Finset.mem_filter] at hx hy
    have hadjG : G.Adj (Φ x) (Φ y) := Φ.map_rel hadj
    exact hindG (Finset.mem_coe.2 hx.2) (Finset.mem_coe.2 hy.2) (G.ne_of_adj hadjG) hadjG
  total := by
    show (∑ J : Finset V, ∑ I ∈ Finset.univ.filter (fun I : Finset W =>
        Finset.univ.filter (fun x : V => Φ x ∈ I) = J), f.w I) = b * s
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f.w]
    exact f.total
  cover x := by
    have hcov : (∑ J ∈ Finset.univ.filter (fun J : Finset V => x ∈ J),
        ∑ I ∈ Finset.univ.filter (fun I : Finset W => Finset.univ.filter (fun y : V => Φ y ∈ I) = J), f.w I) =
        ∑ I ∈ Finset.univ.filter (fun I : Finset W => Φ x ∈ I), f.w I := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext I; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨J, hxJ, rfl⟩; exact (Finset.mem_filter.1 hxJ).2
        · intro hΦ; exact ⟨Finset.univ.filter (fun y : V => Φ y ∈ I),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hΦ⟩, rfl⟩
      · intro J1 _ J2 _ hne
        exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
    rw [hcov]; exact f.cover (Φ x)

lemma pullbackInt_event {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (Φ : H →g G) {b s : ℕ} (f : IntColoring G b s) (a' b' : V) :
    intEvent (pullbackInt Φ f).w {a'} {b'} = intEvent f.w {Φ a'} {Φ b'} := by
  unfold intEvent pullbackInt; dsimp only
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext I
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right]
    constructor
    · rintro ⟨J, ⟨haJ, hbJ⟩, rfl⟩
      exact ⟨(Finset.mem_filter.1 haJ).2, (Finset.mem_filter.1 hbJ).2⟩
    · rintro ⟨ha, hb⟩
      exact ⟨Finset.univ.filter (fun y : V => Φ y ∈ I),
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
  · intro J1 _ J2 _ hne
    exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)

/-- Remove a single undirected edge `(a, b)` from a graph `G`. -/
def delEdge {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, fun h' => h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma delEdge_sup_edge {V : Type*} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    delEdge G a b ⊔ edge a b = G := by
  ext x y
  simp only [SimpleGraph.sup_adj, delEdge, edge, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact h
    · exact hab
    · exact G.symm.symm _ _ hab
  · intro h
    by_cases h' : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · exact Or.inr ⟨h', G.ne_of_adj h⟩
    · exact Or.inl ⟨h, h'⟩

/-- Degree of every untouched vertex `Sum.inl u` is preserved identically by `spreadVertexGraph`. -/
lemma spreadVertexGraph_inl_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {m : ℕ} (hm : 1 ≤ m)
    (slot : { u : V // G.Adj v u } ≃ Fin (m + 2))
    [DecidableRel (spreadVertexGraph G v hm slot).Adj]
    (u : { x : V // x ≠ v }) :
    (spreadVertexGraph G v hm slot).degree (Sum.inl u) = G.degree u.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun (x : SpreadVert V v m) (_ : x ∈ (spreadVertexGraph G v hm slot).neighborFinset (Sum.inl u)) =>
      match x with
      | Sum.inl w => w.1
      | Sum.inr _ => v)
    ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    cases x with
    | inl w => exact hx
    | inr c => rcases hx with ⟨hu, _⟩; exact G.symm.symm _ _ hu
  · intro x1 hx1 x2 hx2 hEq
    rw [SimpleGraph.mem_neighborFinset] at hx1 hx2
    cases x1 with
    | inl w1 =>
      cases x2 with
      | inl w2 => exact congrArg Sum.inl (Subtype.ext hEq)
      | inr c2 => exact absurd hEq w1.2
    | inr c1 =>
      cases x2 with
      | inl w2 => exact absurd hEq.symm w2.2
      | inr c2 =>
        rcases hx1 with ⟨hu1, rfl⟩
        rcases hx2 with ⟨hu2, rfl⟩
        rfl
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases h : w = v
    · subst w
      have huv : G.Adj v u.1 := G.symm.symm _ _ hw
      refine ⟨Sum.inr (chainTerm hm (slot ⟨u.1, huv⟩)), ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨huv, rfl⟩
    · refine ⟨Sum.inl ⟨w, h⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw

/-- Inductively maintained state during iterative `S_8`-chain degree-4 reduction of `(G₀, a₀, b₀)`. -/
structure SpreadState {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (G₀ : SimpleGraph V₀) (a₀ b₀ : V₀) where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  H : SimpleGraph V
  a : V
  b : V
  hab : a ≠ b
  hnadj : ¬ H.Adj a b
  has_tri : ∃ x y z : V, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x
  hplan : IsPlanar (H ⊔ edge a b)
  Φ : H →g G₀
  Φa : Φ a = a₀
  Φb : Φ b = b₀
  sound : ∀ f : FracColoring H, f.weight = 3 →
    ∃ g : FracColoring G₀, g.weight = 3 ∧ eventMass g.w {a₀} {b₀} = eventMass f.w {a} {b}
  orig : V → V₀
  orig_adj : ∀ x y : V, (H ⊔ edge a b).Adj x y →
    orig x = orig y ∨ (G₀ ⊔ edge a₀ b₀).Adj (orig x) (orig y)
  fiber_le : ∀ [DecidableRel (G₀ ⊔ edge a₀ b₀).Adj] (w : V₀),
    (Finset.univ.filter fun x : V => orig x = w).card ≤
      if 5 ≤ (G₀ ⊔ edge a₀ b₀).degree w then 7 * (G₀ ⊔ edge a₀ b₀).degree w - 13 else 1
  high_deg_orig : ∀ [DecidableRel (H ⊔ edge a b).Adj] [DecidableRel (G₀ ⊔ edge a₀ b₀).Adj] (x : V),
    5 ≤ (H ⊔ edge a b).degree x →
      (Finset.univ.filter fun y : V => orig y = orig x).card = 1 ∧
      (H ⊔ edge a b).degree x = (G₀ ⊔ edge a₀ b₀).degree (orig x)

attribute [instance] SpreadState.fintypeV SpreadState.decEqV

/-- One step of `S_8`-chain spreading on a `SpreadState`, replacing a vertex `v` of degree `≥ 5`
in `H ⊔ edge a b` by an `S_8`-chain while strictly decreasing the number of vertices of degree `≥ 5`. -/
lemma spreadState_step {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} {a₀ b₀ : V₀}
    (htri₀ : ∀ w : V₀, ∃ x y : V₀, G₀.Adj w x ∧ G₀.Adj x y ∧ G₀.Adj y w)
    (st : SpreadState G₀ a₀ b₀)
    [DecidableRel (st.H ⊔ edge st.a st.b).Adj]
    (v : st.V) (hv5 : 5 ≤ (st.H ⊔ edge st.a st.b).degree v) :
    ∃ st' : SpreadState G₀ a₀ b₀,
      ∀ [DecidableRel (st'.H ⊔ edge st'.a st'.b).Adj],
        (Finset.univ.filter fun x : st'.V => 5 ≤ (st'.H ⊔ edge st'.a st'.b).degree x).card <
        (Finset.univ.filter fun x : st.V => 5 ≤ (st.H ⊔ edge st.a st.b).degree x).card := by
  classical
  let Hplus : SimpleGraph st.V := st.H ⊔ edge st.a st.b
  have hdeg_eq : Fintype.card { u : st.V // Hplus.Adj v u } = Hplus.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Fintype.card_of_subtype (Hplus.neighborFinset v) fun u => ?_
    exact SimpleGraph.mem_neighborFinset Hplus v u
  let d : ℕ := Hplus.degree v
  let m : ℕ := d - 2
  have hv5' : 5 ≤ d := hv5
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hdm : Fintype.card { u : st.V // Hplus.Adj v u } = m + 2 := by
    rw [hdeg_eq]; dsimp [m, d]; omega
  obtain ⟨slot, hplan'⟩ := spreadVertexGraph_isPlanar st.hplan v hm1 hdm
  let Hplus' : SimpleGraph (SpreadVert st.V v m) := spreadVertexGraph Hplus v hm1 slot
  -- Identify the new marked endpoints `(a', b')` in `SpreadVert st.V v m`.
  have hadj_ab_plus : Hplus.Adj st.a st.b := by
    right; exact ⟨by simp, st.hab⟩
  have hadj_ba_plus : Hplus.Adj st.b st.a := Hplus.symm.symm _ _ hadj_ab_plus
  let a' : SpreadVert st.V v m :=
    if h : st.a = v then Sum.inr (chainTerm hm1 (slot ⟨st.b, h ▸ hadj_ab_plus⟩))
    else Sum.inl ⟨st.a, h⟩
  let b' : SpreadVert st.V v m :=
    if h : st.b = v then Sum.inr (chainTerm hm1 (slot ⟨st.a, h ▸ hadj_ba_plus⟩))
    else Sum.inl ⟨st.b, h⟩
  have hab'_adj : Hplus'.Adj a' b' := by
    dsimp only [a', b', Hplus', spreadVertexGraph]
    by_cases ha : st.a = v
    · have hb : st.b ≠ v := fun hb => st.hab (ha.trans hb.symm)
      simp only [ha, ↓reduceDIte, hb]
      exact ⟨ha ▸ hadj_ab_plus, trivial⟩
    · by_cases hb : st.b = v
      · simp only [ha, ↓reduceDIte, hb]
        exact ⟨hb ▸ hadj_ba_plus, trivial⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact hadj_ab_plus
  have hab'_ne : a' ≠ b' := Hplus'.ne_of_adj hab'_adj
  let H' : SimpleGraph (SpreadVert st.V v m) := delEdge Hplus' a' b'
  have hH'_sup : H' ⊔ edge a' b' = Hplus' := delEdge_sup_edge hab'_adj
  have hH'_nadj : ¬ H'.Adj a' b' := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
  -- Build the homomorphism `Φ' : H' →g G₀` using a triangle `(st.Φ v, x₀, y₀)` in `G₀`.
  obtain ⟨x₀, y₀, hvx, hxy, hyv⟩ := htri₀ (st.Φ v)
  let Φ'fun : SpreadVert st.V v m → V₀
    | Sum.inl u => st.Φ u.1
    | Sum.inr .init => st.Φ v
    | Sum.inr (.body _ u) => splitter8_hom_lift hvx hxy hyv (bodyIdx u)
  have hΦ'_term : ∀ k : Fin (m + 2), Φ'fun (Sum.inr (chainTerm hm1 k)) = st.Φ v := by
    intro ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [chainTerm, Φ'fun]
      split_ifs
      · change splitter8_hom_lift hvx hxy hyv 6 = st.Φ v; rfl
      · change splitter8_hom_lift hvx hxy hyv 7 = st.Φ v; rfl
  have hΦ'_copy : ∀ (j : Fin m) (u : Fin 8),
      Φ'fun (Sum.inr (chainCopy j u)) = splitter8_hom_lift hvx hxy hyv u := by
    intro j ⟨u, hu⟩
    interval_cases u <;> simp only [chainCopy, bodyIdx, Φ'fun]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · split_ifs <;> rfl
    · rfl
    · rfl
  have hH'_inl_H : ∀ (u1 u2 : { x : st.V // x ≠ v }), H'.Adj (Sum.inl u1) (Sum.inl u2) → st.H.Adj u1.1 u2.1 := by
    intro u1 u2 ⟨hadj, hnot⟩
    rcases hadj with hH | hE
    · exact hH
    · exfalso; apply hnot
      simp only [edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
      rcases hE.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : st.a ≠ v := h1 ▸ u1.2
        have hb : st.b ≠ v := h2 ▸ u2.2
        left; exact ⟨by dsimp [a']; simp [ha]; exact Subtype.ext h1, by dsimp [b']; simp [hb]; exact Subtype.ext h2⟩
      · have hb : st.b ≠ v := h1 ▸ u1.2
        have ha : st.a ≠ v := h2 ▸ u2.2
        right; exact ⟨by dsimp [b']; simp [hb]; exact Subtype.ext h1, by dsimp [a']; simp [ha]; exact Subtype.ext h2⟩
  have hH'_cross_H : ∀ (u : { x : st.V // x ≠ v }) (c : ChainVert m),
      H'.Adj (Sum.inl u) (Sum.inr c) → st.H.Adj v u.1 := by
    intro u c ⟨⟨hu, hc⟩, hnot⟩
    rcases hu with h1 | hE
    · exact h1
    · exfalso; apply hnot
      simp only [edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
      rcases hE.1 with ⟨hva, hub⟩ | ⟨hvb, hua⟩
      · have hb : st.b ≠ v := hub ▸ u.2
        right
        refine ⟨by dsimp [b']; simp [hb]; exact Subtype.ext hub, ?_⟩
        dsimp [a']; simp only [hva.symm, ↓reduceDIte]
        rw [hc]; congr 3; exact Subtype.ext hub
      · have ha : st.a ≠ v := hua ▸ u.2
        left
        refine ⟨by dsimp [a']; simp [ha]; exact Subtype.ext hua, ?_⟩
        dsimp [b']; simp only [hvb.symm, ↓reduceDIte]
        rw [hc]; congr 3; exact Subtype.ext hua
  let Φ' : H' →g G₀ :=
    { toFun := Φ'fun
      map_rel' := fun {x y} h => by
        cases x with
        | inl u1 =>
          cases y with
          | inl u2 => exact st.Φ.map_rel (hH'_inl_H u1 u2 h)
          | inr c =>
            rcases h with ⟨⟨hu, rfl⟩, hnot⟩
            have hH : st.H.Adj v u1.1 := hH'_cross_H u1 _ ⟨⟨hu, rfl⟩, hnot⟩
            rw [hΦ'_term]; exact st.Φ.map_rel (st.H.symm.symm _ _ hH)
        | inr c1 =>
          cases y with
          | inl u2 =>
            have hsym := H'.symm.symm _ _ h
            rcases hsym with ⟨⟨hu, rfl⟩, hnot⟩
            have hH : st.H.Adj v u2.1 := hH'_cross_H u2 _ ⟨⟨hu, rfl⟩, hnot⟩
            rw [hΦ'_term]; exact st.Φ.map_rel hH
          | inr c2 =>
            rcases h.1 with ⟨j, u1, u2, hadj, rfl, rfl⟩
            rw [hΦ'_copy, hΦ'_copy]
            exact (splitter8_hom_lift hvx hxy hyv).map_rel hadj }
  have hΦ'a : Φ' a' = a₀ := by
    change Φ'fun a' = a₀; dsimp only [a']; split_ifs with ha
    · rw [hΦ'_term, ← ha, st.Φa]
    · exact st.Φa
  have hΦ'b : Φ' b' = b₀ := by
    change Φ'fun b' = b₀; dsimp only [b']; split_ifs with hb
    · rw [hΦ'_term, ← hb, st.Φb]
    · exact st.Φb
  -- Soundness: push forward any weight-3 coloring `f'` of `H'` to `st.H`, then compose with `st.sound`.
  let hchain_in_H' : ∀ (j : Fin m), splitter8 →g H' := fun j =>
    { toFun := fun u => Sum.inr (chainCopy j u)
      map_rel' := fun {u w} h => by
        refine ⟨⟨j, u, w, h, rfl, rfl⟩, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · dsimp only [a', b'] at h1 h2
          by_cases ha : st.a = v
          · have hb : st.b ≠ v := fun hb => st.hab (ha.trans hb.symm)
            simp [hb] at h2
          · simp [ha] at h1
        · dsimp only [a', b'] at h1 h2
          by_cases ha : st.a = v
          · have hb : st.b ≠ v := fun hb => st.hab (ha.trans hb.symm)
            simp [hb] at h1
          · simp [ha] at h2 }
  have hsync_H' : ∀ (f' : FracColoring H'), f'.weight = 3 →
      ∀ {I : Finset (SpreadVert st.V v m)}, 0 < f'.w I →
      ∀ k : Fin (m + 2), Sum.inr (chainTerm hm1 k) ∈ I ↔ Sum.inr .init ∈ I := by
    intro f' hf' I hI
    have hcopy : ∀ j : Fin m,
        (Sum.inr (chainCopy j 5) ∈ I ↔ Sum.inr .init ∈ I) ∧
        (Sum.inr (chainCopy j 6) ∈ I ↔ Sum.inr .init ∈ I) ∧
        (Sum.inr (chainCopy j 7) ∈ I ↔ Sum.inr .init ∈ I) := by
      intro ⟨j, hj⟩
      induction j with
      | zero =>
        have h5 : chainCopy ⟨0, hj⟩ 5 = .init := by simp [chainCopy]
        have hsync := splitter8_embed_sync (hchain_in_H' ⟨0, hj⟩) f' hf' hI
        change (Sum.inr (chainCopy ⟨0, hj⟩ 5) ∈ I ↔ Sum.inr (chainCopy ⟨0, hj⟩ 0) ∈ I) ∧
               (Sum.inr (chainCopy ⟨0, hj⟩ 6) ∈ I ↔ Sum.inr (chainCopy ⟨0, hj⟩ 0) ∈ I) ∧
               (Sum.inr (chainCopy ⟨0, hj⟩ 7) ∈ I ↔ Sum.inr (chainCopy ⟨0, hj⟩ 0) ∈ I) at hsync
        rw [h5] at hsync
        exact ⟨by rw [h5], hsync.2.1.trans hsync.1.symm, hsync.2.2.trans hsync.1.symm⟩
      | succ j' ih =>
        have hprev := ih (by omega)
        have h5 : chainCopy ⟨j' + 1, hj⟩ 5 = chainCopy ⟨j', by omega⟩ 7 := by simp [chainCopy]
        have hsync := splitter8_embed_sync (hchain_in_H' ⟨j' + 1, hj⟩) f' hf' hI
        change (Sum.inr (chainCopy ⟨j' + 1, hj⟩ 5) ∈ I ↔ Sum.inr (chainCopy ⟨j' + 1, hj⟩ 0) ∈ I) ∧
               (Sum.inr (chainCopy ⟨j' + 1, hj⟩ 6) ∈ I ↔ Sum.inr (chainCopy ⟨j' + 1, hj⟩ 0) ∈ I) ∧
               (Sum.inr (chainCopy ⟨j' + 1, hj⟩ 7) ∈ I ↔ Sum.inr (chainCopy ⟨j' + 1, hj⟩ 0) ∈ I) at hsync
        have h5init : Sum.inr (chainCopy ⟨j' + 1, hj⟩ 5) ∈ I ↔ Sum.inr .init ∈ I := by
          rw [h5]; exact hprev.2.2
        exact ⟨h5init, (hsync.2.1.trans hsync.1.symm).trans h5init,
          (hsync.2.2.trans hsync.1.symm).trans h5init⟩
    intro ⟨k, hk⟩
    cases k with
    | zero => simp [chainTerm]
    | succ k' =>
      simp only [chainTerm]
      split_ifs with hlt
      · exact (hcopy ⟨k', hlt⟩).2.1
      · exact (hcopy ⟨m - 1, by omega⟩).2.2
  have hsound' : ∀ f' : FracColoring H', f'.weight = 3 →
      ∃ g : FracColoring G₀, g.weight = 3 ∧ eventMass g.w {a₀} {b₀} = eventMass f'.w {a'} {b'} := by
    intro f' hf'
    let col : Finset (SpreadVert st.V v m) → Finset st.V := fun I =>
      Finset.univ.filter fun u : st.V =>
        if h : u = v then Sum.inr .init ∈ I else Sum.inl ⟨u, h⟩ ∈ I
    have hcol_mem : ∀ I u, u ∈ col I ↔ (if h : u = v then Sum.inr .init ∈ I else Sum.inl ⟨u, h⟩ ∈ I) := by
      intro I u; simp [col]
    let fH : FracColoring st.H := {
      w := fun J => ∑ I ∈ Finset.univ.filter (fun I => col I = J), f'.w I
      nonneg := fun J => Finset.sum_nonneg fun I _ => f'.nonneg I
      indep := fun J hJ => by
        refine Finset.sum_eq_zero fun I hI => ?_
        have hcolI : col I = J := (Finset.mem_filter.1 hI).2
        by_contra h0
        have hpos : 0 < f'.w I := lt_of_le_of_ne (f'.nonneg I) (Ne.symm h0)
        have hind : H'.IsIndepSet (I : Set (SpreadVert st.V v m)) := by
          by_contra hn; exact h0 (f'.indep I hn)
        apply hJ
        intro x hx y hy hxy hadj
        rw [← hcolI, Finset.mem_coe, hcol_mem] at hx hy
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := hxy.symm
          simp only [↓reduceDIte] at hx
          simp only [hyv, ↓reduceDIte] at hy
          have hy_plus : Hplus.Adj x y := Or.inl hadj
          have htermI : Sum.inr (chainTerm hm1 (slot ⟨y, hy_plus⟩)) ∈ I :=
            (hsync_H' f' hf' hpos (slot ⟨y, hy_plus⟩)).2 hx
          have hadj' : H'.Adj (Sum.inr (chainTerm hm1 (slot ⟨y, hy_plus⟩))) (Sum.inl ⟨y, hyv⟩) := by
            refine ⟨⟨hy_plus, rfl⟩, ?_⟩
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have ha : st.a = x := by dsimp only [a'] at h1; split_ifs at h1 with h; exact h
              have hb : st.b = y := by dsimp only [b'] at h2; split_ifs at h2 with h; exact (congrArg Subtype.val (Sum.inl.inj h2)).symm
              exact st.hnadj (ha ▸ hb ▸ hadj)
            · have hb : st.b = x := by dsimp only [b'] at h1; split_ifs at h1 with h; exact h
              have ha : st.a = y := by dsimp only [a'] at h2; split_ifs at h2 with h; exact (congrArg Subtype.val (Sum.inl.inj h2)).symm
              exact st.hnadj (ha ▸ hb ▸ st.H.symm.symm _ _ hadj)
          exact hind (Finset.mem_coe.2 htermI) (Finset.mem_coe.2 hy) (H'.ne_of_adj hadj') hadj'
        · by_cases hyv : y = v
          · subst hyv
            simp only [hxv, ↓reduceDIte] at hx
            simp only [↓reduceDIte] at hy
            have hx_plus : Hplus.Adj y x := Or.inl (st.H.symm.symm _ _ hadj)
            have htermI : Sum.inr (chainTerm hm1 (slot ⟨x, hx_plus⟩)) ∈ I :=
              (hsync_H' f' hf' hpos (slot ⟨x, hx_plus⟩)).2 hy
            have hadj' : H'.Adj (Sum.inl ⟨x, hxv⟩) (Sum.inr (chainTerm hm1 (slot ⟨x, hx_plus⟩))) := by
              refine ⟨⟨hx_plus, rfl⟩, ?_⟩
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · have hb : st.b = y := by dsimp only [b'] at h2; split_ifs at h2 with h; exact h
                have ha : st.a = x := by dsimp only [a'] at h1; split_ifs at h1 with h; exact (congrArg Subtype.val (Sum.inl.inj h1)).symm
                exact st.hnadj (ha ▸ hb ▸ hadj)
              · have ha : st.a = y := by dsimp only [a'] at h2; split_ifs at h2 with h; exact h
                have hb : st.b = x := by dsimp only [b'] at h1; split_ifs at h1 with h; exact (congrArg Subtype.val (Sum.inl.inj h1)).symm
                exact st.hnadj (ha ▸ hb ▸ st.H.symm.symm _ _ hadj)
            exact hind (Finset.mem_coe.2 hx) (Finset.mem_coe.2 htermI) (H'.ne_of_adj hadj') hadj'
          · simp only [hxv, ↓reduceDIte] at hx
            simp only [hyv, ↓reduceDIte] at hy
            have hadj' : H'.Adj (Sum.inl ⟨x, hxv⟩) (Sum.inl ⟨y, hyv⟩) := by
              refine ⟨Or.inl hadj, ?_⟩
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · have ha : st.a = x := by dsimp only [a'] at h1; split_ifs at h1 with h; exact (congrArg Subtype.val (Sum.inl.inj h1)).symm
                have hb : st.b = y := by dsimp only [b'] at h2; split_ifs at h2 with h; exact (congrArg Subtype.val (Sum.inl.inj h2)).symm
                exact st.hnadj (ha ▸ hb ▸ hadj)
              · have hb : st.b = x := by dsimp only [b'] at h1; split_ifs at h1 with h; exact (congrArg Subtype.val (Sum.inl.inj h1)).symm
                have ha : st.a = y := by dsimp only [a'] at h2; split_ifs at h2 with h; exact (congrArg Subtype.val (Sum.inl.inj h2)).symm
                exact st.hnadj (ha ▸ hb ▸ st.H.symm.symm _ _ hadj)
            exact hind (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (H'.ne_of_adj hadj') hadj'
      cover := fun u => by
        let target : SpreadVert st.V v m := if h : u = v then Sum.inr .init else Sum.inl ⟨u, h⟩
        have hcov : cov (fun J => ∑ I ∈ Finset.univ.filter (fun I => col I = J), f'.w I) u =
            cov f'.w target := by
          unfold cov
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext I; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨J, huJ, rfl⟩
              have := (hcol_mem I u).1 huJ
              dsimp only [target]; split_ifs at this ⊢ <;> exact this
            · intro ht
              refine ⟨col I, (hcol_mem I u).2 ?_, rfl⟩
              dsimp only [target] at ht; split_ifs at ht ⊢ <;> exact ht
          · intro J1 _ J2 _ hne
            exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
        change 1 ≤ cov (fun J => ∑ I ∈ Finset.univ.filter (fun I => col I = J), f'.w I) u
        rw [hcov]; exact f'.cover target }
    have hfH_w : fH.weight = 3 := by
      unfold FracColoring.weight; dsimp only [fH]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f'.w]
      exact hf'
    have hfH_ev : eventMass fH.w {st.a} {st.b} = eventMass f'.w {a'} {b'} := by
      unfold eventMass; dsimp only [fH]
      rw [← Finset.sum_biUnion]
      · have hsum_as_ite : ∀ S : Finset (Finset (SpreadVert st.V v m)),
            ∑ I ∈ S, f'.w I = ∑ I : Finset (SpreadVert st.V v m), if I ∈ S then f'.w I else 0 :=
          fun S => by rw [← Finset.sum_filter]; simp
        rw [hsum_as_ite, Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases h0 : f'.w I = 0
        · simp [h0]
        · have hpos : 0 < f'.w I := lt_of_le_of_ne (f'.nonneg I) (Ne.symm h0)
          have hiffA : st.a ∈ col I ↔ a' ∈ I := by
            rw [hcol_mem]; dsimp only [a']
            split_ifs with ha
            · exact (hsync_H' f' hf' hpos _).symm
            · exact Iff.rfl
          have hiffB : st.b ∈ col I ↔ b' ∈ I := by
            rw [hcol_mem]; dsimp only [b']
            split_ifs with hb
            · exact (hsync_H' f' hf' hpos _).symm
            · exact Iff.rfl
          have hiffL : I ∈ (Finset.univ.filter fun J => MeetsBoth {st.a} {st.b} J).biUnion
              (fun J => Finset.univ.filter fun I => col I = J) ↔ MeetsBoth {a'} {b'} I := by
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right]
            constructor
            · rintro ⟨J, ⟨haJ, hbJ⟩, rfl⟩; exact ⟨hiffA.1 haJ, hiffB.1 hbJ⟩
            · rintro ⟨ha', hb'⟩; exact ⟨col I, ⟨hiffA.2 ha', hiffB.2 hb'⟩, rfl⟩
          by_cases h : MeetsBoth {a'} {b'} I
          · simp [h, hiffL.2 h]
          · simp [h, show I ∉ _ from fun hm => h (hiffL.1 hm)]
      · intro J1 _ J2 _ hne
        exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
    obtain ⟨g, hgw, hgev⟩ := st.sound fH hfH_w
    exact ⟨g, hgw, hgev.trans hfH_ev⟩
  -- Build `orig'` and check fiber & degree invariants.
  let orig' : SpreadVert st.V v m → V₀
    | Sum.inl u => st.orig u.1
    | Sum.inr _ => st.orig v
  obtain ⟨hfiber_v, hdeg_v⟩ := st.high_deg_orig v hv5
  have horig_ne : ∀ u : { x : st.V // x ≠ v }, st.orig u.1 ≠ st.orig v := by
    intro u heq
    have h1 : u.1 ∈ Finset.univ.filter (fun y : st.V => st.orig y = st.orig v) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
    have h2 : v ∈ Finset.univ.filter (fun y : st.V => st.orig y = st.orig v) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hle1 : (Finset.univ.filter (fun y : st.V => st.orig y = st.orig v)).card ≤ 1 :=
      le_of_eq hfiber_v
    exact u.2 (Finset.card_le_one.1 hle1 u.1 h1 v h2)
  have hfiber_orig' : ∀ w : V₀,
      (Finset.univ.filter fun x : SpreadVert st.V v m => orig' x = w).card =
        if w = st.orig v then 7 * m + 1
        else (Finset.univ.filter fun y : st.V => st.orig y = w).card := by
    intro w
    by_cases hw : w = st.orig v
    · subst hw
      simp only [↓reduceIte]
      have hset : (Finset.univ.filter fun x : SpreadVert st.V v m => orig' x = st.orig v) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x with
        | inl u => simp [orig', horig_ne u]
        | inr c => simp [orig']
      rw [hset, Finset.card_map, Finset.card_univ]
      -- `Fintype.card (ChainVert m) = 7 * m + 1`
      let e : ChainVert m ≃ Unit ⊕ (Fin m × Fin 7) :=
        { toFun := fun | .init => Sum.inl () | .body j u => Sum.inr (j, u)
          invFun := fun | Sum.inl () => .init | Sum.inr (j, u) => .body j u
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun x => by rcases x with ⟨⟩ | ⟨j, u⟩ <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      omega
    · simp only [hw, ↓reduceIte]
      refine Finset.card_bij
        (fun x _ => match x with | Sum.inl u => u.1 | Sum.inr _ => v) ?_ ?_ ?_
      · intro x hx
        have hox : orig' x = w := (Finset.mem_filter.1 hx).2
        cases x with
        | inl u => exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hox⟩
        | inr c => exact absurd hox.symm hw
      · intro x1 hx1 x2 hx2 hEq
        have h1 := (Finset.mem_filter.1 hx1).2
        have h2 := (Finset.mem_filter.1 hx2).2
        cases x1 with
        | inl u1 =>
          cases x2 with
          | inl u2 => exact congrArg Sum.inl (Subtype.ext hEq)
          | inr c2 => exact absurd h2.symm hw
        | inr c1 => exact absurd h1.symm hw
      · intro y hy
        have hoy : st.orig y = w := (Finset.mem_filter.1 hy).2
        have hyv : y ≠ v := fun h => hw (hoy.symm.trans (congrArg st.orig h))
        exact ⟨Sum.inl ⟨y, hyv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hoy⟩, rfl⟩
  let st' : SpreadState G₀ a₀ b₀ := {
    V := SpreadVert st.V v m
    H := H'
    a := a'
    b := b'
    hab := hab'_ne
    hnadj := hH'_nadj
    has_tri := ⟨hchain_in_H' ⟨0, hm1⟩ 0, hchain_in_H' ⟨0, hm1⟩ 1, hchain_in_H' ⟨0, hm1⟩ 2,
      (hchain_in_H' ⟨0, hm1⟩).map_rel (by decide),
      (hchain_in_H' ⟨0, hm1⟩).map_rel (by decide),
      (hchain_in_H' ⟨0, hm1⟩).map_rel (by decide)⟩
    hplan := hH'_sup ▸ hplan'
    Φ := Φ'
    Φa := hΦ'a
    Φb := hΦ'b
    sound := hsound'
    orig := orig'
    orig_adj := fun x y hxy => by
      rw [hH'_sup] at hxy
      cases x with
      | inl u1 =>
        cases y with
        | inl u2 => exact st.orig_adj u1.1 u2.1 hxy
        | inr c2 => rcases hxy with ⟨hu1, _⟩; exact st.orig_adj u1.1 v (Hplus.symm.symm _ _ hu1)
      | inr c1 =>
        cases y with
        | inl u2 => rcases hxy with ⟨hu2, _⟩; exact st.orig_adj v u2.1 hu2
        | inr c2 => exact Or.inl rfl
    fiber_le := fun {decG0} w => by
      rw [hfiber_orig' w]
      by_cases hw : w = st.orig v
      · subst hw
        simp only [↓reduceIte]
        have hv_orig := @SpreadState.high_deg_orig _ _ _ _ _ _ st _ decG0 v hv5
        have hdv5 : 5 ≤ (G₀ ⊔ edge a₀ b₀).degree (st.orig v) := by omega
        have hdeq : d = (G₀ ⊔ edge a₀ b₀).degree (st.orig v) := hv_orig.2
        simp only [hdv5, ↓reduceIte]
        dsimp only [m]; omega
      · simp only [hw, ↓reduceIte]; exact st.fiber_le w
    high_deg_orig := fun {decH' decG0} x hx => by
      have hdeg_eq' : (H' ⊔ edge a' b').degree x = Hplus'.degree x := by
        simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
        congr 1; ext y; simp [hH'_sup]
      rw [hdeg_eq'] at hx ⊢
      cases x with
      | inr c =>
        exfalso
        have hle4 : Hplus'.degree (Sum.inr c) ≤ 4 := by
          convert spreadVertexGraph_chain_deg_le_four Hplus v hm1 slot c
        omega
      | inl u =>
        have hdu : Hplus'.degree (Sum.inl u) = Hplus.degree u.1 :=
          spreadVertexGraph_inl_degree Hplus v hm1 slot u
        rw [hdu] at hx ⊢
        have hu_orig := @SpreadState.high_deg_orig _ _ _ _ _ _ st _ decG0 u.1 hx
        refine ⟨?_, hu_orig.2⟩
        change (Finset.univ.filter fun y => orig' y = st.orig u.1).card = 1
        rw [hfiber_orig' (st.orig u.1)]
        simp only [horig_ne u, ↓reduceIte]
        exact hu_orig.1 }
  refine ⟨st', fun {decH'} => ?_⟩
  -- Compare cardinalities of `{x | 5 ≤ deg x}`: `st'` strictly loses `v` and adds no high-deg vertices!
  have hdeg_st' : ∀ x, (st'.H ⊔ edge st'.a st'.b).degree x = Hplus'.degree x := fun x => by
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1; ext y; simp [st', hH'_sup]
  have hsub : (Finset.univ.filter fun x : SpreadVert st.V v m =>
        5 ≤ (st'.H ⊔ edge st'.a st'.b).degree x).card ≤
      ((Finset.univ.filter fun x : st.V => 5 ≤ Hplus.degree x).erase v).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => match x with | Sum.inl u => u.1 | Sum.inr _ => v) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx' : 5 ≤ Hplus'.degree x := by rw [← hdeg_st' x]; exact hx
      cases x with
      | inr c =>
        exfalso
        have hle4 : Hplus'.degree (Sum.inr c) ≤ 4 := by
          convert spreadVertexGraph_chain_deg_le_four Hplus v hm1 slot c
        omega
      | inl u =>
        rw [spreadVertexGraph_inl_degree] at hx'
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨u.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'⟩⟩)
    · intro x1 hx1 x2 hx2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      have h1 : 5 ≤ Hplus'.degree x1 := by rw [← hdeg_st' x1]; exact hx1
      have h2 : 5 ≤ Hplus'.degree x2 := by rw [← hdeg_st' x2]; exact hx2
      cases x1 with
      | inr c =>
        exfalso
        have hle4 : Hplus'.degree (Sum.inr c) ≤ 4 := by
          convert spreadVertexGraph_chain_deg_le_four Hplus v hm1 slot c
        omega
      | inl u1 =>
        cases x2 with
        | inr c =>
          exfalso
          have hle4 : Hplus'.degree (Sum.inr c) ≤ 4 := by
            convert spreadVertexGraph_chain_deg_le_four Hplus v hm1 slot c
          omega
        | inl u2 => exact congrArg Sum.inl (Subtype.ext hEq)
  have hv_mem : v ∈ Finset.univ.filter (fun x : st.V => 5 ≤ Hplus.degree x) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hv5⟩
  have hlt : ((Finset.univ.filter fun x : st.V => 5 ≤ Hplus.degree x).erase v).card <
      (Finset.univ.filter fun x : st.V => 5 ≤ Hplus.degree x).card :=
    Finset.card_erase_lt_of_mem hv_mem
  exact lt_of_le_of_lt hsub hlt

/-- **Treewidth `≤ k` via finite tree decompositions**: there is a finite connected acyclic
indexing graph `T` and bags `bag : I → Finset V` covering all vertices (each vertex in a nonempty
connected subtree of `T`) and all edges, with every bag having size at most `k + 1`. -/
structure TreeDecomp {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  T : SimpleGraph I
  isTree : T.IsTree
  bag : I → Finset V
  bag_card : ∀ t : I, (bag t).card ≤ k + 1
  cover_vert : ∀ v : V, ∃ t : I, v ∈ bag t
  cover_edge : ∀ u v : V, G.Adj u v → ∃ t : I, u ∈ bag t ∧ v ∈ bag t
  connected : ∀ v : V, ∀ t1 t2 : I, v ∈ bag t1 → v ∈ bag t2 →
    ∃ p : T.Walk t1 t2, ∀ t ∈ p.support, v ∈ bag t

attribute [instance] TreeDecomp.fintypeI TreeDecomp.decEqI

/-- **Master global planar degree-4 spreading theorem** (`Proposition~\ref{planar-deg4}`):
for ANY finite triangle-covered graph `G₀` and non-adjacent pair `(a₀, b₀)` such that
`G₀ ⊔ edge a₀ b₀` is straight-line planar in `ℝ²`, there exists a finite graph `H` with
marked pair `(a', b')` such that:
1. `IsPlanar (H ⊔ edge a' b')` (genuine `ℝ²` straight-line embedding WITH the veto edge);
2. `∀ x, (H ⊔ edge a' b').degree x ≤ 4` (maximum degree at most `4` WITH the veto edge);
3. Exact linear vertex bound `|V(H)| ≤ |V(G₀)| + 7 * ∑ w, (G₀ ⊔ edge a₀ b₀).degree w`;
4. Deterministic homomorphism `Φ : H →g G₀` with `Φ a' = a₀, Φ b' = b₀` (lifting BOTH real
   and scale-`s` integral weight-3 colorings with identical `{a, b}` event mass / count);
5. Exact soundness: every weight-3 fractional coloring `f` of `H` projects to a weight-3
   fractional coloring `g` of `G₀` with `eventMass g.w {a₀} {b₀} = eventMass f.w {a'} {b'}`;
6. Sharpened treewidth preservation: if `G₀ ⊔ edge a₀ b₀` has maximum degree `≤ D` (`D ≥ 2`)
   and admits a tree decomposition of width `tw`, then `H ⊔ edge a' b'` admits a tree
   decomposition of width `(7 * D - 13) * (tw + 1) - 1`! -/
theorem spreadAll_isPlanar_deg4 {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (G₀ : SimpleGraph V₀) (a₀ b₀ : V₀)
    (hab₀ : a₀ ≠ b₀) (hnadj₀ : ¬ G₀.Adj a₀ b₀)
    (hplan₀ : IsPlanar (G₀ ⊔ edge a₀ b₀))
    (htri₀ : ∀ w : V₀, ∃ x y : V₀, G₀.Adj w x ∧ G₀.Adj x y ∧ G₀.Adj y w)
    [DecidableRel (G₀ ⊔ edge a₀ b₀).Adj] :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V')
      (H : SimpleGraph V') (a' b' : V'),
        a' ≠ b' ∧ ¬ H.Adj a' b' ∧
        (3 : ℝ) ≤ fracChromaticNumber H ∧
        IsPlanar (H ⊔ edge a' b') ∧
        (∀ [DecidableRel (H ⊔ edge a' b').Adj] (x : V'), (H ⊔ edge a' b').degree x ≤ 4) ∧
        Fintype.card V' ≤ Fintype.card V₀ + 7 * ∑ w : V₀, (G₀ ⊔ edge a₀ b₀).degree w ∧
        (∃ Φ : H →g G₀, Φ a' = a₀ ∧ Φ b' = b₀) ∧
        (∀ f : FracColoring H, f.weight = 3 →
          ∃ g : FracColoring G₀, g.weight = 3 ∧ eventMass g.w {a₀} {b₀} = eventMass f.w {a'} {b'}) ∧
        (∀ (D tw : ℕ), 2 ≤ D → (∀ w : V₀, (G₀ ⊔ edge a₀ b₀).degree w ≤ D) →
          Nonempty (TreeDecomp (G₀ ⊔ edge a₀ b₀) tw) →
          Nonempty (TreeDecomp (H ⊔ edge a' b') ((7 * D - 13) * (tw + 1) - 1))) := by
  classical
  -- Base `SpreadState` on `G₀`.
  let st0 : SpreadState G₀ a₀ b₀ := {
    V := V₀
    H := G₀
    a := a₀
    b := b₀
    hab := hab₀
    hnadj := hnadj₀
    has_tri := let ⟨x, y, h⟩ := htri₀ a₀; ⟨a₀, x, y, h⟩
    hplan := hplan₀
    Φ := SimpleGraph.Hom.id
    Φa := rfl
    Φb := rfl
    sound := fun f hf => ⟨f, hf, rfl⟩
    orig := id
    orig_adj := fun _ _ h => Or.inr h
    fiber_le := fun w => by
      have hcard : (Finset.univ.filter fun x : V₀ => id x = w).card = 1 := by
        simp [Finset.filter_eq']
      rw [hcard]; split_ifs <;> omega
    high_deg_orig := fun x _ => by
      refine ⟨by simp [Finset.filter_eq'], ?_⟩
      simp only [id_eq]; convert rfl }
  -- Strong induction on the number of high-degree vertices `≥ 5`.
  have hreach : ∀ n : ℕ, ∀ st : SpreadState G₀ a₀ b₀,
      ∀ [DecidableRel (st.H ⊔ edge st.a st.b).Adj],
      (Finset.univ.filter fun x : st.V => 5 ≤ (st.H ⊔ edge st.a st.b).degree x).card ≤ n →
      ∃ st' : SpreadState G₀ a₀ b₀,
        ∀ [DecidableRel (st'.H ⊔ edge st'.a st'.b).Adj] (x : st'.V),
          (st'.H ⊔ edge st'.a st'.b).degree x ≤ 4 := by
    intro n
    induction n with
    | zero =>
      intro st dec0 hle
      have hemp : (Finset.univ.filter fun y : st.V => 5 ≤ (st.H ⊔ edge st.a st.b).degree y) = ∅ :=
        Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hle)
      refine ⟨st, fun {dec} x => ?_⟩
      by_contra hgt
      have h5 : 5 ≤ (st.H ⊔ edge st.a st.b).degree x := by omega
      have hnot : x ∉ (∅ : Finset st.V) := Finset.notMem_empty x
      rw [← hemp] at hnot
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, by convert h5⟩)
    | succ n ih =>
      intro st _ hle
      by_cases hempty : (Finset.univ.filter fun x : st.V => 5 ≤ (st.H ⊔ edge st.a st.b).degree x).Nonempty
      · obtain ⟨v, hv⟩ := hempty
        have hv5 : 5 ≤ (st.H ⊔ edge st.a st.b).degree v := (Finset.mem_filter.1 hv).2
        obtain ⟨st1, hlt⟩ := spreadState_step htri₀ st v hv5
        let _dec1 : DecidableRel (st1.H ⊔ edge st1.a st1.b).Adj := Classical.decRel _
        exact @ih st1 _dec1 (Nat.le_of_lt_succ (lt_of_lt_of_le (@hlt _dec1) hle))
      · refine ⟨st, fun {dec} x => ?_⟩
        by_contra hgt
        apply hempty
        refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        have : 5 ≤ (st.H ⊔ edge st.a st.b).degree x := by omega
        convert this
  obtain ⟨stf, hdegf⟩ := hreach _ st0 le_rfl
  -- Vertex count bound from fiber bounds.
  have hcard : Fintype.card stf.V ≤ Fintype.card V₀ + 7 * ∑ w : V₀, (G₀ ⊔ edge a₀ b₀).degree w := by
    have hsum : Fintype.card stf.V =
        ∑ w : V₀, (Finset.univ.filter fun x : stf.V => stf.orig x = w).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := stf.orig) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_eq_sum_ones]
    rw [hsum]
    calc ∑ w : V₀, (Finset.univ.filter fun x : stf.V => stf.orig x = w).card
        ≤ ∑ w : V₀, (if 5 ≤ (G₀ ⊔ edge a₀ b₀).degree w then 7 * (G₀ ⊔ edge a₀ b₀).degree w - 13 else 1) :=
          Finset.sum_le_sum fun w _ => stf.fiber_le w
      _ ≤ ∑ w : V₀, (1 + 7 * (G₀ ⊔ edge a₀ b₀).degree w) := by
          refine Finset.sum_le_sum fun w _ => ?_; split_ifs <;> omega
      _ = Fintype.card V₀ + 7 * ∑ w : V₀, (G₀ ⊔ edge a₀ b₀).degree w := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Finset.mul_sum]
  -- Treewidth bound from fiber expansion of any `TreeDecomp (G₀ ⊔ edge a₀ b₀) tw`.
  have htw : ∀ (D tw : ℕ), 2 ≤ D → (∀ w : V₀, (G₀ ⊔ edge a₀ b₀).degree w ≤ D) →
      Nonempty (TreeDecomp (G₀ ⊔ edge a₀ b₀) tw) →
      Nonempty (TreeDecomp (stf.H ⊔ edge stf.a stf.b) ((7 * D - 13) * (tw + 1) - 1)) := by
    intro D tw hD2 hdegD ⟨td⟩
    let bag' : td.I → Finset stf.V := fun t =>
      Finset.univ.filter fun x : stf.V => stf.orig x ∈ td.bag t
    refine ⟨{
      I := td.I
      T := td.T
      isTree := td.isTree
      bag := bag'
      bag_card := fun t => by
        have hpart : (bag' t).card =
            ∑ w ∈ td.bag t, (Finset.univ.filter fun x : stf.V => stf.orig x = w).card := by
          dsimp only [bag']
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := stf.orig)
            (fun x hx => (Finset.mem_filter.1 hx).2)]
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
        rw [hpart]
        have hfibD : ∀ w : V₀, (Finset.univ.filter fun x : stf.V => stf.orig x = w).card ≤ 7 * D - 13 := by
          intro w
          have h1 := stf.fiber_le w
          have h2 := hdegD w
          split_ifs at h1 <;> omega
        have hle1 : ∑ w ∈ td.bag t, (Finset.univ.filter fun x : stf.V => stf.orig x = w).card ≤
            (td.bag t).card * (7 * D - 13) := by
          calc _ ≤ ∑ _w ∈ td.bag t, (7 * D - 13) := Finset.sum_le_sum fun w _ => hfibD w
            _ = (td.bag t).card * (7 * D - 13) := by rw [Finset.sum_const, smul_eq_mul]
        have hle2 : (td.bag t).card * (7 * D - 13) ≤ (7 * D - 13) * (tw + 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (td.bag_card t)
        have hpos : 1 ≤ (7 * D - 13) * (tw + 1) := by
          have : 1 ≤ 7 * D - 13 := by omega
          exact Nat.mul_pos this (Nat.succ_pos tw)
        omega
      cover_vert := fun x => by
        obtain ⟨t, ht⟩ := td.cover_vert (stf.orig x)
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      cover_edge := fun x y hxy => by
        rcases stf.orig_adj x y hxy with heq | hadj
        · obtain ⟨t, ht⟩ := td.cover_vert (stf.orig x)
          exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, heq ▸ ht⟩⟩
        · obtain ⟨t, hx, hy⟩ := td.cover_edge _ _ hadj
          exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
      connected := fun x t1 t2 ht1 ht2 => by
        obtain ⟨p, hp⟩ := td.connected (stf.orig x) t1 t2
          (Finset.mem_filter.1 ht1).2 (Finset.mem_filter.1 ht2).2
        exact ⟨p, fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, hp t ht⟩⟩ }⟩
  have hchi_ge : (3 : ℝ) ≤ fracChromaticNumber stf.H := by
    obtain ⟨x, y, z, hxy, hyz, hzx⟩ := stf.has_tri
    have h1 : x ≠ y := stf.H.ne_of_adj hxy
    have h2 : y ≠ z := stf.H.ne_of_adj hyz
    have h3 : z ≠ x := stf.H.ne_of_adj hzx
    let K : Finset stf.V := {x, y, z}
    have hKcard : K.card = 3 := by simp [K, h1, h2, h3.symm]
    have hKcl : stf.H.IsClique (K : Set stf.V) := by
      intro u hu v hv hne
      simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hxy
      · exact stf.H.symm.symm _ _ hzx
      · exact stf.H.symm.symm _ _ hxy
      · exact absurd rfl hne
      · exact hyz
      · exact hzx
      · exact stf.H.symm.symm _ _ hyz
      · exact absurd rfl hne
    have hle := card_le_fracChromaticNumber_of_isClique (G := stf.H) hKcl
    rw [hKcard] at hle; simpa using hle
  exact ⟨stf.V, stf.fintypeV, stf.decEqV, stf.H, stf.a, stf.b,
    stf.hab, stf.hnadj, hchi_ge, stf.hplan, hdegf, hcard, ⟨stf.Φ, stf.Φa, stf.Φb⟩, stf.sound, htw⟩

end GlobalSpread

end PlanarDeg4Embed

end FracDenom
