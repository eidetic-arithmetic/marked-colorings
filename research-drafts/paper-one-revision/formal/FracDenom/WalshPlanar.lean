/-
Planar layout of the structured Walsh trial-system macro-incidence graph (`Proposition~\ref{walsh-planar}(b)`).

For every `k : ℕ` (`r = 2 ^ k`):
* `WalshNode k`: vertices of the two mirrored depth-`k` binary trees plus `k` rightmost doublings
  (`card_walshNode : Fintype.card (WalshNode k) = 4 * 2 ^ k + k - 2`);
* `WalshEmbNode k`: `WalshNode k` augmented with 2 bend vertices per left nested arch so that
  every arch is a 3-segment orthogonal polyline;
* `walshMacroGraph k : SimpleGraph (WalshEmbNode k)`: the actual macro-incidence graph;
* `walshCoords k : WalshEmbNode k → ℤ × ℤ`: explicit closed-form grid embedding in `ℝ²`;
* `walshMacroGraph_isPlanar`: **for ALL `k : ℕ`, `IsPlanar (walshMacroGraph k)`** — a genuine
  infinite-family straight-line planar embedding proof in `ℝ²`!
-/
import FracDenom.PlanarEmbed

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace WalshPlanar

/-- Vertices of the Walsh macro-incidence graph (before subdividing the `k` left arches) for `r = 2 ^ k`. -/
inductive WalshNode (k : ℕ) where
  | upper (d : Fin (k + 1)) (j : Fin (2 ^ d.val))
  | lower (d : Fin (k + 1)) (j : Fin (2 ^ d.val))
  | doub (s : Fin k)
  deriving DecidableEq

instance (k : ℕ) : Fintype (WalshNode k) := by
  let e : WalshNode k ≃
      (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕ (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕ Fin k :=
    { toFun := fun
        | .upper d j => Sum.inl ⟨d, j⟩
        | .lower d j => Sum.inr (Sum.inl ⟨d, j⟩)
        | .doub s => Sum.inr (Sum.inr s)
      invFun := fun
        | Sum.inl ⟨d, j⟩ => .upper d j
        | Sum.inr (Sum.inl ⟨d, j⟩) => .lower d j
        | Sum.inr (Sum.inr s) => .doub s
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨d, j⟩ | ⟨d, j⟩ | s <;> rfl }
  exact Fintype.ofEquiv _ e.symm

lemma sum_two_pow (k : ℕ) : ∑ d : Fin (k + 1), 2 ^ d.val = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega

/-- Exact vertex count of `WalshNode k`: `4 * 2 ^ k + k - 2`. -/
theorem card_walshNode (k : ℕ) :
    Fintype.card (WalshNode k) = 4 * 2 ^ k + k - 2 := by
  let e : WalshNode k ≃
      (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕ (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕ Fin k :=
    { toFun := fun
        | .upper d j => Sum.inl ⟨d, j⟩
        | .lower d j => Sum.inr (Sum.inl ⟨d, j⟩)
        | .doub s => Sum.inr (Sum.inr s)
      invFun := fun
        | Sum.inl ⟨d, j⟩ => .upper d j
        | Sum.inr (Sum.inl ⟨d, j⟩) => .lower d j
        | Sum.inr (Sum.inr s) => .doub s
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨d, j⟩ | ⟨d, j⟩ | s <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_two_pow]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  omega

/-! ### Real Infinite-Family Straight-Line Planarity of the Walsh Macro-Graph -/

/-- Vertices of the straight-line Walsh macro-incidence graph: `WalshNode k` plus two bend
vertices `archUp d, archLow d` per left nested arch (`d < k`), turning each arch into a
3-segment orthogonal polyline. -/
inductive WalshEmbNode (k : ℕ) where
  | upper (d : Fin (k + 1)) (j : Fin (2 ^ d.val))
  | lower (d : Fin (k + 1)) (j : Fin (2 ^ d.val))
  | archUp (d : Fin k)
  | archLow (d : Fin k)
  | doub (s : Fin k)
  deriving DecidableEq

/-- Explicit integer grid coordinates `walshCoords k : WalshEmbNode k → ℤ × ℤ`. -/
def walshCoords (k : ℕ) : WalshEmbNode k → ℤ × ℤ
  | .upper d j => ((2 * (j.val : ℤ) + 1) * (2 : ℤ) ^ (k - d.val), ((k + 1 - d.val : ℕ) : ℤ))
  | .lower d j => ((2 * (j.val : ℤ) + 1) * (2 : ℤ) ^ (k - d.val), -((k + 1 - d.val : ℕ) : ℤ))
  | .archUp d => (-((k - d.val : ℕ) : ℤ), ((k + 1 - d.val : ℕ) : ℤ))
  | .archLow d => (-((k - d.val : ℕ) : ℤ), -((k + 1 - d.val : ℕ) : ℤ))
  | .doub s => ((2 : ℤ) ^ (k + 1) + (s.val : ℤ), 1)

/-- Directed edge families of `walshMacroGraph k`. -/
inductive WalshEdge (k : ℕ) where
  | uTree (d : Fin k) (j : Fin (2 ^ d.val)) (b : Fin 2)
  | lTree (d : Fin k) (j : Fin (2 ^ d.val)) (b : Fin 2)
  | uHoriz (d : Fin (k + 1)) (j : ℕ) (hj : j + 1 < 2 ^ d.val)
  | lHoriz (d : Fin (k + 1)) (j : ℕ) (hj : j + 1 < 2 ^ d.val)
  | leafVert (i : Fin (2 ^ k))
  | archTop (d : Fin k)
  | archBot (d : Fin k)
  | archVert (d : Fin k)
  | doubStart (hk : 0 < k)
  | doubStep (s : ℕ) (hs : s + 1 < k)

/-- Ordered endpoints `(src, dst)` of a `WalshEdge k`. -/
def edgeEnds {k : ℕ} : WalshEdge k → WalshEmbNode k × WalshEmbNode k
  | .uTree d j b =>
    (.upper d.castSucc j, .upper d.succ ⟨2 * j.val + b.val, by
      have hj := j.isLt; have hb := b.isLt; rw [Fin.val_succ, pow_succ]; omega⟩)
  | .lTree d j b =>
    (.lower d.castSucc j, .lower d.succ ⟨2 * j.val + b.val, by
      have hj := j.isLt; have hb := b.isLt; rw [Fin.val_succ, pow_succ]; omega⟩)
  | .uHoriz d j hj => (.upper d ⟨j, by omega⟩, .upper d ⟨j + 1, hj⟩)
  | .lHoriz d j hj => (.lower d ⟨j, by omega⟩, .lower d ⟨j + 1, hj⟩)
  | .leafVert i => (.upper (Fin.last k) i, .lower (Fin.last k) i)
  | .archTop d => (.archUp d, .upper d.castSucc ⟨0, Nat.two_pow_pos _⟩)
  | .archBot d => (.archLow d, .lower d.castSucc ⟨0, Nat.two_pow_pos _⟩)
  | .archVert d => (.archUp d, .archLow d)
  | .doubStart hk =>
    (.upper (Fin.last k) ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩, .doub ⟨0, hk⟩)
  | .doubStep s hs => (.doub ⟨s, by omega⟩, .doub ⟨s + 1, hs⟩)

lemma edgeEnds_ne {k : ℕ} (e : WalshEdge k) : (edgeEnds e).1 ≠ (edgeEnds e).2 := by
  intro h
  cases e with
  | uTree d j b => injection h with hd _; have := congrArg Fin.val hd; simp at this
  | lTree d j b => injection h with hd _; have := congrArg Fin.val hd; simp at this
  | uHoriz d j hj => injection h with _ hj'; simp at hj'
  | lHoriz d j hj => injection h with _ hj'; simp at hj'
  | leafVert i => cases h
  | archTop d => cases h
  | archBot d => cases h
  | archVert d => cases h
  | doubStart hk => cases h
  | doubStep s hs => injection h with hs'; have := congrArg Fin.val hs'; dsimp at this; omega

/-- The structured Walsh macro-incidence graph on `WalshEmbNode k`. -/
def walshMacroGraph (k : ℕ) : SimpleGraph (WalshEmbNode k) where
  Adj u v := ∃ e : WalshEdge k, (edgeEnds e = (u, v)) ∨ (edgeEnds e = (v, u))
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ => by
    rcases h with h | h <;> exact edgeEnds_ne e (by rw [h])⟩

/-! ### Clean axis-aligned bounding-box separation helpers -/

/-- Axis-aligned bounding-box disjointness for two integer segments `a-b` and `c-d`. -/
private def BoxDisj (a b c d : ℤ × ℤ) : Prop :=
  max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
  max a.2 b.2 < min c.2 d.2 ∨ max c.2 d.2 < min a.2 b.2

private lemma BoxDisj.symm {a b c d : ℤ × ℤ} (h : BoxDisj a b c d) : BoxDisj c d a b := by
  unfold BoxDisj at h ⊢; tauto

private lemma BoxDisj.toDisjoint {a b c d : ℤ × ℤ} (h : BoxDisj a b c d) :
    Disjoint (PlanarEmbed.ClosedSeg (PlanarEmbed.intToReal a) (PlanarEmbed.intToReal b))
      (PlanarEmbed.ClosedSeg (PlanarEmbed.intToReal c) (PlanarEmbed.intToReal d)) := by
  rcases h with h | h | h | h
  · exact PlanarEmbed.seg_disjoint_of_fst_lt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : a.1 < c.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : a.1 < d.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : b.1 < c.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : b.1 < d.1))
  · exact (PlanarEmbed.seg_disjoint_of_fst_lt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : c.1 < a.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : c.1 < b.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : d.1 < a.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : d.1 < b.1))).symm
  · exact PlanarEmbed.seg_disjoint_of_snd_lt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : a.2 < c.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : a.2 < d.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : b.2 < c.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : b.2 < d.2))
  · exact (PlanarEmbed.seg_disjoint_of_snd_lt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : c.2 < a.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : c.2 < b.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : d.2 < a.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : d.2 < b.2))).symm

private lemma BoxDisj.reflectY {a b c d : ℤ × ℤ} (h : BoxDisj a b c d) :
    BoxDisj (a.1, -a.2) (b.1, -b.2) (c.1, -c.2) (d.1, -d.2) := by
  unfold BoxDisj at h ⊢
  rcases h with h | h | h | h
  · left; exact h
  · right; left; exact h
  · right; right; right; dsimp; omega
  · right; right; left; dsimp; omega

private lemma point_not_mem_of_out_box {a b p : ℤ × ℤ}
    (h : p.1 < min a.1 b.1 ∨ max a.1 b.1 < p.1 ∨ p.2 < min a.2 b.2 ∨ max a.2 b.2 < p.2) :
    PlanarEmbed.intToReal p ∉
      PlanarEmbed.ClosedSeg (PlanarEmbed.intToReal a) (PlanarEmbed.intToReal b) := by
  rcases h with h | h | h | h
  · exact PlanarEmbed.point_not_mem_seg_of_fst_lt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : p.1 < a.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : p.1 < b.1))
  · exact PlanarEmbed.point_not_mem_seg_of_fst_gt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : a.1 < p.1))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : b.1 < p.1))
  · exact PlanarEmbed.point_not_mem_seg_of_snd_lt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : p.2 < a.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : p.2 < b.2))
  · exact PlanarEmbed.point_not_mem_seg_of_snd_gt
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : a.2 < p.2))
      (by dsimp [PlanarEmbed.intToReal]; exact_mod_cast (by omega : b.2 < p.2))

private lemma tree_x_pos {k d j : ℕ} : (0 : ℤ) < (2 * (j : ℤ) + 1) * (2 : ℤ) ^ (k - d) := by
  have h1 : (0 : ℤ) < 2 * (j : ℤ) + 1 := by omega
  have h2 : (0 : ℤ) < (2 : ℤ) ^ (k - d) := by positivity
  exact mul_pos h1 h2

private lemma tree_x_lt {k d j : ℕ} (hd : d ≤ k) (hj : j < 2 ^ d) :
    (2 * (j : ℤ) + 1) * (2 : ℤ) ^ (k - d) < (2 : ℤ) ^ (k + 1) := by
  have h1 : (2 * j + 1) * 2 ^ (k - d) < 2 ^ (k + 1) := by
    have h2 : 2 * j + 1 < 2 * 2 ^ d := by omega
    calc (2 * j + 1) * 2 ^ (k - d) < (2 * 2 ^ d) * 2 ^ (k - d) :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
      _ = 2 * (2 ^ d * 2 ^ (k - d)) := by ring
      _ = 2 * 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hd]
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  have h1z : (((2 * j + 1) * 2 ^ (k - d) : ℕ) : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h1z
  exact h1z

private lemma two_pow_step {k d : ℕ} (hd : d < k) :
    (2 ^ (k - d) : ℤ) = 2 * (2 ^ (k - (d + 1)) : ℤ) := by
  have h1 : k - d = (k - (d + 1)) + 1 := by omega
  rw [h1, pow_succ]; ring

private lemma walshCoords_injective (k : ℕ) : Function.Injective (walshCoords k) := by
  intro u v h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases u with
  | upper d1 j1 =>
    have hp1 := @tree_x_pos k d1.val j1.val
    have hl1 := tree_x_lt (Nat.le_of_lt_succ d1.isLt) j1.isLt
    cases v with
    | upper d2 j2 =>
      simp only [walshCoords] at hx hy
      have hd : d1 = d2 := Fin.ext (by omega)
      subst hd
      have hpos : (2 : ℤ) ^ (k - d1.val) ≠ 0 := by positivity
      have hj : 2 * (j1.val : ℤ) + 1 = 2 * (j2.val : ℤ) + 1 := mul_right_cancel₀ hpos hx
      congr 1; exact Fin.ext (by omega)
    | lower d2 j2 => simp only [walshCoords] at hy; omega
    | archUp d2 => simp only [walshCoords] at hx; omega
    | archLow d2 => simp only [walshCoords] at hy; omega
    | doub s2 => simp only [walshCoords] at hx; omega
  | lower d1 j1 =>
    have hp1 := @tree_x_pos k d1.val j1.val
    cases v with
    | upper d2 j2 => simp only [walshCoords] at hy; omega
    | lower d2 j2 =>
      simp only [walshCoords] at hx hy
      have hd : d1 = d2 := Fin.ext (by omega)
      subst hd
      have hpos : (2 : ℤ) ^ (k - d1.val) ≠ 0 := by positivity
      have hj : 2 * (j1.val : ℤ) + 1 = 2 * (j2.val : ℤ) + 1 := mul_right_cancel₀ hpos hx
      congr 1; exact Fin.ext (by omega)
    | archUp d2 => simp only [walshCoords] at hy; omega
    | archLow d2 => simp only [walshCoords] at hx; omega
    | doub s2 => simp only [walshCoords] at hy; omega
  | archUp d1 =>
    cases v with
    | upper d2 j2 => have := @tree_x_pos k d2.val j2.val; simp only [walshCoords] at hx; omega
    | lower d2 j2 => simp only [walshCoords] at hy; omega
    | archUp d2 => simp only [walshCoords] at hy; congr 1; exact Fin.ext (by omega)
    | archLow d2 => simp only [walshCoords] at hy; omega
    | doub s2 => have : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := (by positivity); simp only [walshCoords] at hx; omega
  | archLow d1 =>
    cases v with
    | upper d2 j2 => simp only [walshCoords] at hy; omega
    | lower d2 j2 => have := @tree_x_pos k d2.val j2.val; simp only [walshCoords] at hx; omega
    | archUp d2 => simp only [walshCoords] at hy; omega
    | archLow d2 => simp only [walshCoords] at hy; congr 1; exact Fin.ext (by omega)
    | doub s2 => simp only [walshCoords] at hy; omega
  | doub s1 =>
    cases v with
    | upper d2 j2 => have := tree_x_lt (Nat.le_of_lt_succ d2.isLt) j2.isLt; simp only [walshCoords] at hx; omega
    | lower d2 j2 => simp only [walshCoords] at hy; omega
    | archUp d2 => have : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := (by positivity); simp only [walshCoords] at hx; omega
    | archLow d2 => simp only [walshCoords] at hy; omega
    | doub s2 => simp only [walshCoords] at hx; congr 1; exact Fin.ext (by omega)

/-! ### Part 1: No third vertex lies on any edge segment -/

/-- Modular `point_not_on_edge` proved via axis-aligned bounding boxes. -/
private lemma walsh_point_not_on_edge (k : ℕ) (e : WalshEdge k) (w : WalshEmbNode k)
    (hw1 : w ≠ (edgeEnds e).1) (hw2 : w ≠ (edgeEnds e).2) :
    PlanarEmbed.intToReal (walshCoords k w) ∉
      PlanarEmbed.ClosedSeg (PlanarEmbed.intToReal (walshCoords k (edgeEnds e).1))
        (PlanarEmbed.intToReal (walshCoords k (edgeEnds e).2)) := by
  apply point_not_mem_of_out_box
  cases e with
  | uTree d j b =>
    have hpow := two_pow_step d.isLt
    have hpos : (0 : ℤ) < 2 ^ (k - (d.val + 1)) := by positivity
    cases w with
    | upper dw jw =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
      by_cases hdw : dw.val = d.val
      · have hde : dw = d.castSucc := Fin.ext hdw; subst hde
        have hjne : jw.val ≠ j.val := fun h => hw1 (by congr 1; exact Fin.ext h)
        simp only [Fin.val_castSucc] at *
        rw [hpow]
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have h1 : (jw.val : ℤ) + 1 ≤ j.val := by exact_mod_cast hlt
          have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
          left; apply lt_min <;> nlinarith
        · have h1 : (j.val : ℤ) + 1 ≤ jw.val := by exact_mod_cast hgt
          have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
          right; left; apply max_lt <;> nlinarith
      · by_cases hdw2 : dw.val = d.val + 1
        · have hde : dw = d.succ := Fin.ext hdw2; subst hde
          have hjne : jw.val ≠ 2 * j.val + b.val := fun h => hw2 (by congr 1; exact Fin.ext h)
          simp only [Fin.val_succ] at *
          rw [hpow]
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · have h1 : (jw.val : ℤ) + 1 ≤ 2 * (j.val : ℤ) + (b.val : ℤ) := by exact_mod_cast hlt
            have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
            left; apply lt_min <;> nlinarith
          · have h1 : 2 * (j.val : ℤ) + (b.val : ℤ) + 1 ≤ jw.val := by exact_mod_cast hgt
            have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
            right; left; apply max_lt <;> nlinarith
        · by_cases hlt : dw.val < d.val
          · right; right; right; omega
          · right; right; left; omega
    | lower _ _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; right; right; left; omega
    | archUp _ =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := @tree_x_pos k d.val j.val
      have h2 := @tree_x_pos k (d.val + 1) (2 * j.val + b.val)
      push_cast at h2; left; omega
    | archLow _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; right; right; left; omega
    | doub _ =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := tree_x_lt (Nat.le_of_lt d.isLt) j.isLt
      have h2 := tree_x_lt (show d.val + 1 ≤ k by omega) (show 2 * j.val + b.val < 2 ^ (d.val + 1) by rw [pow_succ]; omega)
      push_cast at h2; right; left; omega
  | lTree d j b =>
    have hpow := two_pow_step d.isLt
    have hpos : (0 : ℤ) < 2 ^ (k - (d.val + 1)) := by positivity
    cases w with
    | upper _ _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; right; right; right; omega
    | lower dw jw =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
      by_cases hdw : dw.val = d.val
      · have hde : dw = d.castSucc := Fin.ext hdw; subst hde
        have hjne : jw.val ≠ j.val := fun h => hw1 (by congr 1; exact Fin.ext h)
        simp only [Fin.val_castSucc] at *
        rw [hpow]
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have h1 : (jw.val : ℤ) + 1 ≤ j.val := by exact_mod_cast hlt
          have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
          left; apply lt_min <;> nlinarith
        · have h1 : (j.val : ℤ) + 1 ≤ jw.val := by exact_mod_cast hgt
          have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
          right; left; apply max_lt <;> nlinarith
      · by_cases hdw2 : dw.val = d.val + 1
        · have hde : dw = d.succ := Fin.ext hdw2; subst hde
          have hjne : jw.val ≠ 2 * j.val + b.val := fun h => hw2 (by congr 1; exact Fin.ext h)
          simp only [Fin.val_succ] at *
          rw [hpow]
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · have h1 : (jw.val : ℤ) + 1 ≤ 2 * (j.val : ℤ) + (b.val : ℤ) := by exact_mod_cast hlt
            have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
            left; apply lt_min <;> nlinarith
          · have h1 : 2 * (j.val : ℤ) + (b.val : ℤ) + 1 ≤ jw.val := by exact_mod_cast hgt
            have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
            right; left; apply max_lt <;> nlinarith
        · by_cases hlt : dw.val < d.val
          · right; right; left; omega
          · right; right; right; omega
    | archUp _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; right; right; right; omega
    | archLow _ =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := @tree_x_pos k d.val j.val
      have h2 := @tree_x_pos k (d.val + 1) (2 * j.val + b.val)
      push_cast at h2; left; omega
    | doub _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; right; right; right; omega
  | uHoriz d j hj =>
    have hpos : (0 : ℤ) < 2 ^ (k - d.val) := by positivity
    cases w with
    | upper dw jw =>
      simp only [edgeEnds, walshCoords, Nat.cast_add, Nat.cast_one] at *
      by_cases hdw : dw.val = d.val
      · have hde : dw = d := Fin.ext hdw; subst hde
        have hj1 : jw.val ≠ j := fun h => hw1 (by congr 1; exact Fin.ext h)
        have hj2 : jw.val ≠ j + 1 := fun h => hw2 (by congr 1; exact Fin.ext h)
        by_cases hlt : jw.val < j
        · have h1 : (jw.val : ℤ) + 1 ≤ j := by omega
          left; apply lt_min <;> nlinarith
        · have h1 : (j : ℤ) + 2 ≤ jw.val := by omega
          right; left; apply max_lt <;> nlinarith
      · by_cases hlt : dw.val < d.val
        · right; right; right; omega
        · right; right; left; omega
    | lower _ _ => simp only [edgeEnds, walshCoords]; right; right; left; omega
    | archUp _ =>
      simp only [edgeEnds, walshCoords]
      have h1 := @tree_x_pos k d.val j; have h2 := @tree_x_pos k d.val (j + 1); left; omega
    | archLow _ => simp only [edgeEnds, walshCoords]; right; right; left; omega
    | doub _ =>
      simp only [edgeEnds, walshCoords]
      have h1 := tree_x_lt (Nat.le_of_lt_succ d.isLt) (show j < 2 ^ d.val by omega)
      have h2 := tree_x_lt (Nat.le_of_lt_succ d.isLt) hj
      right; left; omega
  | lHoriz d j hj =>
    have hpos : (0 : ℤ) < 2 ^ (k - d.val) := by positivity
    cases w with
    | upper _ _ => simp only [edgeEnds, walshCoords]; right; right; right; omega
    | lower dw jw =>
      simp only [edgeEnds, walshCoords, Nat.cast_add, Nat.cast_one] at *
      by_cases hdw : dw.val = d.val
      · have hde : dw = d := Fin.ext hdw; subst hde
        have hj1 : jw.val ≠ j := fun h => hw1 (by congr 1; exact Fin.ext h)
        have hj2 : jw.val ≠ j + 1 := fun h => hw2 (by congr 1; exact Fin.ext h)
        by_cases hlt : jw.val < j
        · have h1 : (jw.val : ℤ) + 1 ≤ j := by omega
          left; apply lt_min <;> nlinarith
        · have h1 : (j : ℤ) + 2 ≤ jw.val := by omega
          right; left; apply max_lt <;> nlinarith
      · by_cases hlt : dw.val < d.val
        · right; right; left; omega
        · right; right; right; omega
    | archUp _ => simp only [edgeEnds, walshCoords]; right; right; right; omega
    | archLow _ =>
      simp only [edgeEnds, walshCoords]
      have h1 := @tree_x_pos k d.val j; have h2 := @tree_x_pos k d.val (j + 1); left; omega
    | doub _ => simp only [edgeEnds, walshCoords]; right; right; right; omega
  | leafVert i =>
    cases w with
    | upper dw jw =>
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one] at *
      by_cases hdw : dw.val = k
      · have hde : dw = Fin.last k := Fin.ext hdw; subst hde
        have hne : jw.val ≠ i.val := fun h => hw1 (by congr 1; exact Fin.ext h)
        simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at *
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> [left; (right; left)] <;> omega
      · right; right; right; omega
    | lower dw jw =>
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one] at *
      by_cases hdw : dw.val = k
      · have hde : dw = Fin.last k := Fin.ext hdw; subst hde
        have hne : jw.val ≠ i.val := fun h => hw2 (by congr 1; exact Fin.ext h)
        simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at *
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> [left; (right; left)] <;> omega
      · right; right; left; omega
    | archUp _ => simp only [edgeEnds, walshCoords, Fin.val_last]; right; right; right; omega
    | archLow _ => simp only [edgeEnds, walshCoords, Fin.val_last]; right; right; left; omega
    | doub _ =>
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
      have hi : (2 * (i.val : ℤ) + 1) < (2 : ℤ) ^ (k + 1) := by
        have := tree_x_lt (k := k) (d := k) (j := i.val) le_rfl i.isLt
        simpa [Nat.sub_self] using this
      right; left; omega
  | archTop d =>
    have hpos : (0 : ℤ) < 2 ^ (k - d.val) := by positivity
    cases w with
    | upper dw jw =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Nat.cast_zero, mul_zero, zero_add, one_mul] at *
      by_cases hdw : dw.val = d.val
      · have hde : dw = d.castSucc := Fin.ext hdw; subst hde
        have hjne : jw.val ≠ 0 := fun h => hw2 (by congr 1; exact Fin.ext h)
        have hj1 : (1 : ℤ) ≤ jw.val := by omega
        simp only [Fin.val_castSucc] at *
        right; left; apply max_lt <;> nlinarith
      · by_cases hlt : dw.val < d.val <;> [right; right]
        · right; right; omega
        · right; left; omega
    | lower _ _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc]; right; right; left; omega
    | archUp dw =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc] at *
      have hne : dw.val ≠ d.val := fun h => hw1 (by congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; right; omega
      · right; right; left; omega
    | archLow _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc]; right; right; left; omega
    | doub _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc]; right; right; left; omega
  | archBot d =>
    have hpos : (0 : ℤ) < 2 ^ (k - d.val) := by positivity
    cases w with
    | upper _ _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc]; right; right; right; omega
    | lower dw jw =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Nat.cast_zero, mul_zero, zero_add, one_mul] at *
      by_cases hdw : dw.val = d.val
      · have hde : dw = d.castSucc := Fin.ext hdw; subst hde
        have hjne : jw.val ≠ 0 := fun h => hw2 (by congr 1; exact Fin.ext h)
        have hj1 : (1 : ℤ) ≤ jw.val := by omega
        simp only [Fin.val_castSucc] at *
        right; left; apply max_lt <;> nlinarith
      · by_cases hlt : dw.val < d.val
        · right; right; left; omega
        · right; right; right; omega
    | archUp _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc]; right; right; right; omega
    | archLow dw =>
      simp only [edgeEnds, walshCoords, Fin.val_castSucc] at *
      have hne : dw.val ≠ d.val := fun h => hw1 (by congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; left; omega
      · right; right; right; omega
    | doub _ => simp only [edgeEnds, walshCoords, Fin.val_castSucc]; right; right; right; omega
  | archVert d =>
    cases w with
    | upper dw jw => simp only [edgeEnds, walshCoords]; have := @tree_x_pos k dw.val jw.val; right; left; omega
    | lower dw jw => simp only [edgeEnds, walshCoords]; have := @tree_x_pos k dw.val jw.val; right; left; omega
    | archUp dw =>
      simp only [edgeEnds, walshCoords] at *
      have hne : dw.val ≠ d.val := fun h => hw1 (by congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> [left; (right; left)] <;> omega
    | archLow dw =>
      simp only [edgeEnds, walshCoords] at *
      have hne : dw.val ≠ d.val := fun h => hw2 (by congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> [left; (right; left)] <;> omega
    | doub _ => simp only [edgeEnds, walshCoords]; have : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := (by positivity); right; left; omega
  | doubStart hk =>
    have hp2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
    have h2sub : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
    cases w with
    | upper dw jw =>
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one] at *
      by_cases hdw : dw.val = k
      · have hde : dw = Fin.last k := Fin.ext hdw; subst hde
        have hne : jw.val ≠ 2 ^ k - 1 := fun h => hw1 (by congr 1; exact Fin.ext h)
        have hjlt : (jw.val : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast jw.isLt
        have hnez : (jw.val : ℤ) ≠ (2 : ℤ) ^ k - 1 := by omega
        simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub] at *
        left; omega
      · right; right; right; omega
    | lower _ _ => simp only [edgeEnds, walshCoords, Fin.val_last]; right; right; left; omega
    | archUp _ => simp only [edgeEnds, walshCoords, Fin.val_last]; right; right; right; omega
    | archLow _ => simp only [edgeEnds, walshCoords, Fin.val_last]; right; right; left; omega
    | doub sw =>
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub] at *
      have hne : sw.val ≠ 0 := fun h => hw2 (by congr 1; exact Fin.ext h)
      right; left; omega
  | doubStep s hs =>
    cases w with
    | upper dw jw =>
      simp only [edgeEnds, walshCoords]
      have hl := tree_x_lt (Nat.le_of_lt_succ dw.isLt) jw.isLt
      left; omega
    | lower _ _ => simp only [edgeEnds, walshCoords]; right; right; left; omega
    | archUp _ => simp only [edgeEnds, walshCoords]; right; right; right; omega
    | archLow _ => simp only [edgeEnds, walshCoords]; right; right; left; omega
    | doub sw =>
      simp only [edgeEnds, walshCoords] at *
      have h1 : sw.val ≠ s := fun h => hw1 (by congr 1; exact Fin.ext h)
      have h2 : sw.val ≠ s + 1 := fun h => hw2 (by congr 1; exact Fin.ext h)
      by_cases hlt : sw.val < s <;> [left; (right; left)] <;> omega

/-! ### Part 2: Modular box-disjointness of all vertex-disjoint edge pairs -/

private def EdgeDisj {k : ℕ} (e1 e2 : WalshEdge k) : Prop :=
  (edgeEnds e1).1 ≠ (edgeEnds e2).1 ∧ (edgeEnds e1).1 ≠ (edgeEnds e2).2 ∧
  (edgeEnds e1).2 ≠ (edgeEnds e2).1 ∧ (edgeEnds e1).2 ≠ (edgeEnds e2).2

private lemma EdgeDisj.symm {k : ℕ} {e1 e2 : WalshEdge k} (h : EdgeDisj e1 e2) : EdgeDisj e2 e1 :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

private def EdgeBoxDisj {k : ℕ} (e1 e2 : WalshEdge k) : Prop :=
  BoxDisj (walshCoords k (edgeEnds e1).1) (walshCoords k (edgeEnds e1).2)
    (walshCoords k (edgeEnds e2).1) (walshCoords k (edgeEnds e2).2)

private lemma EdgeBoxDisj.symm {k : ℕ} {e1 e2 : WalshEdge k} (h : EdgeBoxDisj e1 e2) :
    EdgeBoxDisj e2 e1 := BoxDisj.symm h

-- Small, fast, independent lemmas for each upper-half pair!

private lemma upper_eq_of_val {k : ℕ} {d1 d2 : Fin (k + 1)}
    {j1 : Fin (2 ^ d1.val)} {j2 : Fin (2 ^ d2.val)}
    (hd : d1.val = d2.val) (hj : j1.val = j2.val) :
    WalshEmbNode.upper d1 j1 = WalshEmbNode.upper d2 j2 := by
  have h1 : d1 = d2 := Fin.ext hd; subst h1; congr 1; exact Fin.ext hj

private lemma box_uTree_uTree_adj {k : ℕ} (d1 : Fin k) (j1 : Fin (2 ^ d1.val)) (b1 : Fin 2)
    (d2 : Fin k) (j2 : Fin (2 ^ d2.val)) (b2 : Fin 2)
    (hstep : d2.val = d1.val + 1)
    (hd : EdgeDisj (.uTree d1 j1 b1) (.uTree d2 j2 b2)) :
    EdgeBoxDisj (.uTree d1 j1 b1) (.uTree d2 j2 b2) := by
  unfold EdgeBoxDisj BoxDisj
  have hjne : 2 * j1.val + b1.val ≠ j2.val := fun h =>
    hd.2.2.1 (upper_eq_of_val hstep.symm h)
  have hp1 := two_pow_step d1.isLt
  have hp2 := two_pow_step d2.isLt
  have hpos : (0 : ℤ) < 2 ^ (k - (d2.val + 1)) := by positivity
  have hb1 : (b1.val : ℤ) ≤ 1 := by have := b1.isLt; omega
  have hb2 : (b2.val : ℤ) ≤ 1 := by have := b2.isLt; omega
  have hpow_d1 : (2 : ℤ) ^ (k - d1.val) = 4 * (2 : ℤ) ^ (k - (d2.val + 1)) := by
    rw [hp1, ← hstep, hp2]; ring
  have hpow_d1s : (2 : ℤ) ^ (k - (d1.val + 1)) = 2 * (2 : ℤ) ^ (k - (d2.val + 1)) := by
    rw [← hstep, hp2]
  simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hpow_d1, hpow_d1s, hp2]
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · have hltz : 2 * (j1.val : ℤ) + (b1.val : ℤ) + 1 ≤ j2.val := by omega
    left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · have hgtz : (j2.val : ℤ) + 1 ≤ 2 * (j1.val : ℤ) + (b1.val : ℤ) := by omega
    right; left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma box_uTree_uTree {k : ℕ} (d1 : Fin k) (j1 : Fin (2 ^ d1.val)) (b1 : Fin 2)
    (d2 : Fin k) (j2 : Fin (2 ^ d2.val)) (b2 : Fin 2)
    (hd : EdgeDisj (.uTree d1 j1 b1) (.uTree d2 j2 b2)) :
    EdgeBoxDisj (.uTree d1 j1 b1) (.uTree d2 j2 b2) := by
  by_cases hde : d1.val = d2.val
  · unfold EdgeBoxDisj BoxDisj
    have : d1 = d2 := Fin.ext hde; subst this
    have hjne : j1.val ≠ j2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    have hp := two_pow_step d1.isLt
    have hpos : (0 : ℤ) < 2 ^ (k - (d1.val + 1)) := by positivity
    have hb1 : (b1.val : ℤ) ≤ 1 := by have := b1.isLt; omega
    have hb2 : (b2.val : ℤ) ≤ 1 := by have := b2.isLt; omega
    simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hp]
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have hltz : (j1.val : ℤ) + 1 ≤ j2.val := by exact_mod_cast hlt
      left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · have hgtz : (j2.val : ℤ) + 1 ≤ j1.val := by exact_mod_cast hgt
      right; left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · by_cases h12 : d2.val = d1.val + 1
    · exact box_uTree_uTree_adj d1 j1 b1 d2 j2 b2 h12 hd
    · by_cases h21 : d1.val = d2.val + 1
      · exact (box_uTree_uTree_adj d2 j2 b2 d1 j1 b1 h21 hd.symm).symm
      · unfold EdgeBoxDisj BoxDisj
        rcases lt_or_gt_of_ne hde with hlt | hgt
        · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; omega
        · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; omega

private lemma box_uTree_uHoriz {k : ℕ} (d1 : Fin k) (j1 : Fin (2 ^ d1.val)) (b1 : Fin 2)
    (d2 : Fin (k + 1)) (j2 : ℕ) (hj2 : j2 + 1 < 2 ^ d2.val)
    (hd : EdgeDisj (.uTree d1 j1 b1) (.uHoriz d2 j2 hj2)) :
    EdgeBoxDisj (.uTree d1 j1 b1) (.uHoriz d2 j2 hj2) := by
  unfold EdgeBoxDisj BoxDisj
  have hp := two_pow_step d1.isLt
  have hpos : (0 : ℤ) < 2 ^ (k - (d1.val + 1)) := by positivity
  have hb1 : (b1.val : ℤ) ≤ 1 := by have := b1.isLt; omega
  by_cases h1 : d2.val = d1.val
  · have hde : d2 = d1.castSucc := Fin.ext h1; subst hde
    have ha : j1.val ≠ j2 := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    have hb : j1.val ≠ j2 + 1 := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hp]
    by_cases hlt : j1.val < j2
    · have hltz : (j1.val : ℤ) + 1 ≤ j2 := by exact_mod_cast hlt
      left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · have hgtz : (j2 : ℤ) + 2 ≤ j1.val := by omega
      right; left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · by_cases h2 : d2.val = d1.val + 1
    · have hde : d2 = d1.succ := Fin.ext h2; subst hde
      have ha : 2 * j1.val + b1.val ≠ j2 := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      have hb : 2 * j1.val + b1.val ≠ j2 + 1 := fun h => hd.2.2.2 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hp]
      by_cases hlt : 2 * j1.val + b1.val < j2
      · have hle1 : 4 * (j1.val : ℤ) + 2 < 2 * (j2 : ℤ) + 1 := by omega
        have hle2 : 2 * (2 * (j1.val : ℤ) + (b1.val : ℤ)) + 1 < 2 * (j2 : ℤ) + 1 := by omega
        left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
        refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      · have hgt1 : 2 * ((j2 : ℤ) + 1) + 1 < 4 * (j1.val : ℤ) + 2 := by omega
        have hgt2 : 2 * ((j2 : ℤ) + 1) + 1 < 2 * (2 * (j1.val : ℤ) + (b1.val : ℤ)) + 1 := by omega
        right; left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
        refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · by_cases hlt : d2.val < d1.val
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; omega
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; omega

private lemma box_uTree_archTop {k : ℕ} (d1 : Fin k) (j1 : Fin (2 ^ d1.val)) (b1 : Fin 2)
    (d2 : Fin k) (hd : EdgeDisj (.uTree d1 j1 b1) (.archTop d2)) :
    EdgeBoxDisj (.uTree d1 j1 b1) (.archTop d2) := by
  unfold EdgeBoxDisj BoxDisj
  have hp := two_pow_step d1.isLt
  have hpos : (0 : ℤ) < 2 ^ (k - (d1.val + 1)) := by positivity
  by_cases h1 : d2.val = d1.val
  · have hde : d2 = d1 := Fin.ext h1; subst hde
    have hjne : j1.val ≠ 0 := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    have hj1 : (1 : ℤ) ≤ j1.val := by omega
    right; left
    simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_zero, mul_zero, zero_add, one_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hp, max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · by_cases h2 : d2.val = d1.val + 1
    · have hjne : 2 * j1.val + b1.val ≠ 0 := fun h =>
        hd.2.2.2 (upper_eq_of_val h2.symm h)
      have hj1 : (1 : ℤ) ≤ 2 * (j1.val : ℤ) + (b1.val : ℤ) := by omega
      right; left
      simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Nat.cast_zero, mul_zero, zero_add, one_mul,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [h2, hp, max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · by_cases hlt : d2.val < d1.val
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; omega
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ]; omega

private lemma box_uHoriz_uHoriz {k : ℕ} (d1 : Fin (k + 1)) (j1 : ℕ) (hj1 : j1 + 1 < 2 ^ d1.val)
    (d2 : Fin (k + 1)) (j2 : ℕ) (hj2 : j2 + 1 < 2 ^ d2.val)
    (hd : EdgeDisj (.uHoriz d1 j1 hj1) (.uHoriz d2 j2 hj2)) :
    EdgeBoxDisj (.uHoriz d1 j1 hj1) (.uHoriz d2 j2 hj2) := by
  unfold EdgeBoxDisj BoxDisj
  by_cases hde : d1.val = d2.val
  · have : d1 = d2 := Fin.ext hde; subst this
    have h1 : j1 ≠ j2 := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    have h2 : j1 ≠ j2 + 1 := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    have h3 : j1 + 1 ≠ j2 := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    have hpos : (0 : ℤ) < 2 ^ (k - d1.val) := by positivity
    simp only [edgeEnds, walshCoords, Nat.cast_add, Nat.cast_one]
    by_cases hlt : j1 < j2
    · have : (j1 : ℤ) + 2 ≤ j2 := by omega
      left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · have : (j2 : ℤ) + 2 ≤ j1 := by omega
      right; left; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rcases lt_or_gt_of_ne hde with hlt | hgt
    · right; right; right; simp only [edgeEnds, walshCoords]; omega
    · right; right; left; simp only [edgeEnds, walshCoords]; omega

private lemma box_uHoriz_archTop {k : ℕ} (d1 : Fin (k + 1)) (j1 : ℕ) (hj1 : j1 + 1 < 2 ^ d1.val)
    (d2 : Fin k) (hd : EdgeDisj (.uHoriz d1 j1 hj1) (.archTop d2)) :
    EdgeBoxDisj (.uHoriz d1 j1 hj1) (.archTop d2) := by
  unfold EdgeBoxDisj BoxDisj
  by_cases hde : d1.val = d2.val
  · have hde' : d1 = d2.castSucc := Fin.ext hde; subst hde'
    have hjne : j1 ≠ 0 := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
    have hj1z : (1 : ℤ) ≤ j1 := by omega
    have hpos : (0 : ℤ) < 2 ^ (k - d2.val) := by positivity
    right; left
    simp only [edgeEnds, walshCoords, Fin.val_castSucc, Nat.cast_zero, mul_zero, zero_add, one_mul,
      Nat.cast_add, Nat.cast_one]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rcases lt_or_gt_of_ne hde with hlt | hgt
    · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
    · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega

private lemma box_uTree_leafVert {k : ℕ} (d1 : Fin k) (j1 : Fin (2 ^ d1.val)) (b1 : Fin 2)
    (i2 : Fin (2 ^ k)) (hd : EdgeDisj (.uTree d1 j1 b1) (.leafVert i2)) :
    EdgeBoxDisj (.uTree d1 j1 b1) (.leafVert i2) := by
  unfold EdgeBoxDisj BoxDisj
  by_cases hbot : d1.val + 1 = k
  · have hne : 2 * j1.val + b1.val ≠ i2.val := fun h =>
      hd.2.2.1 (upper_eq_of_val (by simp [hbot]) h)
    simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Fin.val_last, hbot,
      Nat.sub_self, pow_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hpow1 : (2 : ℤ) ^ (k - d1.val) = 2 := by
      have : k - d1.val = 1 := by omega
      rw [this]; norm_num
    rw [hpow1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; have := b1.isLt; omega
    · right; left; have := b1.isLt; omega
  · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega

private lemma box_uTree_doubStart {k : ℕ} (d1 : Fin k) (j1 : Fin (2 ^ d1.val)) (b1 : Fin 2)
    (hk : 0 < k) (hd : EdgeDisj (.uTree d1 j1 b1) (.doubStart hk)) :
    EdgeBoxDisj (.uTree d1 j1 b1) (.doubStart hk) := by
  unfold EdgeBoxDisj BoxDisj
  by_cases hbot : d1.val + 1 = k
  · have hne : 2 * j1.val + b1.val ≠ 2 ^ k - 1 := fun h =>
      hd.2.2.1 (upper_eq_of_val (by simp [hbot]) h)
    have hlt2 : 2 * j1.val + b1.val < 2 ^ k := by
      have h1 : 2 ^ d1.val * 2 = 2 ^ k := by rw [← pow_succ, hbot]
      have := j1.isLt; have := b1.isLt; omega
    have hlt2z : 2 * (j1.val : ℤ) + (b1.val : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hlt2
    have h2sub : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
    have hnez : 2 * (j1.val : ℤ) + (b1.val : ℤ) ≠ (2 : ℤ) ^ k - 1 := by omega
    simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Fin.val_last, hbot,
      Nat.sub_self, pow_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, h2sub]
    have hpow1 : (2 : ℤ) ^ (k - d1.val) = 2 := by
      have : k - d1.val = 1 := by omega
      rw [this]; norm_num
    rw [hpow1]
    have hp2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
    left; have := b1.isLt; omega
  · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega

/-- Vertical reflection of `WalshEmbNode` preserving `x` and negating `y` on non-`doub` nodes. -/
private def mirrorEdge {k : ℕ} : WalshEdge k → WalshEdge k
  | .uTree d j b => .lTree d j b
  | .lTree d j b => .uTree d j b
  | .uHoriz d j hj => .lHoriz d j hj
  | .lHoriz d j hj => .uHoriz d j hj
  | .archTop d => .archBot d
  | .archBot d => .archTop d
  | .leafVert i => .leafVert i
  | .archVert d => .archVert d
  | .doubStart hk => .doubStart hk
  | .doubStep s hs => .doubStep s hs

/-- Vertex involution reflecting upper ↔ lower and archUp ↔ archLow. -/
private def mirrorNode {k : ℕ} : WalshEmbNode k → WalshEmbNode k
  | .upper d j => .lower d j
  | .lower d j => .upper d j
  | .archUp d => .archLow d
  | .archLow d => .archUp d
  | .doub s => .doub s

private lemma mirrorNode_injective {k : ℕ} : Function.Injective (@mirrorNode k) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

private lemma edgeDisj_mirror_pair {k : ℕ} {e1 e2 : WalshEdge k}
    (h1a : (edgeEnds (mirrorEdge e1)).1 = mirrorNode (edgeEnds e1).1)
    (h1b : (edgeEnds (mirrorEdge e1)).2 = mirrorNode (edgeEnds e1).2)
    (h2a : (edgeEnds (mirrorEdge e2)).1 = mirrorNode (edgeEnds e2).1)
    (h2b : (edgeEnds (mirrorEdge e2)).2 = mirrorNode (edgeEnds e2).2)
    (hd : EdgeDisj e1 e2) : EdgeDisj (mirrorEdge e1) (mirrorEdge e2) :=
  ⟨fun h => hd.1 (mirrorNode_injective (h1a.symm.trans (h.trans h2a))),
   fun h => hd.2.1 (mirrorNode_injective (h1a.symm.trans (h.trans h2b))),
   fun h => hd.2.2.1 (mirrorNode_injective (h1b.symm.trans (h.trans h2a))),
   fun h => hd.2.2.2 (mirrorNode_injective (h1b.symm.trans (h.trans h2b)))⟩

private lemma edgeDisj_mirror_leaf {k : ℕ} {e1 : WalshEdge k} {i : Fin (2 ^ k)}
    (h1a : (edgeEnds (mirrorEdge e1)).1 = mirrorNode (edgeEnds e1).1)
    (h1b : (edgeEnds (mirrorEdge e1)).2 = mirrorNode (edgeEnds e1).2)
    (hd : EdgeDisj e1 (.leafVert i)) : EdgeDisj (mirrorEdge e1) (.leafVert i) :=
  ⟨fun h => hd.2.1 (mirrorNode_injective (h1a.symm.trans h)),
   fun h => hd.1 (mirrorNode_injective (h1a.symm.trans h)),
   fun h => hd.2.2.2 (mirrorNode_injective (h1b.symm.trans h)),
   fun h => hd.2.2.1 (mirrorNode_injective (h1b.symm.trans h))⟩

private lemma box_lower_mirror {k : ℕ} (e1 e2 : WalshEdge k)
    (he1 : ∀ p, p = walshCoords k (edgeEnds (mirrorEdge e1)).1 →
      walshCoords k (edgeEnds e1).1 = (p.1, -p.2))
    (he1' : ∀ p, p = walshCoords k (edgeEnds (mirrorEdge e1)).2 →
      walshCoords k (edgeEnds e1).2 = (p.1, -p.2))
    (he2 : ∀ p, p = walshCoords k (edgeEnds (mirrorEdge e2)).1 →
      walshCoords k (edgeEnds e2).1 = (p.1, -p.2))
    (he2' : ∀ p, p = walshCoords k (edgeEnds (mirrorEdge e2)).2 →
      walshCoords k (edgeEnds e2).2 = (p.1, -p.2))
    (hm : EdgeBoxDisj (mirrorEdge e1) (mirrorEdge e2)) :
    EdgeBoxDisj e1 e2 := by
  unfold EdgeBoxDisj at hm ⊢
  rw [he1 _ rfl, he1' _ rfl, he2 _ rfl, he2' _ rfl]
  exact hm.reflectY

/-- Master edge-disjointness theorem: EVERY two vertex-disjoint edges of `walshMacroGraph k`
have strictly disjoint axis-aligned bounding boxes! -/
private lemma walsh_edges_boxDisj (k : ℕ) (e1 e2 : WalshEdge k) (hd : EdgeDisj e1 e2) :
    EdgeBoxDisj e1 e2 := by
  have upper_lower : ∀ (a b c d : ℤ × ℤ), 1 ≤ a.2 → 1 ≤ b.2 → c.2 ≤ -1 → d.2 ≤ -1 → BoxDisj a b c d :=
    fun _ _ _ _ _ _ _ _ => Or.inr (Or.inr (Or.inr (by omega)))
  have pos_neg_x : ∀ (a b c d : ℤ × ℤ), 0 < a.1 → 0 < b.1 → c.1 < 0 → d.1 < 0 → BoxDisj a b c d :=
    fun _ _ _ _ _ _ _ _ => Or.inr (Or.inl (by omega))
  have left_doub_x : ∀ (a b c d : ℤ × ℤ),
      a.1 < 2 ^ (k + 1) → b.1 < 2 ^ (k + 1) → 2 ^ (k + 1) ≤ c.1 → 2 ^ (k + 1) ≤ d.1 → BoxDisj a b c d :=
    fun _ _ _ _ _ _ _ _ => Or.inl (by omega)
  have h2sub : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
  have hp2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
  have hp2pos : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
  have hpkpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  cases e1 with
  | uTree d1 j1 b1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact box_uTree_uTree d1 j1 b1 d2 j2 b2 hd
    | lTree d2 j2 b2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | uHoriz d2 j2 hj2 => exact box_uTree_uHoriz d1 j1 b1 d2 j2 hj2 hd
    | lHoriz d2 j2 hj2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | leafVert i2 => exact box_uTree_leafVert d1 j1 b1 i2 hd
    | archTop d2 => exact box_uTree_archTop d1 j1 b1 d2 hd
    | archBot d2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | archVert d2 =>
      exact pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])
    | doubStart hk => exact box_uTree_doubStart d1 j1 b1 hk hd
    | doubStep s2 hs2 =>
      exact left_doub_x _ _ _ _ (tree_x_lt (Nat.le_of_lt d1.isLt) j1.isLt)
        (tree_x_lt (Nat.succ_le_of_lt d1.isLt) (Fin.isLt _))
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega)
  | lTree d1 j1 b1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lTree d2 j2 b2 =>
      exact box_lower_mirror _ _ (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uTree_uTree d1 j1 b1 d2 j2 b2 (edgeDisj_mirror_pair rfl rfl rfl rfl hd))
    | uHoriz d2 j2 hj2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lHoriz d2 j2 hj2 =>
      exact box_lower_mirror _ _ (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uTree_uHoriz d1 j1 b1 d2 j2 hj2 (edgeDisj_mirror_pair rfl rfl rfl rfl hd))
    | leafVert i2 =>
      have hm := box_uTree_leafVert d1 j1 b1 i2 (edgeDisj_mirror_leaf rfl rfl hd)
      unfold EdgeBoxDisj at hm ⊢
      have hr := hm.reflectY
      dsimp only [edgeEnds, walshCoords] at hr ⊢
      simp only [neg_neg] at hr
      have hsw : ∀ (a b c d : ℤ × ℤ), BoxDisj a b c d → BoxDisj a b d c := by
        intro a b c d h; unfold BoxDisj at h ⊢; rwa [min_comm c.1 d.1, max_comm c.1 d.1, min_comm c.2 d.2, max_comm c.2 d.2] at h
      exact hsw _ _ _ _ hr
    | archTop d2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | archBot d2 =>
      exact box_lower_mirror _ _ (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uTree_archTop d1 j1 b1 d2 (edgeDisj_mirror_pair rfl rfl rfl rfl hd))
    | archVert d2 =>
      exact pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])
    | doubStart hk => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | doubStep s2 hs2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
  | uHoriz d1 j1 hj1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact (box_uTree_uHoriz d2 j2 b2 d1 j1 hj1 hd.symm).symm
    | lTree d2 j2 b2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | uHoriz d2 j2 hj2 => exact box_uHoriz_uHoriz d1 j1 hj1 d2 j2 hj2 hd
    | lHoriz d2 j2 hj2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | leafVert i2 =>
      unfold EdgeBoxDisj BoxDisj
      by_cases hbot : d1.val = k
      · have hde : d1 = Fin.last k := Fin.ext hbot; subst hde
        have h1 : j1 ≠ i2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
        have h2 : j1 + 1 ≠ i2.val := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
        simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        by_cases hlt : j1 + 1 < i2.val <;> [left; (right; left)] <;> omega
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_last]; omega
    | archTop d2 => exact box_uHoriz_archTop d1 j1 hj1 d2 hd
    | archBot d2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | archVert d2 =>
      exact pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])
    | doubStart hk =>
      unfold EdgeBoxDisj BoxDisj
      by_cases hbot : d1.val = k
      · have hde : d1 = Fin.last k := Fin.ext hbot; subst hde
        have hne : j1 + 1 ≠ 2 ^ k - 1 := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
        have hjlt : (j1 : ℤ) + 1 < (2 : ℤ) ^ k := by exact_mod_cast hj1
        have hnez : (j1 : ℤ) + 1 ≠ (2 : ℤ) ^ k - 1 := by omega
        simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub]
        left; omega
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_last]; omega
    | doubStep s2 hs2 =>
      exact left_doub_x _ _ _ _ (tree_x_lt (Nat.le_of_lt_succ d1.isLt) (by omega))
        (tree_x_lt (Nat.le_of_lt_succ d1.isLt) hj1)
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega)
  | lHoriz d1 j1 hj1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lTree d2 j2 b2 =>
      exact (box_lower_mirror (.lTree d2 j2 b2) (.lHoriz d1 j1 hj1)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uTree_uHoriz d2 j2 b2 d1 j1 hj1 (edgeDisj_mirror_pair rfl rfl rfl rfl hd.symm))).symm
    | uHoriz d2 j2 hj2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lHoriz d2 j2 hj2 =>
      exact box_lower_mirror _ _ (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uHoriz_uHoriz d1 j1 hj1 d2 j2 hj2 (edgeDisj_mirror_pair rfl rfl rfl rfl hd))
    | leafVert i2 =>
      unfold EdgeBoxDisj BoxDisj
      by_cases hbot : d1.val = k
      · have hde : d1 = Fin.last k := Fin.ext hbot; subst hde
        have h1 : j1 ≠ i2.val := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
        have h2 : j1 + 1 ≠ i2.val := fun h => hd.2.2.2 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
        simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        by_cases hlt : j1 + 1 < i2.val <;> [left; (right; left)] <;> omega
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_last]; omega
    | archTop d2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | archBot d2 =>
      exact box_lower_mirror _ _ (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uHoriz_archTop d1 j1 hj1 d2 (edgeDisj_mirror_pair rfl rfl rfl rfl hd))
    | archVert d2 =>
      exact pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])
    | doubStart hk => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | doubStep s2 hs2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
  | leafVert i1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact (box_uTree_leafVert d2 j2 b2 i1 hd.symm).symm
    | lTree d2 j2 b2 =>
      have hm := box_uTree_leafVert d2 j2 b2 i1 (edgeDisj_mirror_leaf rfl rfl hd.symm)
      unfold EdgeBoxDisj at hm ⊢
      have hr := hm.reflectY
      dsimp only [edgeEnds, walshCoords] at hr ⊢
      simp only [neg_neg] at hr
      have hsw : ∀ (a b c d : ℤ × ℤ), BoxDisj a b c d → BoxDisj a b d c := by
        intro a b c d h; unfold BoxDisj at h ⊢; rwa [min_comm c.1 d.1, max_comm c.1 d.1, min_comm c.2 d.2, max_comm c.2 d.2] at h
      exact (hsw _ _ _ _ hr).symm
    | uHoriz d2 j2 hj2 =>
      unfold EdgeBoxDisj BoxDisj
      by_cases hbot : d2.val = k
      · have hde : d2 = Fin.last k := Fin.ext hbot; subst hde
        have h1 : j2 ≠ i1.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h.symm)
        have h2 : j2 + 1 ≠ i1.val := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h.symm)
        simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        by_cases hlt : j2 + 1 < i1.val <;> [(right; left); left] <;> omega
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_last]; omega
    | lHoriz d2 j2 hj2 =>
      unfold EdgeBoxDisj BoxDisj
      by_cases hbot : d2.val = k
      · have hde : d2 = Fin.last k := Fin.ext hbot; subst hde
        have h1 : j2 ≠ i1.val := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h.symm)
        have h2 : j2 + 1 ≠ i1.val := fun h => hd.2.2.2 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h.symm)
        simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        by_cases hlt : j2 + 1 < i1.val <;> [(right; left); left] <;> omega
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_last]; omega
    | leafVert i2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : i1.val ≠ i2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> [left; (right; left)] <;> omega
    | archTop d2 => right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | archBot d2 => right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | archVert d2 =>
      exact pos_neg_x _ _ _ _ (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one])
        (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one])
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])
    | doubStart hk =>
      unfold EdgeBoxDisj BoxDisj
      have hne : i1.val ≠ 2 ^ k - 1 := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      have hilt : (i1.val : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast i1.isLt
      have hnez : (i1.val : ℤ) ≠ (2 : ℤ) ^ k - 1 := by omega
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub]
      left; omega
    | doubStep s2 hs2 =>
      have hilt : (i1.val : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast i1.isLt
      exact left_doub_x _ _ _ _ (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one]; omega)
        (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one]; omega)
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega)
  | archTop d1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact (box_uTree_archTop d2 j2 b2 d1 hd.symm).symm
    | lTree d2 j2 b2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | uHoriz d2 j2 hj2 => exact (box_uHoriz_archTop d2 j2 hj2 d1 hd.symm).symm
    | lHoriz d2 j2 hj2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | leafVert i2 => right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | archTop d2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : d1.val ≠ d2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
    | archBot d2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | archVert d2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : d1.val ≠ d2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
      · right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]
        have : (0 : ℤ) < (2 : ℤ) ^ (k - d1.val) := by positivity
        omega
    | doubStart hk => right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | doubStep s2 hs2 => right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
  | archBot d1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lTree d2 j2 b2 =>
      exact (box_lower_mirror (.lTree d2 j2 b2) (.archBot d1)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uTree_archTop d2 j2 b2 d1 (edgeDisj_mirror_pair rfl rfl rfl rfl hd.symm))).symm
    | uHoriz d2 j2 hj2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lHoriz d2 j2 hj2 =>
      exact (box_lower_mirror (.lHoriz d2 j2 hj2) (.archBot d1)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
        (box_uHoriz_archTop d2 j2 hj2 d1 (edgeDisj_mirror_pair rfl rfl rfl rfl hd.symm))).symm
    | leafVert i2 => right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | archTop d2 => exact (upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)).symm
    | archBot d2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : d1.val ≠ d2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
    | archVert d2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : d1.val ≠ d2.val := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
      · right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]
        have : (0 : ℤ) < (2 : ℤ) ^ (k - d1.val) := by positivity
        omega
    | doubStart hk => right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | doubStep s2 hs2 => right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
  | archVert d1 =>
    cases e2 with
    | uTree d2 j2 b2 => exact (pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])).symm
    | lTree d2 j2 b2 => exact (pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])).symm
    | uHoriz d2 j2 hj2 => exact (pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])).symm
    | lHoriz d2 j2 hj2 => exact (pos_neg_x _ _ _ _ tree_x_pos tree_x_pos (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])).symm
    | leafVert i2 =>
      exact (pos_neg_x _ _ _ _ (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one])
        (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one])
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])).symm
    | archTop d2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : d1.val ≠ d2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]
        have : (0 : ℤ) < (2 : ℤ) ^ (k - d2.val) := by positivity
        omega
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
    | archBot d2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : d1.val ≠ d2.val := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]
        have : (0 : ℤ) < (2 : ℤ) ^ (k - d2.val) := by positivity
        omega
      · right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
    | archVert d2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : d1.val ≠ d2.val := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      simp only [edgeEnds, walshCoords]
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> [left; (right; left)] <;> omega
    | doubStart hk =>
      exact (pos_neg_x _ _ _ _ (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one, h2sub]; omega)
        (by simp [edgeEnds, walshCoords])
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])).symm
    | doubStep s2 hs2 =>
      exact (pos_neg_x _ _ _ _ (by simp [edgeEnds, walshCoords]; omega)
        (by simp [edgeEnds, walshCoords]; omega)
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])).symm
  | doubStart hk =>
    cases e2 with
    | uTree d2 j2 b2 => exact (box_uTree_doubStart d2 j2 b2 hk hd.symm).symm
    | lTree d2 j2 b2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | uHoriz d2 j2 hj2 =>
      unfold EdgeBoxDisj BoxDisj
      by_cases hbot : d2.val = k
      · have hde : d2 = Fin.last k := Fin.ext hbot; subst hde
        have hne : j2 + 1 ≠ 2 ^ k - 1 := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h.symm)
        have hjlt : (j2 : ℤ) + 1 < (2 : ℤ) ^ k := by exact_mod_cast hj2
        have hnez : (j2 : ℤ) + 1 ≠ (2 : ℤ) ^ k - 1 := by omega
        simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub]
        right; left; omega
      · right; right; left; simp only [edgeEnds, walshCoords, Fin.val_last]; omega
    | lHoriz d2 j2 hj2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | leafVert i2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : i2.val ≠ 2 ^ k - 1 := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h.symm)
      have hilt : (i2.val : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast i2.isLt
      have hnez : (i2.val : ℤ) ≠ (2 : ℤ) ^ k - 1 := by omega
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub]
      right; left; omega
    | archTop d2 => right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | archBot d2 => right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc, Fin.val_last]; omega
    | archVert d2 =>
      exact pos_neg_x _ _ _ _ (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one, h2sub]; omega)
        (by simp [edgeEnds, walshCoords])
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])
    | doubStart hk2 => exact False.elim (hd.1 rfl)
    | doubStep s2 hs2 =>
      unfold EdgeBoxDisj BoxDisj
      have hne : s2 ≠ 0 := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h.symm)
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub]
      left; omega
  | doubStep s1 hs1 =>
    cases e2 with
    | uTree d2 j2 b2 =>
      exact (left_doub_x _ _ _ _ (tree_x_lt (Nat.le_of_lt d2.isLt) j2.isLt)
        (tree_x_lt (Nat.succ_le_of_lt d2.isLt) (Fin.isLt _))
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lTree d2 j2 b2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | uHoriz d2 j2 hj2 =>
      exact (left_doub_x _ _ _ _ (tree_x_lt (Nat.le_of_lt_succ d2.isLt) (by omega))
        (tree_x_lt (Nat.le_of_lt_succ d2.isLt) hj2)
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega)).symm
    | lHoriz d2 j2 hj2 => exact upper_lower _ _ _ _ (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega) (by simp [edgeEnds, walshCoords]; omega)
    | leafVert i2 =>
      have hilt : (i2.val : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast i2.isLt
      exact (left_doub_x _ _ _ _ (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one]; omega)
        (by simp [edgeEnds, walshCoords, Fin.val_last, pow_zero, mul_one]; omega)
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords]; omega)).symm
    | archTop d2 => right; right; left; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
    | archBot d2 => right; right; right; simp only [edgeEnds, walshCoords, Fin.val_castSucc]; omega
    | archVert d2 =>
      exact pos_neg_x _ _ _ _ (by simp [edgeEnds, walshCoords]; omega)
        (by simp [edgeEnds, walshCoords]; omega)
        (by simp [edgeEnds, walshCoords]) (by simp [edgeEnds, walshCoords])
    | doubStart hk =>
      unfold EdgeBoxDisj BoxDisj
      have hne : s1 ≠ 0 := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      simp only [edgeEnds, walshCoords, Fin.val_last, Nat.sub_self, pow_zero, mul_one, h2sub]
      right; left; omega
    | doubStep s2 hs2 =>
      unfold EdgeBoxDisj BoxDisj
      have h1 : s1 ≠ s2 := fun h => hd.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      have h2 : s1 ≠ s2 + 1 := fun h => hd.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      have h3 : s1 + 1 ≠ s2 := fun h => hd.2.2.1 (by dsimp [edgeEnds]; congr 1; exact Fin.ext h)
      simp only [edgeEnds, walshCoords]
      by_cases hlt : s1 < s2 <;> [left; (right; left)] <;> omega

/-- **Infinite-family straight-line planarity of the structured Walsh macro-incidence graph**
(`Proposition~\ref{walsh-planar}(b)`): for EVERY `k : ℕ`, `walshMacroGraph k` admits a genuine
injective straight-line planar embedding in `ℝ²` (`walshCoords k`)! -/
theorem walshMacroGraph_isPlanar (k : ℕ) :
    PlanarEmbed.IsPlanar (walshMacroGraph k) := by
  refine ⟨fun v => PlanarEmbed.intToReal (walshCoords k v), ?_, ?_, ?_⟩
  · exact PlanarEmbed.intToReal_injective.comp (walshCoords_injective k)
  · intro u v w ⟨e, he⟩ hwu hwv
    rcases he with he | he
    · have h1 : (edgeEnds e).1 = u := congrArg Prod.fst he
      have h2 : (edgeEnds e).2 = v := congrArg Prod.snd he
      subst u; subst v
      exact walsh_point_not_on_edge k e w hwu hwv
    · have h1 : (edgeEnds e).1 = v := congrArg Prod.fst he
      have h2 : (edgeEnds e).2 = u := congrArg Prod.snd he
      subst v; subst u
      rw [PlanarEmbed.closedSeg_symm]
      exact walsh_point_not_on_edge k e w hwv hwu
  · intro u v x y ⟨e1, he1⟩ ⟨e2, he2⟩ hux huy hvx hvy
    rcases he1 with he1 | he1 <;> rcases he2 with he2 | he2
    · have a1 : (edgeEnds e1).1 = u := congrArg Prod.fst he1
      have b1 : (edgeEnds e1).2 = v := congrArg Prod.snd he1
      have a2 : (edgeEnds e2).1 = x := congrArg Prod.fst he2
      have b2 : (edgeEnds e2).2 = y := congrArg Prod.snd he2
      subst u; subst v; subst x; subst y
      exact (walsh_edges_boxDisj k e1 e2 ⟨hux, huy, hvx, hvy⟩).toDisjoint
    · have a1 : (edgeEnds e1).1 = u := congrArg Prod.fst he1
      have b1 : (edgeEnds e1).2 = v := congrArg Prod.snd he1
      have a2 : (edgeEnds e2).1 = y := congrArg Prod.fst he2
      have b2 : (edgeEnds e2).2 = x := congrArg Prod.snd he2
      subst u; subst v; subst y; subst x
      rw [PlanarEmbed.closedSeg_symm (PlanarEmbed.intToReal (walshCoords k (edgeEnds e2).2))]
      exact (walsh_edges_boxDisj k e1 e2 ⟨huy, hux, hvy, hvx⟩).toDisjoint
    · have a1 : (edgeEnds e1).1 = v := congrArg Prod.fst he1
      have b1 : (edgeEnds e1).2 = u := congrArg Prod.snd he1
      have a2 : (edgeEnds e2).1 = x := congrArg Prod.fst he2
      have b2 : (edgeEnds e2).2 = y := congrArg Prod.snd he2
      subst v; subst u; subst x; subst y
      rw [PlanarEmbed.closedSeg_symm (PlanarEmbed.intToReal (walshCoords k (edgeEnds e1).2))]
      exact (walsh_edges_boxDisj k e1 e2 ⟨hvx, hvy, hux, huy⟩).toDisjoint
    · have a1 : (edgeEnds e1).1 = v := congrArg Prod.fst he1
      have b1 : (edgeEnds e1).2 = u := congrArg Prod.snd he1
      have a2 : (edgeEnds e2).1 = y := congrArg Prod.fst he2
      have b2 : (edgeEnds e2).2 = x := congrArg Prod.snd he2
      subst v; subst u; subst y; subst x
      rw [PlanarEmbed.closedSeg_symm (PlanarEmbed.intToReal (walshCoords k (edgeEnds e1).2)),
          PlanarEmbed.closedSeg_symm (PlanarEmbed.intToReal (walshCoords k (edgeEnds e2).2))]
      exact (walsh_edges_boxDisj k e1 e2 ⟨hvy, hvx, huy, hux⟩).toDisjoint

end WalshPlanar

end FracDenom
