/-
Moving one length parameter keeps the error small independently
of the starting girth. The inverse-price difference is a strict
approximation from below to an integer.
-/
import FracDenom.SpokeInverse

open SimpleGraph
namespace FracDenom.Spokes

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {i j : V} {h t : ℕ}

theorem progress (e : G.Adj i j) (hh : 0 < h) (hc : 3 ≤ fracChromaticNumber G) (t : ℕ) :
    inverse G h + t*fracChromaticNumber G/(fracChromaticNumber G-2) ≤ inverse G (h+t) := by
  obtain ⟨s,hs,⟨n,hf,he⟩,_⟩ := small_tight_fold G
  have hn : 3*s ≤ n := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg s)).trans_eq he.symm)
  have hp := with_spares e hh (Batch.no_spares hf hn) t
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat] at hp
  have hd : (0:ℝ) < n-2*s := by apply sub_pos.mpr;exact_mod_cast (show 2*s < n by omega)
  have hu : (t:ℝ)*fracChromaticNumber G/(fracChromaticNumber G-2) = t*n/(n-2*s) := by
    rw [div_eq_div_iff (by linarith) hd.ne',he]
    ring
  rw [hu,← le_sub_iff_add_le',div_le_iff₀ hd]
  linarith

theorem near_three (e : G.Adj i j) (hh : 0 < h) (hc : 3 ≤ fracChromaticNumber G) :
    (h:ℝ) ≤ inverse G h := by
  have hf := above hh hh (G := G) (by rw [three hh];exact hc)
  have hm := (le_div_iff₀ (show 0 < (h:ℝ)*fracChromaticNumber G from
    mul_pos (by positivity) (by linarith))).mp (sub_le_iff_le_add'.mpr hf)
  rw [inverse,le_div_iff₀ (sub_pos.mpr (positive e hh))]
  apply le_of_mul_le_mul_right _ (show 0 < fracChromaticNumber G by linarith)
  linarith

theorem strict (e : G.Adj i j) (hh : 0 < h) (hc : 3 < fracChromaticNumber G) :
    inverse G h < 3*h := by
  have hb := (transfer hh e hc).1
  rw [six] at hb
  rw [inverse,div_lt_iff₀ (sub_pos.mpr (positive e hh))]
  have : 1/(3*(h:ℝ)) < fracChromaticNumber (graph G h h)-2 := by linarith
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 3*h)).mp this]

theorem difference (e : G.Adj i j) (hh : 0 < h) (ht : 0 < t)
    (hc : 3 < fracChromaticNumber G) :
    0 < 3*t-inverse G (h+t)+inverse G h ∧
    3*t-inverse G (h+t)+inverse G h ≤ 2*t*(fracChromaticNumber G-3)/(fracChromaticNumber G-2) := by
  constructor
  · have hm := monotone_ratio (n := h+t) e hh (by omega)
    rw [Nat.cast_add] at hm
    have hl := mul_lt_mul_of_pos_left (strict e hh hc) (by positivity : (0:ℝ) < t)
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ h)
    linarith
  have hm := progress e hh hc.le t
  have hd : 0 < fracChromaticNumber G-2 := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ hd] at hm
  rw [le_div_iff₀ hd]
  linarith

end FracDenom.Spokes
