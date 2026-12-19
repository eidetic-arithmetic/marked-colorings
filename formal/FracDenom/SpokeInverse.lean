/-
At a fixed reference graph, the largest ratio of fold to
excess is concave in the common half-length.
-/
import FracDenom.SpokeBatch

open SimpleGraph
namespace FracDenom.Spokes

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {i j : V} {k d m h t n : ℕ}

noncomputable def inverse (G : SimpleGraph V) [Fintype G.edgeSet] (h : ℕ) :=
  1/(fracChromaticNumber (graph G h h)-2)

theorem positive (e : G.Adj i j) (hh : 0 < h) : 2 < fracChromaticNumber (graph G h h) := by
  apply lt_of_lt_of_le _ (low hh e)
  rw [six];exact lt_add_of_pos_right _ (by positivity)

theorem optimum (e : G.Adj i j) (hh : 0 < h) :
    ∃ k d : ℕ, 0 < d ∧ Batch G k d (h*d) ∧ (k:ℝ) = inverse G h*d := by
  obtain ⟨k,hk,⟨n,hf,hc⟩,_⟩ := small_tight_fold (graph G h h)
  obtain ⟨d,rfl,hu,_⟩ := fitted hh e hf
  have hd : 0 < d := by by_contra! hn;rw [show d = 0 by omega,mul_zero] at hu;omega
  refine ⟨k,d,hd,(Batch.realize hh).mpr hf,?_⟩
  rw [inverse,one_div,inv_mul_eq_div,eq_div_iff (sub_pos.mpr (positive e hh)).ne']
  push_cast at hc;linarith

theorem Batch.limit (hx : Batch G k d (h*d)) (e : G.Adj i j) (hh : 0 < h) :
    (k:ℝ) ≤ inverse G h*d := by
  rw [inverse,one_div,inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr (positive e hh))]
  by_cases hk : k = 0
  · simp [hk]
  have hm := (le_div_iff₀ (by positivity : (0:ℝ) < k)).mp
    (((Batch.realize hh).mp hx).ratio (by omega))
  push_cast at hm;linarith

theorem monotone_ratio (e : G.Adj i j) (hh : 0 < h) (hu : h ≤ n) :
    (h:ℝ)*inverse G n ≤ n*inverse G h := by
  obtain ⟨k,d,hd,x,hx⟩ := optimum e (hh.trans_le hu)
  have hy := (x.mul h).pad (Nat.mul_le_mul_right d hu)
  have hl := hy.limit e hh
  rw [Nat.cast_mul,Nat.cast_mul,hx] at hl
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < d)
  linarith

theorem concave (e : G.Adj i j) (hh : 0 < h) (hn : 0 < n) (hm : h+n = 2*m) :
    inverse G h + inverse G n ≤ 2*inverse G m := by
  obtain ⟨k,d,hd,x,hx⟩ := optimum e hh
  obtain ⟨l,w,hw,y,hy⟩ := optimum e hn
  have hxy := (x.mul w).add (y.mul d)
  rw [show w*(h*d)+d*(n*w) = m*(w*d+d*w) by
    calc
      _ = (h+n)*w*d := by ring
      _ = _ := by rw [hm];ring] at hxy
  have hz := hxy.limit e (by omega)
  push_cast at hz
  rw [hx,hy] at hz
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < d*w)
  linarith

theorem with_spares (e : G.Adj i j) (hh : 0 < h) (x : Batch G k 0 d) (t : ℕ) :
    inverse G h*d+t*k ≤ inverse G (h+t)*d := by
  obtain ⟨l,w,hw,y,hy⟩ := optimum e hh
  have hxy := (y.mul d).add (x.mul (t*w))
  rw [mul_zero,add_zero,show d*(h*w)+t*w*d = (h+t)*(d*w) by ring] at hxy
  have hz := hxy.limit e (by omega)
  push_cast at hz
  rw [hy] at hz
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < w)
  linarith

end FracDenom.Spokes
