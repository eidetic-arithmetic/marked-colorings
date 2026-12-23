/-
Two size calculations. The graph pinning the reading and the chain
releasing it have separate budgets, so the denominator and the length
of the interval enter additively.
-/
import FracDenom.GridLink
import FracDenom.SliderPad

open SimpleGraph
namespace FracDenom.Rings
open Base3
variable {p k u v L : ℕ} [NeZero p] (h : Ratio p k)

include h

theorem pin_size (hv : 0 < v) (hu : u ≤ v) (hr : u.Coprime v) (L : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x a : V),
      Charges p k u v G x a ∧ G.Connected ∧ DegLE G (15*p) ∧ x ≠ a ∧ Covered p k G ∧
      (Fintype.card V : ℝ) ≤ 570000000*p*(forcingSize v+forcingSize L) := by
  obtain ⟨j,c,d,e⟩ := find_cell h.den hv hu
  obtain ⟨U,i,r,F,x,y,z,hU⟩ := Direct.range_forcing c d (max d L) e.positive e.small
  obtain ⟨hq,hc,hd⟩ := pin h hv hr e z (le_max_left ..)
  refine ⟨_,inferInstance,inferInstance,_,_,_,hq,hc,hd,fun he => z.distinct (congrArg Prod.fst he),
    covered_graph p k F,?_⟩
  have hx := forcingSize_mono (Nat.le_of_dvd hv e.divides)
  have hy : forcingSize (max d L) ≤ forcingSize v + forcingSize L := by
    rcases le_total d L with hp|hp
    · rw [max_eq_right hp]; linarith [forcingSize_ge_one v]
    · rw [max_eq_left hp]; linarith [forcingSize_ge_one L]
  have he : (Fintype.card U:ℝ) ≤ 190000000*(forcingSize v + forcingSize L) := by
    linarith [forcingSize_ge_one v,forcingSize_ge_one L]
  rw [order]; push_cast
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) p)]

theorem slide_size (hL : 0 < L) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (b y : W),
      Slider p k L (fun s => k*(s/k+1)) H b y ∧
      (Fintype.card W : ℝ) ≤ 580000000*p*k*forcingSize L := by
  obtain ⟨V,i,j,G,x,a,z,hn⟩ := Direct.range_forcing 1 1 L one_pos le_rfl
  have e := (main_slider h z hL).series (Duplicate.slider h L)
  obtain ⟨W,l,r,H,b,y,hW,hh⟩ := e.chain k h.den
  refine ⟨_,l,r,H,b,y,hh,?_⟩
  have hb : Fintype.card W ≤ k*(3*p*Fintype.card V+p) := by
    have he := Series.order (V := Vertex V p) (Duplicate.start p)
    rw [order,show Fintype.card (Duplicate.Vert p) = p+1 by simp [Duplicate.Vert,ZMod.card]] at he
    apply hW.trans
    exact Nat.mul_le_mul_left k (by omega)
  have hb' : (Fintype.card W:ℝ) ≤ (k:ℝ)*(3*p*Fintype.card V+p) := by exact_mod_cast hb
  have hh' : 3*(Fintype.card V:ℝ)+1 ≤ 580000000*forcingSize L := by
    linarith [forcingSize_mono hL,forcingSize_ge_one L]
  linarith [mul_le_mul_of_nonneg_left hh' (show (0:ℝ) ≤ (p:ℝ)*k by positivity)]

end FracDenom.Rings
