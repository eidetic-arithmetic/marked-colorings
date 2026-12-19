/-
The price rises by a controlled amount. The lower estimate
uses only the inside palette and two opposite orders.
-/
import FracDenom.SpokePrice

open SimpleGraph
namespace FracDenom.Spokes

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m b k d x y h Δ : ℕ} {i j : V}

theorem inequality (hf : HasFold G (x-y) (2*k)) :
    fracChromaticNumber G * ((x:ℝ)-y) ≤ 2*k := by
  by_cases he : y < x
  · have hb := (le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt he : 0 < ((x-y:ℕ):ℝ))).mp (hf.ratio (by omega))
    rw [Nat.cast_sub he.le,Nat.cast_mul,Nat.cast_ofNat] at hb
    exact hb
  have hp : 0 ≤ fracChromaticNumber G := Theta.nonneg G
  have h : (x:ℝ) ≤ y := by exact_mod_cast (not_lt.mp he)
  exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr h)).trans (by positivity)

theorem width_pos (hm : 0 < m) (hΔ : 2 ≤ Δ) (b : ℕ) :
    0 < (2*(m:ℝ)+b)*Δ-2*m := by
  have h : (2:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(m:ℝ)+b by positivity)
  linarith [show (0:ℝ) < m by positivity,show (0:ℝ) ≤ b by positivity]

variable [Fintype G.edgeSet]

theorem below (hm : 0 < m) (hd : DegLE G Δ) (hΔ : 2 ≤ Δ) (e : G.Adj i j)
    (hp : 0 < fracChromaticNumber G) :
    2+(Δ*fracChromaticNumber G-2)/(fracChromaticNumber G*((2*(m:ℝ)+b)*Δ-2*m)) ≤
      fracChromaticNumber (graph G m b) := by
  obtain ⟨k,hk,⟨n,hf,he⟩,_⟩ := small_tight_fold (graph G m b)
  obtain ⟨d,rfl,hu,Ω,f,t,A,B,hB⟩ := fitted hm e hf
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hu
  have hg := inequality (recover hd hΔ hB hs.symm)
  have hv := width_pos hm hΔ b
  have hs' : (2*(m:ℝ)+b)*d = k+s := by exact_mod_cast hs
  have hx := congrArg (fun z : ℝ => z*Δ*fracChromaticNumber G) hs'
  push_cast at he hg
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < k)
  rw [← he,add_mul,div_mul_eq_mul_div,add_le_add_iff_left,div_le_iff₀ (by positivity)]
  linarith

theorem gap (hm : 0 < m) (hb : 0 < b) (hd : DegLE G Δ) (hΔ : 2 ≤ Δ) (e : G.Adj i j)
    (hr : source m b ≤ fracChromaticNumber G) :
    2*m*(fracChromaticNumber G-source m b) /
        ((2*(m:ℝ)+b)*fracChromaticNumber G*((2*(m:ℝ)+b)*Δ-2*m)) ≤
      fracChromaticNumber (graph G m b) - base m b ∧
    fracChromaticNumber (graph G m b) - base m b ≤
      2*m*(fracChromaticNumber G-source m b)/((2*(m:ℝ)+b)*b*fracChromaticNumber G) := by
  have hp : 0 < fracChromaticNumber G := lt_of_lt_of_le (by unfold source; positivity) hr
  have hv := width_pos hm hΔ b
  constructor
  · refine le_trans (le_of_eq ?_) (sub_le_sub_right (below hm hd hΔ e hp) (base m b))
    unfold base source
    field_simp; ring
  · refine le_trans (sub_le_sub_right (above hm hb hr) (base m b)) (le_of_eq ?_)
    unfold base source
    field_simp; ring

theorem three (hh : 0 < h) : source h h = 3 := by
  unfold source
  field_simp; ring

theorem six (h : ℕ) : base h h = 2+1/(3*(h:ℝ)) := by
  unfold base; ring

theorem transfer (hh : 0 < h) (e : G.Adj i j) (hr : 3 < fracChromaticNumber G) :
    0 < fracChromaticNumber (graph G h h) - base h h ∧
    9*h*(fracChromaticNumber (graph G h h) - base h h) ≤ 2*(fracChromaticNumber G-3) := by
  constructor
  · exact sub_pos.mpr (lt_of_le_of_ne (low hh e) fun he =>
      hr.not_ge (by rw [← three hh]; exact (threshold hh e).mp he.symm))
  have hu := above hh hh (G := G) (by rw [three hh];exact hr.le)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu (base h h)) (by positivity))
  have hp : 0 < fracChromaticNumber G := by linarith
  rw [six]; field_simp; nlinarith [sq_nonneg (fracChromaticNumber G-3)]

end FracDenom.Spokes
