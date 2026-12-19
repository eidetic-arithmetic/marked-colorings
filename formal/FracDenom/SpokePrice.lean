/-
The base and the upper bound for a general pair of half-lengths.
-/
import FracDenom.SpokeErase
import FracDenom.TwoPrice

open SimpleGraph
namespace FracDenom.Spokes
open Excess
noncomputable section

def source (m b : ℕ) := (2*(m:ℝ)+b)/m
def base (m b : ℕ) := 2+1/(2*(m:ℝ)+b)

variable {V : Type} {G : SimpleGraph V} {i j : V} {k n d m b : ℕ}

theorem fitted (hm : 0 < m) (e : G.Adj i j) (h : HasFold (graph G m b) k n) :
    ∃ d, n = 2*k+d ∧ k ≤ (2*m+b)*d ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω)
        (A : State Ω k) (B : V → State Ω k), Fits G m b d A B := by
  classical
  have hi : 0 < (roads G m b).len (.inl i) := Nat.succ_pos _
  have he := Two.edge_lower ((roads G m b).link hi) h
  obtain ⟨Ω,t,hn,⟨F⟩⟩ := h
  have hf := read hm (hn.trans (Nat.add_sub_of_le he).symm) F
  exact ⟨_,(Nat.add_sub_of_le he).symm,hf.bound e,Ω,t,inferInstance,_,_,hf⟩

theorem base_le (hm : 0 < m) (he : k ≤ (2*m+b)*d) :
    base m b * k ≤ 2*k + (d:ℝ) := by
  have hg : (k:ℝ) ≤ (2*m+(b:ℝ))*d := by exact_mod_cast he
  rw [base,add_mul,one_div,inv_mul_eq_div,add_le_add_iff_left,
    div_le_iff₀ (by positivity)]
  rwa [mul_comm (d:ℝ)]

variable [Fintype V] [DecidableEq V]

theorem input (hm : 0 < m) (h : fracChromaticNumber G ≤ source m b) :
    ∃ d, 0 < d ∧ HasFold G (m*d) ((2*m+b)*d) := by
  obtain ⟨d,hd,⟨n,hf,he⟩,_⟩ := small_tight_fold G
  refine ⟨d,hd,(hf.mul m).pad ?_⟩
  rw [source,le_div_iff₀ (by positivity)] at h
  have ht : (m:ℝ)*n ≤ (2*m+(b:ℝ))*d := by
    rw [he,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  exact_mod_cast ht

variable [Fintype G.edgeSet]

theorem low (hm : 0 < m) (e : G.Adj i j) :
    base m b ≤ fracChromaticNumber (graph G m b) := by
  obtain ⟨k,hk,⟨n,h,he⟩,_⟩ := small_tight_fold (graph G m b)
  obtain ⟨d,rfl,hu,_⟩ := fitted hm e h
  push_cast at he
  exact le_of_mul_le_mul_right ((base_le hm hu).trans_eq he) (by positivity : (0:ℝ) < k)

theorem threshold (hm : 0 < m) (e : G.Adj i j) :
    fracChromaticNumber (graph G m b) = base m b ↔ fracChromaticNumber G ≤ source m b := by
  constructor
  · intro h
    obtain ⟨k,hk,⟨n,hf,he⟩,_⟩ := small_tight_fold (graph G m b)
    obtain ⟨d,rfl,hu,Ω,f,t,A,B,hB⟩ := fitted hm e hf
    rw [h,base,add_mul,one_div,inv_mul_eq_div] at he
    push_cast at he
    have hh : (k:ℝ) = (2*m+(b:ℝ))*d := by
      rw [mul_comm _ (d:ℝ)]
      exact (div_eq_iff (by positivity : (2*(m:ℝ)+b) ≠ 0)).mp (by linarith)
    have ht : k = (2*m+b)*d := by exact_mod_cast hh
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at ht; omega)
    refine ((hB.tight ht).ratio (by positivity)).trans_eq ?_
    rw [hh,source,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : (d:ℝ) ≠ 0)]
  intro h
  obtain ⟨d,hd,hf⟩ := input hm h
  refine le_antisymm (((exact_fold G hm b d).mpr hf).ratio (by positivity) |>.trans_eq ?_)
    (low hm e)
  unfold base
  push_cast
  field_simp

theorem above (hm : 0 < m) (hb : 0 < b) (h : source m b ≤ fracChromaticNumber G) :
    fracChromaticNumber (graph G m b) ≤
      2+(fracChromaticNumber G-2)/(b*fracChromaticNumber G) := by
  obtain ⟨s,hs,⟨n,hf,he⟩,_⟩ := small_tight_fold G
  rw [source,div_le_iff₀ (by positivity)] at h
  have ht : (2*(m:ℝ)+b)*s ≤ m*n := by
    rw [he,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hu : (2*m+b)*s ≤ m*n := by exact_mod_cast ht
  rw [add_mul,mul_assoc] at hu
  have hn : 2*s ≤ n := Nat.le_of_mul_le_mul_left
    (show m*(2*s) ≤ m*n by rw [mul_left_comm];omega) hm
  have hc : b*s ≤ m*(n-2*s) := by rw [Nat.mul_sub,mul_left_comm];omega
  have hp : b*n ≤ b*(n-2*s)+2*(b*s) := by rw [Nat.mul_sub,mul_left_comm];omega
  have hpos : 0 < fracChromaticNumber G := by
    apply pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h) (by positivity)
  refine ((lift hm (hf.mul b) hc hp).ratio (Nat.mul_pos hb (by omega))).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub hn,
    Nat.cast_mul,Nat.cast_ofNat,he]
  field_simp

end
end FracDenom.Spokes
