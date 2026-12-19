/-
A uniform rise theorem with an explicit dependence on girth.
The degree bound depends on the numerator alone.
-/
import FracDenom.GirthOrder

open SimpleGraph
namespace FracDenom.Girth
open Rings

variable {p k g L m n N : ℕ}

def threshold (p k : ℕ) := (4*(15000000000*(p*k)))^2

theorem resized (hm : N ≤ 2*m*n) (hn : 0 < n) (hN : 4*n^2 ≤ N) :
    2*n ≤ m ∧ (N:ℝ)*Real.log N ≤ 4*n*(m*Real.log m) := by
  have h₁ : 2*n ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*n by positivity)
    convert hN.trans hm using 1 <;> ring
  have h₂ : N ≤ m^2 := by
    rw [pow_two]
    exact hm.trans (by rw [mul_comm 2 m,mul_assoc]; exact Nat.mul_le_mul_left m h₁)
  have h₃ : Real.log N ≤ 2*Real.log m := by
    have hpos : 0 < N := (show 0 < 4*n^2 by positivity).trans_le hN
    have hl := Real.log_le_log (show (0:ℝ) < N by positivity)
      (show (N:ℝ) ≤ (m:ℝ)^2 by exact_mod_cast h₂)
    simpa [Real.log_pow] using hl
  have h₄ : (N:ℝ) ≤ 2*m*n := by exact_mod_cast hm
  have h₅ : 1 ≤ m := by omega
  have h₆ : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast h₅)
  exact ⟨h₁,(mul_le_mul h₄ h₃ (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N from le_trans (by positivity : 0 < 4*n^2) hN)))
      (by positivity)).trans_eq (by ring)⟩

def RiseFamily (p k g L N : ℕ) :=
  ∀ u v, 0 < v → u ≤ v → Nat.Coprime u v → v ≤ L →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ G.Connected ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      DegLE (G ⊔ edge x y) (2*allowance p+1) ∧ g ≤ (G ⊔ edge x y).egirth ∧
      Band p k u v L G x y ∧ fracChromaticNumber G = (p:ℝ)/k ∧
      (0 < u → Rise p k L (fracChromaticNumber (G ⊔ edge x y))) ∧
      (0 < u → ∀ c : ℤ, ∀ d : ℕ, 0 < d →
        fracChromaticNumber (G ⊔ edge x y) = c/d → L ≤ d)

theorem high_girth (h : Ratio p k)
    (hN : 2*(p*layers p g)*layers p g ≤ N)
    (ht : 2*threshold p k*layers p g ≤ N) :
    ∃ L : ℕ, 1 ≤ L ∧
      (N:ℝ)*Real.log N / (480000000000*(p:ℝ)*k*layers p g) ≤ Real.log L ∧
      RiseFamily p k g L N := by
  have hn := layers_pos p g
  have hp := h.den.trans h.lt
  have hk := h.den
  obtain ⟨m,t,he,hm,_⟩ := split_size hp hn hN
  have hm' : threshold p k ≤ m := by
    have hh := Nat.le_of_mul_le_mul_right (ht.trans hm) hn
    omega
  have h₁ : 4*(layers p g)^2 ≤ N := by
    have := h.three
    apply le_trans _ hN
    rw [← mul_assoc,pow_two,← mul_assoc]
    gcongr
    omega
  obtain ⟨L,hL,-,hl,hs,hf⟩ := rational_rise h m hm'
  refine ⟨L,by omega,?_,?_⟩
  · have h₂ := (resized hm hn h₁).2
    have h₃ := (div_le_iff₀ (by positivity)).mp hs
    rw [div_le_iff₀ (by positivity)]
    refine h₂.trans ?_
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 4*layers p g)).trans_eq
      (by ring)
  intro u v hv hu hr hvl
  obtain ⟨V,i,j,H,a,b,hv',e,_⟩ := hf u v hv hu hr hvl
  obtain ⟨U,i',j',T,c,d,ht',r⟩ := spacer h g
  have hb := (build h e hv g).chain r t
  rw [hv',ht',← he] at hb
  obtain ⟨W,iw,jw,G,x,y,z,hw,f⟩ := hb
  have hveto (h' : 0 < u) := f.veto hk hv h' (by omega) f.distinct
  exact ⟨_,iw,jw,G,x,y,hw,f.connected,f.distinct,f.apart,f.degree.add_edge _ _,f.wide,
    f.toBand,f.chi hk hv,hveto,fun hu _ _ => (hveto hu).denominator hk (by omega)⟩

end FracDenom.Girth
