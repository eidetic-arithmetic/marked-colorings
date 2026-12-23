/-
A uniform bound at variable girth. A positive rise from a given
odd-cycle value has a lower bound of the same arithmetic origin.
-/
import FracDenom.SweepPlane
import FracDenom.ExcessOpt

open SimpleGraph
namespace FracDenom.Sweep
open PlanarEmbed LPBasis

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {a g p q r b h : ℕ}

def allowance (N g : ℕ) := (2*N-(g+2))/(g-2)
def heightBound (N g : ℕ) := 5*allowance N g+1

omit [DecidableEq V] in
theorem charge (hg : G.Connected) (hp : IsPlanar G) (hl : (g : ℕ∞) ≤ G.egirth)
    (hg' : 2 < g) :
    G.edgeFinset.card + 1 ≤ Fintype.card V + allowance (Fintype.card V) g := by
  obtain ⟨o⟩ := hg.nonempty
  exact budget hp o hl hg'

theorem price (hg : G.Connected) (hp : IsPlanar G) (hl : (g : ℕ∞) ≤ G.egirth)
    (hg' : 2 < g) (hχ : 2 < fracChromaticNumber G) (ht : Two.Loop G a)
    (he : fracChromaticNumber G = (p:ℝ)/q) (hq : 0 < q) (hc : p.Coprime q) :
    2*q < p ∧ p-2*q ≤ rayBound (heightBound (Fintype.card V) g) ∧ q ≤ a*(p-2*q) := by
  obtain ⟨h₁,h₂,h₃⟩ := Excess.denominator hg (charge hg hp hl hg') hχ he hq hc
  exact ⟨h₁,h₂,h₃ _ ht⟩

theorem logarithm (hq : 0 < q) (he : q ≤ a * rayBound h) :
    Real.log q ≤ Real.log a + (h:ℝ)*Real.log h / 2 := by
  have hab := hq.trans_le he
  have ha := Nat.pos_of_mul_pos_right hab
  have hb := Nat.pos_of_mul_pos_left hab
  have hs : (rayBound h)^2 ≤ h^h := by rw [sq]; exact Nat.sqrt_le _
  have hx : Real.log ((rayBound h:ℝ)^2) ≤ Real.log ((h:ℝ)^h) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hs)
  rw [Real.log_pow,Real.log_pow] at hx
  have hl : Real.log q ≤ Real.log ((a:ℝ)*rayBound h) :=
    Real.log_le_log (by positivity) (by exact_mod_cast he)
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  norm_num at hx
  linarith

theorem log_price (hg : G.Connected) (hp : IsPlanar G) (hl : (g : ℕ∞) ≤ G.egirth)
    (hg' : 2 < g) (hχ : 2 < fracChromaticNumber G) (ht : Two.Loop G a)
    (he : fracChromaticNumber G = (p:ℝ)/q) (hq : 0 < q) (hc : p.Coprime q) :
    let H := heightBound (Fintype.card V) g
    Real.log q ≤ Real.log a + (H:ℝ)*Real.log H / 2 := by
  obtain ⟨_,hb,hu⟩ := price hg hp hl hg' hχ ht he hq hc
  exact logarithm hq (hu.trans (Nat.mul_le_mul_left _ hb))

theorem log_event (hg : G.Connected) (hp : IsPlanar G) (hl : (g : ℕ∞) ≤ G.egirth)
    (hg' : 2 < g) (hχ : 2 < fracChromaticNumber G) (ht : Two.Loop G a)
    {E : Finset (Finset V)}
    (he : Two.ConstantEvent G E p q) (hq : 0 < q) (hc : p.Coprime q) :
    let H := heightBound (Fintype.card V) g
    Real.log q ≤ Real.log a + (H:ℝ)*Real.log H / 2 :=
  logarithm hq (Excess.events hg (charge hg hp hl hg') hχ ht he hq hc)

theorem separation (hg : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r)
    (ha : 0 < a) (hi : 2+1/(a:ℝ) < fracChromaticNumber G) :
    1 ≤ (a:ℝ)*(a*rayBound (5*r+1)-1)*(fracChromaticNumber G-(2+1/(a:ℝ))) := by
  have hp : (0:ℝ) < a := by positivity
  have hχ : 2 < fracChromaticNumber G :=
    lt_trans (lt_add_of_pos_right _ (by positivity)) hi
  obtain ⟨k,d,hk,_,hb,_,ht⟩ := Excess.small_optimum hg hr hχ
  push_cast at ht
  have hm := mul_lt_mul_of_pos_right hi (show (0:ℝ) < k by positivity)
  rw [← ht] at hm
  have hd : k < a*d := by
    field_simp at hm
    exact_mod_cast (show (k:ℝ) < a*d by linarith)
  have hu : (k:ℝ)+1 ≤ a*d := by exact_mod_cast hd
  have hh : (k:ℝ)+1 ≤ a*rayBound (5*r+1) := by
    exact hu.trans (by gcongr)
  refine le_trans (b := (a:ℝ)*k*(fracChromaticNumber G-(2+1/(a:ℝ)))) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp.le)
      (sub_nonneg.mpr hi.le))
  rw [mul_sub,show (a:ℝ)*k*(2+1/a) = 2*a*k+k by field_simp]
  linarith [congrArg (fun t : ℝ => a*t) ht]

theorem rise (hg : G.Connected) (hp : IsPlanar G) (hl : (g : ℕ∞) ≤ G.egirth)
    (hg' : 2 < g) (ha : 0 < a) (hi : 2+1/(a:ℝ) < fracChromaticNumber G) :
    let B := rayBound (heightBound (Fintype.card V) g)
    1 ≤ (a:ℝ)*(a*B-1)*(fracChromaticNumber G-(2+1/(a:ℝ))) :=
  separation hg (charge hg hp hl hg') ha hi

end FracDenom.Sweep
