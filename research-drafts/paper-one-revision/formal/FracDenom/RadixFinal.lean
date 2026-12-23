/-
The full denominator exponent and a single-edge rise of reciprocal
size at bounded degree and logarithmic girth, at every large order.
-/
import FracDenom.RadixBudget

open Finset SimpleGraph
namespace FracDenom.Radix
open Branch

def girth (N : ℕ) := Nat.log (90898^4) N

theorem growing (N : ℕ) (hN : 12000000^2 ≤ N) :
    ∃ q : ℕ, 0 < q ∧ (N:ℝ)*Real.log N ≤ 24000000*Real.log q ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
        Fintype.card V = N ∧ Fixed G x y 1 q 90899 (girth N) := by
  have ht : 16*3000000^2 ≤ N := hN
  obtain ⟨h,n,he,hn,hc,hu,hb⟩ := select (by decide : 1 ≤ 3000000) ht
  obtain ⟨L⟩ := exists_grid he
  have hg : (cap 6+1)^girth N ≤ Fintype.card (Walsh.Addr h) := by
    rw [half_card]
    have hf : height (cap 6) N = girth N := by
      unfold height girth
      rw [show cap 6+1 = 90898 by decide]
    rw [← hf]
    exact fits _ (by omega) hu
  refine ⟨scale n,scale_pos n,?_,exact_order L hn hg hc⟩
  convert money (by decide : 1 ≤ 3000000) ht hb using 1
  norm_num

theorem logarithmic (N : ℕ) (hN : 12000000^2 ≤ N) :
    ∃ (q : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ G.Connected ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G ⊔ edge x y).Connected ∧ DegLE (G ⊔ edge x y) 90899 ∧
      girth N ≤ (G ⊔ edge x y).egirth ∧
      0 < q ∧ (N:ℝ)*Real.log N ≤ 24000000*Real.log q ∧
      fracChromaticNumber G = 3 ∧ (∀ s, HasFold G s (3*s) ↔ q ∣ s) ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w {x} {y} = 1/(q:ℝ)) ∧
      3 < fracChromaticNumber (G ⊔ edge x y) ∧
      fracChromaticNumber (G ⊔ edge x y) ≤ 3 + 1/(q:ℝ) ∧
      ∀ a : ℤ, ∀ b : ℕ, 0 < b → fracChromaticNumber (G ⊔ edge x y) = a/b → q ≤ b := by
  obtain ⟨q,hq,hl,V,i,j,G,x,y,hv,h⟩ := growing N hN
  refine ⟨q,V,i,j,G,x,y,hv,h.connected,h.distinct,h.missing,
    h.connected.mono le_sup_left,h.degree,h.wide,hq,hl,h.price hq,
    fun _ => h.spectrum (Nat.coprime_one_left _),?_,?_⟩
  · intro f hf
    simpa using h.event hq f hf
  · simpa using h.rise hq one_pos

end FracDenom.Radix
