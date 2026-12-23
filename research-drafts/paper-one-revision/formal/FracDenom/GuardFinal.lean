/-
At every sufficiently large order a graph of logarithmic girth
has a superexponential first tight fold q. One spare symbol pays
for all marked lists through q. Minimum prices are exact forever.
-/
import FracDenom.GuardOrder

open Finset SimpleGraph
namespace FracDenom.Guard
open Branch

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {F : Table} {Q d g s q z : ℕ}

theorem Runs.read (h : Runs G x y F Q d g) (hq : 0 < q)
    (ha : ∃ z, F q z) (hc : ∀ s z, F s z → q*z = s) (s z : ℕ) :
    F s z ↔ q*z = s := by
  refine ⟨hc s z,fun e => ?_⟩
  have hf : Fixed G x y 1 q d g := h.fixed ha fun s z he => by rw [hc s z he,one_mul]
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := (hf.spectrum (s := s) (Nat.coprime_one_left _)).mpr ⟨z,e.symm⟩
  classical
  apply (h.tight ..).mp
  refine ⟨Ω,i,inferInstance,f,hn,fun _ => ?_⟩
  exact Nat.eq_of_mul_eq_mul_left hq ((hf.count hn f).trans ((one_mul _).trans e.symm))

theorem logarithmic (N : ℕ) (hN : 120000000^2 ≤ N) :
    ∃ (q : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ G.Connected ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G ⊔ edge x y).Connected ∧ DegLE (G ⊔ edge x y) 90901 ∧
      girth N ≤ (G ⊔ edge x y).egirth ∧
      0 < q ∧ (N:ℝ)*Real.log N ≤ 240000000*Real.log q ∧
      fracChromaticNumber G = 3 ∧ (∀ s, foldPrice G s = if q ∣ s then 3*s else 3*s+1) ∧
      (∀ s z, pairCount G x y s (3*s) z ↔ q*z = s) ∧
      (∀ f : FracColoring G, f.weight = 3 → eventMass f.w {x} {y} = 1/(q:ℝ)) ∧
      (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (s : ℕ) (A B : Finset Ω), 0 < s → s ≤ q →
        A.card = s → B.card = s → (PairSets G x y s A B ↔ 3*s ≤ Fintype.card Ω ∧
          (Fintype.card Ω = 3*s → q*(A ∩ B).card = s))) ∧
      (∀ s, 0 < s → s ≤ q → foldPrice (G ⊔ edge x y) s = 3*s+1) ∧
      3 < fracChromaticNumber (G ⊔ edge x y) ∧
      fracChromaticNumber (G ⊔ edge x y) ≤ 3 + 1/(q:ℝ) ∧
      ∀ a : ℤ, ∀ b : ℕ, 0 < b → fracChromaticNumber (G ⊔ edge x y) = a/b → q ≤ b := by
  classical
  obtain ⟨q,hq,hl,V,i,j,G,x,y,F,hv,h,ha,hc⟩ := growing N hN
  have hf : Fixed G x y 1 q 90901 (girth N) := h.fixed ha fun s z he => by rw [hc s z he,one_mul]
  refine ⟨q,V,i,j,G,x,y,hv,h.connected,h.distinct,h.missing,
    h.connected.mono le_sup_left,h.degree,h.wide,hq,hl,hf.price hq,?_,
    fun s z => (h.tight s z).trans (h.read hq ha hc s z),?_,?_,?_,?_⟩
  · intro s
    have he : (∃ z, F s z) ↔ q ∣ s := h.valid.symm.trans (hf.spectrum (Nat.coprime_one_left _))
    rw [h.prices hq le_rfl ha]
    simp only [he]
  · intro f he
    simpa using hf.event hq f he
  · intro Ω _ _ s A B hs hu hA hB
    rw [h.named hs hu hA hB,h.read hq ha hc]
  · intro s hs hu
    exact h.one hs hu fun e => by have := hc s 0 e; omega
  · simpa using hf.rise hq one_pos

end FracDenom.Guard
