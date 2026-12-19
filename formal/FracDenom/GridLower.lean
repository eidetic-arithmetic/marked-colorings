/-
The necessary budgets already follow by pricing only the two endpoints
of the interval at its final fold. No regularity or degree hypotheses.
-/
import FracDenom.GridVeto
import FracDenom.Corner

open SimpleGraph Finset
namespace FracDenom.Rings
open Base3
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {p k u v L : ℕ}

theorem opposite (hk : 0 < k) (hl : 0 < L) (hx : x ≠ y) (hy : ¬ G.Adj x y)
    (hc : fracChromaticNumber G = (p:ℝ)/k)
    (hm : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → eventMass f.w {x} {y} = (u:ℝ)/v)
    (h₀ : pairCount G x y (k*L) (p*L+1) 0)
    (h₁ : pairCount G x y (k*L) (p*L+1) (k*L)) (hv : 0 < v) :
    ∃ H : SimpleGraph V, Rise p k L (fracChromaticNumber H) := by
  have hf : FreeMarks G x (Direct.single y) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ h => ?_,fun _ _ h => h.ne rfl⟩
    exact h.elim hx.symm (fun a => hy a.symm)
  let c : Unit → Bool := fun _ => decide (u = 0)
  have ho : Occurs G x (Direct.single y) (k*L) (p*L+1) (Corner.counts c (k*L)) := by
    unfold Corner.counts
    by_cases hu : u = 0
    · simpa [pairCount,c,hu] using h₁
    · simpa [pairCount,c,hu] using h₀
  refine ⟨Corner.graph G x (Direct.single y) c,?_,upper hk hl ((Corner.occurs_iff hf ..).mp ho)⟩
  have hre := Corner.le_rate hf c
  rw [hc] at hre
  apply hre.lt_of_ne
  intro he
  obtain ⟨d,n,hd,⟨Ω,i,j,f,hΩ,hh⟩,hn,-⟩ := Corner.tight_block hf c
  have hw : (f.fractional hd).weight = (p:ℝ)/k := by
    rw [Fold.fractional_weight,hΩ,hn,← he,mul_div_cancel_right₀ _ (by positivity)]
  have hm' := hm _ hw
  have hj : f.joint x y = Corner.counts c d () := hh ()
  rw [Fold.fractional_event,hj] at hm'
  by_cases hu : u = 0
  · simp [Corner.counts,c,hu,hd.ne'] at hm'
  · have hp : 0 < (u:ℝ)/v := by positivity
    simp [Corner.counts,c,hu] at hm'
    exact hp.ne hm'

theorem interval_lower (hk : 0 < k) (hl : 0 < L) (hx : x ≠ y) (hy : ¬ G.Adj x y)
    (hc : fracChromaticNumber G = (p:ℝ)/k) (hv : 0 < v) (hr : u.Coprime v)
    (hm : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → eventMass f.w {x} {y} = (u:ℝ)/v)
    (h₀ : pairCount G x y (k*L) (p*L+1) 0)
    (h₁ : pairCount G x y (k*L) (p*L+1) (k*L)) :
    v^2 ≤ Fintype.card V ^ Fintype.card V ∧ L^2 ≤ Fintype.card V ^ Fintype.card V ∧
    forcingSize v + forcingSize L ≤ 8*(Fintype.card V:ℝ) := by
  obtain ⟨H,e⟩ := opposite hk hl hx hy hc hm h₀ h₁ hv
  have hd := forced_mass_denominator G {x} {y} hv hr fun f hf => hm f (hf.trans hc)
  have hb := e.bound hk hl
  have hn : 2 ≤ Fintype.card V := (card_pair hx).symm.trans_le (card_le_univ _)
  exact ⟨hd,hb,by linarith [forcingSize_lower hn hv hd,forcingSize_lower hn hl hb]⟩

end FracDenom.Rings
