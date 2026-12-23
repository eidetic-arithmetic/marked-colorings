/-
Worst-case size of a graph of bounded treewidth having the same
overlap interval. A bounded-degree input at eight thirds suffices
for the sharp lower bound at every sufficiently large order.
-/
import FracDenom.TableGlobal
import FracDenom.GridBand
import FracDenom.ScaleBudget

open SimpleGraph
namespace FracDenom.Tree
open Balance Base3

theorem transfer_lower (N : ℕ) (hn : (4*250000000000)^2 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (a b : V),
      Fintype.card V = N ∧ a ≠ b ∧ ¬ G.Adj a b ∧ G.Connected ∧ DegLE G 240 ∧
      fracChromaticNumber G = 8/3 ∧ InUnit G a b ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (i j : W) (t : ℕ),
        TreewidthLE H t →
        (∀ z, Mass H i j (fracChromaticNumber H) z ↔ Mass G a b (8/3) z) →
        (N:ℝ)*Real.log N/2000000000000 ≤ treewidthConstantSharp t * Fintype.card W := by
  have ratio : Rings.Ratio 8 3 := ⟨by decide,by decide,by decide⟩
  obtain ⟨L,hL,hb,hl⟩ := large_scale 30000000000 250000000000 N (by decide) hn
  let q := L+1
  have hq : 0 < q := by omega
  have hN : Rings.budget 8 3 q q + 8 ≤ (N:ℝ) := by
    unfold Rings.budget q
    push_cast at *
    linarith only [hb,forcingSize_ge_one (L+1)]
  obtain ⟨V,i,j,G,a,b,hc,h⟩ := Rings.interval_order ratio hq (u := 1) hq
    (by simp) hq (N := N) (by simpa using hN)
  have hp : fracChromaticNumber G = 8/3 := by simpa using h.toCharges.chi (by decide) hq
  have he (f : FracColoring G) (hf : f.weight = 8/3) :
      eventMass f.w {a} {b} = ((1:ℕ):ℝ)/q := h.toBand.mass (by decide) hq f (by simpa using hf)
  refine ⟨V,i,j,G,a,b,hc,h.distinct,h.apart,h.connected,h.degree,hp,?_,?_⟩
  · intro f hf
    rw [he f (hf.trans hp),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hq
  intro W _ _ H i j t ht hm
  have hh (f : FracColoring H) (hf : f.weight = fracChromaticNumber H) :
      eventMass f.w {i} {j} = ((1:ℕ):ℝ)/q := by
    obtain ⟨g,hg,eg⟩ := (hm _).mp ⟨f,hf,rfl⟩
    exact eg.symm.trans (he g hg)
  have hu := overlap ht hq (by simp : Nat.Coprime 1 q) hh
  have hlq : Real.log L ≤ Real.log q :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show L ≤ q by omega))
  norm_num at hl
  exact hl.trans (hlq.trans hu)

end FracDenom.Tree
