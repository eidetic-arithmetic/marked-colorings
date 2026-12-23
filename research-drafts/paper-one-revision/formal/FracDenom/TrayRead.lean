/-
Every accepted sample gives a sum of generators. Read each
coordinate only on positions selecting the corresponding box.
-/
import FracDenom.TrayPlan

open Finset
namespace FracDenom.Tray
open Branch
noncomputable section
open Classical

variable {I J W : Type} {a b t s : ℕ} {B : I → Box J}

def counts (f : J → W) (σ : Fin s → W → Bool) (j : J) := tally σ (bit (f j))

namespace Plan

variable (P : Plan B a b t) {σ : Fin s → Pool J a b → Bool}

def part (σ : Fin s → Pool J a b → Bool) (i : I) : Record J :=
  (tally σ (P.pass i),fun j => tally σ (fun c => P.pass i c ∧ bit (out j) c))

theorem column (h : P.rule s σ) (i j) :
    (B i).column j (P.part σ i).1 ((P.part σ i).2 j) := by
  obtain ⟨τ,ht,he⟩ := read (h.2 i j)
  refine (P.K i j).sample.mpr ⟨τ,ht,(he _).trans ?_⟩
  unfold keep
  simp only [Function.comp_apply,P.expose,part,pass,address,bit]

theorem sum [Fintype I] (h : P.rule s σ) :
    (∑ i, P.part σ i) = (s,counts out σ) := by
  ext
  · rw [Prod.fst_sum]
    exact sum_length h.1
  · rw [Prod.snd_sum,Finset.sum_apply]
    exact total h.1 _

theorem sound [Fintype I] [Nonempty J] (h : P.rule s σ) :
    (s,counts out σ) ∈ span B := by
  rw [← P.sum h]
  exact (span B).sum_mem fun i _ => (B i).common (fun _ => basic B i) (P.column h i)

end Plan
end
end FracDenom.Tray
