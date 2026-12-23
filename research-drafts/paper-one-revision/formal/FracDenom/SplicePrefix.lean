/-
A prescribed finite prefix under an upper graph price can be
kept exactly, with eventual reversion to a lower graph price.
-/
import FracDenom.SpliceProduct
import FracDenom.LowStrict

open SimpleGraph Finset
namespace FracDenom.Splice
open Swing

variable {f h u : ℕ → ℕ} {L : ℕ}

def FiniteChange (f u : ℕ → ℕ) : Prop := ∃ B, ∀ s ≥ B, u s = f s

structure Approx (f h : ℕ → ℕ) (L : ℕ) (u : ℕ → ℕ) : Prop where
  price : Price u
  low : f ≤ u
  high : u ≤ h
  initial : ∀ s ≤ L, u s = h s
  last : FiniteChange f u

theorem splice (hf : Price f) (hp : 3 ≤ f 1) (hh : Price h) (he : f ≤ h) (L : ℕ) :
    ∃ u, Approx f h L u := by
  obtain ⟨a,hf'⟩ := Low.exists_scale hf hp
  obtain ⟨V,i,G,hg⟩ := hh
  obtain ⟨Z,j,H,hz,B,hb⟩ := guard hf' ((2^(L*Fintype.card V))^Fintype.card V)
  have hu : Price (foldPrice (tensor G H)) := ⟨_,inferInstance,_,fun _ => rfl⟩
  refine ⟨_,hf.maximum hu,fun _ => le_max_left ..,fun s => max_le (he s)
    ((fst H (foldPrice.has G s)).bound.trans_eq (hg s)),fun s hs => ?_,B,fun s hs => ?_⟩
  · rw [preserve G hz hs,hg,max_eq_right (he _)]
  exact max_eq_left (snd G (hb s hs)).bound

theorem replace_tail (hf : Price f) (hp : 3 ≤ f 1) (hh : Price h)
    (he : ∀ s ≤ L, f s ≤ h s) :
    ∃ u, Price u ∧ f ≤ u ∧ (∀ s ≤ L, u s = h s) ∧ FiniteChange f u := by
  obtain ⟨u,w⟩ := splice hf hp (hf.maximum hh) (fun _ => le_max_left ..) L
  exact ⟨u,w.price,w.low,fun s hs => (w.initial s hs).trans (max_eq_right (he s hs)),w.last⟩

end FracDenom.Splice
