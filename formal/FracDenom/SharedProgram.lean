/-
The same physical matching supports every collection of disjointness
requests. The marked assignment may be specified with all symbol names.
-/
import FracDenom.SharedNamed

open SimpleGraph Finset Classical
namespace FracDenom.Shared
open Rings Distant Diagram

variable {V U W M X : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype M]
    {p k g L d c : ℕ}

structure Behavior (p k L : ℕ) (G : SimpleGraph X) (m : M → X) (T : Finset (M × M)) :
    Prop where
  connected : G.Connected
  tight : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → ∀ x, f.TightAt x
  keep : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s ≤ k*Fintype.card Ω →
    ∀ Y : M → Finset Ω, (∀ i, (Y i).card = s) → Pass T Y →
    ∃ f : Fold G Ω s, ∀ i, f.colors (m i) = Y i
  read : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, ∀ f : Fold G Ω s,
    p*s < k*Fintype.card Ω ∨ (p*s = k*Fintype.card Ω ∧ Pass T (f.colors ∘ m))
  free : Tables.Free G m p k L

structure Program (p k g L d : ℕ) (G : SimpleGraph X) (e : M × M → X × X) (m : M → X) :
    Prop where
  optional : Optional G e
  marks : Function.Injective m
  apart : ∀ i j, m i ≠ endpoint e j
  degree : DegLE (select G e univ) d
  wide : g ≤ (select G e univ).egirth
  extra : ∀ i j, ¬ (select G e univ).Adj (m i) (m j) ∧
    DegLE (select G e univ ⊔ edge (m i) (m j)) d ∧
    g ≤ (select G e univ ⊔ edge (m i) (m j)).egirth
  run : ∀ T, Behavior p k L (select G e T) m T

def HasProgram (p k g L d N : ℕ) (M : Type) [Fintype M] :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (G : SimpleGraph X)
    (e : M × M → X × X) (m : M → X), Fintype.card X = N ∧ Program p k g L d G e m

theorem Bridge.program [Nonempty M] (R : Bridge V U W M p k g L d c)
    (h : Ratio p k) (hl : 0 < L) : Program p k g L (d+1+c) R.board R.keys R.mark := by
  refine ⟨R.matching,R.distinct,R.available,?_,?_,?_,?_⟩
  · rw [← R.select_eq]; exact R.degree_run _
  · rw [← R.select_eq]; exact R.wide_run _
  · intro i j
    rw [← R.select_eq]
    exact ⟨R.unused _ _ _,R.degree_plus _ _ _,R.wide_plus _ _ _⟩
  · intro T
    rw [← R.select_eq]
    exact ⟨R.span T,R.tight T,fun hn => R.keep T hl h hn,
      fun f => R.read T h f,fun hs hm => R.release T hs hm h⟩

end FracDenom.Shared
