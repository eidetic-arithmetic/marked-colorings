/-
Route the private tests to distant sites before attaching the
single interval graph. Both attachment sites are unused tips.
-/
import FracDenom.SharedExtend
import FracDenom.PasteControls
import FracDenom.DistantArrival

open SimpleGraph Finset Classical
namespace FracDenom.Shared
open Rings Distant Diagram

structure Bridge (V U W M : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (p k g L d c : ℕ) where
  A : Gate V p k
  B : Mount (A.Site M) (A.Site M) U p k g d
  H : SimpleGraph W
  b : Bool → W
  apart : Function.Injective b
  band : Band p k 1 1 L H (b false) (b true)
  connected : H.Connected
  wide : (g+1:ℕ) ≤ H.egirth
  degree : DegLE H c

namespace Bridge

variable {V U W M : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] {p k g L d c : ℕ} (R : Bridge V U W M p k g L d c)

def feed (b : Bool) := R.B.tip (Sum.inl b)

theorem inj : Function.Injective R.feed := R.B.tip_injective.comp Sum.inl_injective

abbrev Site := Paste.Vertex (R.A.Site M × U) R.b

noncomputable def root (i : M) := R.B.tip (R.A.row i none)

theorem clear (i b) : R.root i ≠ R.feed b := by
  intro h
  have e : R.A.row i none = Sum.inl b := R.B.tip_injective h
  rw [R.A.own] at e
  cases e

noncomputable def mark (i : M) : R.Site := Paste.left _ R.b (R.root i)

noncomputable def board := Paste.graph (R.B.net (R.A.core M)) R.H R.inj R.b

noncomputable def keys := Paste.keys R.b (R.B.keys R.A.key)

noncomputable def run (T : Finset (M × M)) := Paste.graph (R.B.net (R.A.run T)) R.H R.inj R.b

theorem select_eq (T : Finset (M × M)) :
    R.run T = select R.board R.keys T := by
  rw [run,Gate.run,R.B.selected,Paste.switch]
  rfl

theorem matching : Optional R.board R.keys := by
  exact Paste.optional _ _ _ R.apart (R.B.controls R.A.both R.A.unused)
    (fun j i e => R.B.free _ _ _ e.symm)

theorem distinct : Function.Injective R.mark := by
  intro i j e
  have he := (Paste.left _ R.b).injective e
  exact (R.A.distinct (R.B.tip_injective he)).1

theorem available (i : M) (j : (M × M) × Bool) : R.mark i ≠ endpoint R.keys j := by
  rw [keys,Paste.endpoint_key]
  exact (Paste.left _ R.b).injective.ne (R.B.clear_tip _ _)

variable (T : Finset (M × M))

theorem span [Nonempty M] : (R.run T).Connected :=
  Paste.connected _ R.apart (R.B.connected_net _ (R.A.connected T)) R.connected

theorem wide_run : g ≤ (R.run T).egirth := by
  have : Nonempty (R.A.Site M × U) := ⟨R.feed false⟩
  exact Paste.wide _ R.apart (R.B.wide_net _) R.wide
    (fun _ _ he => R.B.far_net _ (Sum.inl_injective.ne he))

theorem wide_plus (i j : M) :
    g ≤ (R.run T ⊔ edge (R.mark i) (R.mark j)).egirth := by
  unfold run mark
  rw [← Paste.plus]
  have : Nonempty (R.A.Site M × U) := ⟨R.feed false⟩
  exact Paste.wide _ R.apart (R.B.wide_edge _ _ _) R.wide
    (fun x _ he => R.B.far_edge _ (fun h => R.clear i x (congrArg R.B.tip h.symm))
      (fun h => R.clear j x (congrArg R.B.tip h.symm)) (Sum.inl_injective.ne he))

theorem unused (i j : M) : ¬(R.run T).Adj (R.mark i) (R.mark j) :=
  Paste.untouched _ _ _ R.apart (R.clear i) (R.B.no_tip _ _ _)

variable [Fintype M]

theorem degree_run : DegLE (R.run T) (d+1+c) :=
  Paste.degree _ (R.B.degree_net _) R.degree

theorem degree_plus (i j : M) : DegLE (R.run T ⊔ edge (R.mark i) (R.mark j)) (d+1+c) := by
  unfold run mark
  rw [← Paste.plus]
  exact Paste.degree _ (R.B.degree_edge _ _ _) R.degree

theorem tight (f : FracColoring (R.run T)) (hf : f.weight = (p:ℝ)/k) (x : R.Site) : f.TightAt x :=
  Paste.tight _ (R.B.tight_net _) R.band.tight f hf x

theorem size : Fintype.card R.Site ≤ (2 + Fintype.card M * Fintype.card V) *
    Fintype.card U + Fintype.card W := by
  apply (Paste.order (V := R.A.Site M × U) (b := R.b)).trans
  rw [Fintype.card_prod]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_bool] using Bouquet.order (b := R.A.control) (M := M)

end Bridge
end FracDenom.Shared
