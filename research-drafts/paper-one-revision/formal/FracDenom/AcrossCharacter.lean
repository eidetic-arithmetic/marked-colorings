/-
A single product test for realization of an entire spectrum.
The negative requirements in the interpolation test can be
arbitrary, including an infinite collection.
-/
import FracDenom.AcrossEnvelope

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Palettes Rings

variable {M I V : Type} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] {p k : ℕ} {E : AddSubmonoid (Record M)}
    {P : I → Layer p k} {a : M → Point P} {G : SimpleGraph V} {b : M → V} {R : SimpleGraph M}

def Entire (p k : ℕ) (E : AddSubmonoid (Record M)) :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (c : M → W),
    Function.Injective c ∧ (p:ℝ)/k ≤ fracChromaticNumber H ∧ laws H c = E

theorem ListOf.test_all (l : ListOf E a) (h : Ratio p k) (e : Input p k E)
    (hs : Separates E) : Entire p k E ↔ laws (Palettes.graph P) a ≤ E := by
  have hm := (l.test (G := Palettes.graph P) (b := a) e).mpr (projection a)
  constructor
  · rintro ⟨W,i,j,H,c,_,_,rfl⟩
    exact least a l.each
  · exact fun ht => ⟨_,inferInstance,inferInstance,_,a,hs.injective hm,lower h P,
      le_antisymm ht hm⟩

theorem representation (h : Ratio p k) (hi : Function.Injective b)
    (hl : (p:ℝ)/k ≤ fracChromaticNumber G) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (P : I → Layer p k) (a : M → Point P), Function.Injective a ∧
      (Palettes.graph P).Connected ∧ laws (Palettes.graph P) a = laws G b ∧
      ∃ q : G →g Palettes.graph P, ∀ j, q (b j) = a j := by
  classical
  have e := finite b h.den hl
  obtain ⟨I,i,P,a,l⟩ := e.list
  have := l.nonempty (positive G b)
  have hm := (l.test (G := Palettes.graph P) (b := a) e).mpr (projection a)
  exact ⟨I,i,inferInstance,this,P,a,(separates hi).injective hm,Palettes.connected h P,
    le_antisymm (least a l.each) hm,maps a l.each⟩

theorem Envelope.interpolate (r : Envelope p k E R G b) (D : Set (Record M)) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (c : M → W),
      Function.Injective c ∧ Bounded H c R ∧ E ≤ laws H c ∧ ∀ z ∈ D, z ∉ laws H c) ↔
      ∀ z ∈ D, z ∉ laws G b := by
  constructor
  · rintro ⟨W,i,j,H,c,hi,hd,hu,he⟩ z hz hv
    exact he z hz (r.least hi hd hu hv)
  · exact fun hd => ⟨_,inferInstance,inferInstance,G,b,r.marks,
      fun i j hj => ((r.induced i j).mp hj).1,r.accepts,hd⟩

theorem Envelope.induce (r : Envelope p k E R G b) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (c : M → W),
      Function.Injective c ∧ (∀ i j, H.Adj (c i) (c j) ↔ R.Adj i j) ∧ E ≤ laws H c) ↔
    ∀ i j, G.Adj (b i) (b j) ↔ R.Adj i j := by
  constructor
  · rintro ⟨W,r₁,r₂,H,c,_,he,hc⟩ i j
    rw [r.induced]
    exact ⟨And.left,fun hd => ⟨hd,compatible hc ((he i j).mpr hd)⟩⟩
  · exact fun e => ⟨_,inferInstance,inferInstance,G,b,r.marks,e,r.accepts⟩

end FracDenom.Tables.Across
