/-
Boundary data without any finite-support restriction. A test
may restrict every fold, but allows all tuples strictly above
the comparison price. The floor can be supplied separately.
-/
import FracDenom.LowOrbit

open SimpleGraph Finset
namespace FracDenom.Low
open Interpolation Paste

structure Boundary {I V : Type} (G : SimpleGraph V) (a : I → V)
    (f : ℕ → ℕ) (R : Record f I) : Prop where
  budget : ∀ s X, Supports G a X ↔ R s X
  extra : ∀ ⦃s n⦄, f s < n → ∀ X : I → Palette n s, Supports G a X

structure Answer {I V : Type} (G : SimpleGraph V) (a : I → V)
    (f : ℕ → ℕ) (R : Record f I) : Prop extends Boundary G a f R where
  floor : Floor G f

def Offers {I : Type} (f : ℕ → ℕ) (R : Record f I) :=
  ∃ d A B : ℕ, ∀ g : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ A*B^g ∧ Answer G a f R

def Filters {I : Type} (f : ℕ → ℕ) (R : Record f I) :=
  ∃ d A B : ℕ, ∀ g : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
    Frame G a g d ∧ Fintype.card V ≤ A*B^g ∧ Boundary G a f R

variable {I J V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : I → V} {b : I → W} {f : ℕ → ℕ} {k : ℕ} {E : Finset ℕ}
    {R S : Record f I} {Q : Record f J}

theorem Offers.filter [Nonempty I] (h : Offers f R) (u : Filters f S) :
    Offers f (fun s X => R s X ∧ S s X) := by
  classical
  obtain ⟨d,a,b,h⟩ := h
  obtain ⟨e,A,B,u⟩ := u
  refine ⟨d+e,a+1*(A*B),max b B,fun g => ?_⟩
  obtain ⟨V,i,G,x,hg,hV,p⟩ := h g
  obtain ⟨W,j,H,y,hh,hW,q⟩ := u (g+1)
  have hl : Fintype.card (Vertex V y) ≤ a*b^g+1*(A*B^(g+1)) := by
    rw [one_mul]
    exact Paste.order.trans (Nat.add_le_add hV hW)
  refine ⟨_,inferInstance,_,_,hg.attach hh Function.injective_id,hl.trans (merge_size ..),
    ⟨?_,?_⟩,p.floor.attach H _ y⟩
  · intro s X
    rw [attached (σ := id) (a := x) _ hh.inject,p.budget,q.budget]
    rfl
  intro s n hn X
  exact (attached (σ := id) (a := x) _ hh.inject _).mpr ⟨p.extra hn X,q.extra hn X⟩

theorem Offers.thin (h : Offers f R) (hf : Scale f k)
    {σ : J → I} (hi : Function.Injective σ)
    (he : ∀ s X, R s X ↔ Q s (X ∘ σ)) : Offers f Q := by
  classical
  obtain ⟨d,A,B,h⟩ := h
  refine ⟨d,A,B,fun g => ?_⟩
  obtain ⟨V,i,G,a,hg,hv,u⟩ := h g
  have extend {s n : ℕ} (hn : f s ≤ n) (X : J → Palette n s) :
      ∃ Y : I → Palette n s, Y ∘ σ = X := by
    obtain ⟨x⟩ := palette_nonempty (show s ≤ n by have := hf.room s; omega)
    exact ⟨Function.extend σ X (fun _ => x),funext fun i => hi.extend_apply X (fun _ => x) i⟩
  refine ⟨V,i,G,_,hg.thin hi,hv,⟨?_,?_⟩,u.floor⟩
  · intro s X
    rw [supports_thin]
    constructor
    · rintro ⟨Y,hy,rfl⟩
      exact (he s Y).mp ((u.budget ..).mp hy)
    intro hx
    obtain ⟨Y,hy⟩ := extend le_rfl X
    exact ⟨Y,(u.budget ..).mpr ((he s Y).mpr (by rwa [hy])),hy⟩
  intro s n hn X
  obtain ⟨Y,hy⟩ := extend hn.le X
  exact supports_thin.mpr ⟨Y,u.extra hn Y,hy⟩

end FracDenom.Low
