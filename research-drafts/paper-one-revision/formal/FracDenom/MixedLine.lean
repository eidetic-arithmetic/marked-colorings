/-
An exact test along a rational line, evaluated at any comparison
budget above it. No condition on assignments remains at a
strictly greater budget, however irregular the comparison price.
-/
import FracDenom.MixedBounds

open Finset SimpleGraph
namespace FracDenom.Mixed
open Tables Rings Low
open Interpolation (Palette Supports)

variable {I V : Type} [Fintype I] [DecidableEq I]
    {p k s n : ℕ} {f : ℕ → ℕ} {H : AddSubmonoid (Record I)}
    {G : SimpleGraph V} {a : I → V}

def lists (X : I → Palette n s) := fun i => (X i).val

def line (p k : ℕ) (f : ℕ → ℕ) (H : AddSubmonoid (Record I)) : Interpolation.Record f I :=
  fun s X => ∀ t, s = k*t → f s = p*t → (t,data (lists X)) ∈ H

omit [Fintype I] [DecidableEq I] in
theorem higher (h : Ratio p k) (hu : ∀ L, Free G a p k L) (hn : p*s < k*n)
    (X : I → Palette n s) : Supports G a X := by
  rcases eq_zero_or_pos s with rfl|hs
  · exact ⟨⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩,
      fun i => (card_eq_zero.mp (X i).property).symm⟩
  exact hu s hs (Nat.le_mul_of_pos_left _ h.den) (by rw [Fintype.card_fin]; exact hn)
    (lists X) (fun i => (X i).property)

omit [DecidableEq I] in
theorem compare [Fintype V] [DecidableEq V] (h : Ratio p k) (hl : ∀ s, p*s ≤ k*f s)
    (he : ∀ t z, Seen G a (k*t) (p*t) z ↔ (t,z) ∈ H) (hu : ∀ L, Free G a p k L) :
    Boundary G a f (line p k f H) := by
  refine ⟨fun s X => ?_,fun s n hn => higher h hu ((hl s).trans_lt
    (Nat.mul_lt_mul_of_pos_left hn h.den))⟩
  have eq (t : ℕ) (hs : s = k*t) (hn : f s = p*t) :
      Supports G a X ↔ (t,data (lists X)) ∈ H := by
    unfold Supports
    rw [← he,← hn,← hs]
    simpa only [Fintype.card_fin,lists] using
      (seen_named (G := G) (a := a) (s := s) (lists X)).symm
  refine ⟨fun hx t hs hn => (eq t hs hn).mp hx,fun hx => ?_⟩
  rcases (hl s).eq_or_lt with e|e
  · obtain ⟨t,hs,hn⟩ := Distant.grid_eq h e
    exact (eq t hs hn).mpr (hx t hs hn)
  exact higher h hu e X

theorem filter (h : Ratio p k) (hl : ∀ s, p*s ≤ k*f s)
    (hv : ∀ z ∈ H, Valid p k z) (hd : Directions p k H) : Filters f (line p k f H) := by
  let D : Family Empty I := fun _ => H
  have r : Regular p k D := ⟨fun _ _ _ => le_rfl,fun _ => hv,fun _ => automatic hv hd⟩
  obtain ⟨M,i,j,⟨A⟩⟩ := r.list
  obtain ⟨L,hL,ht⟩ := hd.test h
  obtain ⟨m,hm⟩ := synthesize_bound h A
  obtain ⟨c,b,hb⟩ := exponential p k L m
  refine ⟨Distant.quota p+1,c,b,fun g => ?_⟩
  obtain ⟨V,u,w,G,e,a,q,hN⟩ := hm (g+2) L hL
  have he := (q.run univ).exact
  exact ⟨V,u,_,a,frame q,hb g _ hN,compare h hl he
    (ht V _ a (fun t z => (he t z).mpr) (q.run univ).spare)⟩

end FracDenom.Mixed
