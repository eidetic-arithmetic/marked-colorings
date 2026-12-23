/-
Arbitrary upward edits whose new prices stay below the descent obstruction at every changed fold.
-/
import FracDenom.LevelsBounds

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

structure Edit (c : ℕ) (f h : ℕ → ℕ) : Prop where
  base : Price f
  floor : Floor c f
  le : f ≤ h
  cap : ∀ s, f s < h s → h s ≤ c*s+(c-2)

variable (a : Edit c f h)
include a

theorem Edit.above : Floor c h := fun s => (a.floor s).trans (a.le s)

theorem Edit.necessary (hh : Price h) (ht : Touch c f) : Touch c h := by
  obtain ⟨p,hp,he⟩ := ht
  obtain ⟨B,hB⟩ := small (series a.base) hp he.le
  apply touch_of_bound hh a.above (B := B+c)
  intro s
  rcases (a.le s).eq_or_lt with he|he
  · rw [← he]
    exact (hB s).trans (by omega)
  exact (a.cap s he).trans (by omega)

theorem Edit.determined (hs : PriceSeries h) (ht : Touch c f → Touch c h) :
    ∃ B > 0, Determined h B := by
  by_cases he : Touch c f
  · exact from_touch hs a.above (ht he)
  obtain ⟨N,hN⟩ := beyond a.base a.floor he c
  refine finite_change a.base hs (B := N) ?_
  intro i hi
  rcases (a.le i).eq_or_lt with e|e
  · exact e.symm
  exact (e.not_ge ((a.cap i e).trans ((Nat.add_le_add_left (Nat.sub_le c 2) _).trans (hN i hi)))).elim

theorem Edit.sufficient (hc : 3 ≤ c) (hs : PriceSeries h) (ht : Touch c f → Touch c h) :
    Price h := by
  obtain ⟨B,hb,hd⟩ := a.determined hs ht
  obtain ⟨u,hu,hl,he⟩ := realize_lower hs a.above hb hd
  have hm : (fun s => max (f s) (u s)) = h := by
    funext s
    refine le_antisymm (max_le (a.le s) (hl s)) ?_
    by_contra! hn
    obtain ⟨hx,hy⟩ := max_lt_iff.mp hn
    have hb := a.cap s hx
    have hh := a.floor s
    have hk := he s (h s-c*s-1) (by omega) (by omega)
    omega
  rw [← hm]
  exact a.base.maximum hu

theorem Edit.iff (hc : 3 ≤ c) :
    Price h ↔ PriceSeries h ∧ (Touch c f → Touch c h) :=
  ⟨fun hh => ⟨series hh,a.necessary hh⟩,fun hh => a.sufficient hc hh.1 hh.2⟩

end FracDenom.Levels
