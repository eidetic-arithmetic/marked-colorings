/-
At a five-position failure any weight that reacts to one position must use all four others.
-/
import FracDenom.MergerEscape

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


theorem Profile.agree (p : Profile F x M) (q : System U t F)
    (h : ∀ z ∈ M.src, place M g z = place M f z) : one F x f = one F x g := by
  have he := p.same h
  by_cases ha : Loss F x f
  · have hb := he.mp ha
    have := q.gap x f
    have := q.gap x g
    unfold Loss at ha hb
    omega
  exact (not_loss.mp ha).trans (not_loss.mp (mt he.mpr ha)).symm

theorem Profile.used (p : Profile F x M) (q : System U t F)
    (a : Varies F x y f) : y ∈ M.src := by
  obtain ⟨σ,h⟩ := a
  by_contra e
  apply h
  apply p.agree q
  intro z hz
  have hn : z ≠ y := by rintro rfl; contradiction
  simp [place_turn,hn]

theorem Bad.maximum (p : Bad U t F f) (hx : x ∈ U) : one F x f = peak F x := by
  apply not_loss.mp
  intro h
  obtain ⟨M,q⟩ := p.profile x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < M.src.card by have := q.two h; omega)
  obtain ⟨hy',d⟩ := q.inside p.toSystem hy
  obtain ⟨σ,hs⟩ := q.rise p.size hy h
  exact (not_lt.mpr (p.no_raise hx hy' d.symm σ)) hs

theorem Bad.all_used (p : Bad U t F f) (hc : U.card = 5) (hx : x ∈ U)
    (q : Profile F x M) (a : Varies F x y f) (hz : z ∈ U) (e : z ≠ x) :
    z ∈ M.src := by
  have hy := q.used p.toSystem a
  obtain ⟨hy',d⟩ := q.inside p.toSystem hy
  obtain ⟨σ,hn⟩ := a
  by_contra he
  have h : y ≠ z := by rintro rfl; contradiction
  have hk := p.rigid hc hx hy' hz d.symm e.symm h σ
  have hv : one F x (turn f {y} σ) = one F x (turn f {y,z} σ) := by
    apply q.agree p.toSystem
    intro u hu
    have ne : u ≠ z := by rintro rfl; contradiction
    simp [place_turn,ne]
  exact hn (le_antisymm (p.no_raise hx hy' d.symm σ) (hk.trans_eq hv.symm))

end FracDenom.Merger
