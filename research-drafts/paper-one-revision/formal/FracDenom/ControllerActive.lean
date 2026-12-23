/-
Every marked position has positive weight, so at most the fold many positions can exert control.
-/
import FracDenom.ControllerUnique

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


open Majority

omit [Fintype X] in
theorem active (p : System U t F) (d : x ≠ y) (v : Varies F x y f) :
    0 < one F y f := by
  obtain ⟨σ,ne⟩ := v
  have hd : Disjoint ({x} : Finset X) {y} := by simp [d]
  have hn : weight (Merger.cube F f {x} {y}) σ.symm ≠
      weight (Merger.cube F f {x} {y}) (Equiv.refl I).symm := by
    rw [← first F f hd,← first F f hd,Merger.identity]
    exact ne
  have ho := second F f hd (Equiv.refl I)
  rw [Merger.identity] at ho
  unfold one
  rw [ho]
  have contradiction' (q : ∃ n, ∀ ρ, weight (Merger.cube F f {x} {y}) ρ = n) : False := by
    obtain ⟨_,h⟩ := q
    exact hn ((h _).trans (h _).symm)
  rcases (p.cube f {x} {y}).weights with q|q|q|q
  · obtain ⟨a,_,_,_,h,_⟩ := q
    exact (contradiction' ⟨a,h⟩).elim
  · obtain ⟨_,a,_,_,_,_,_,h,_⟩ := q
    rw [h]
    exact Nat.succ_pos _
  · obtain ⟨_,_,a,_,_,_,_,_,h⟩ := q
    exact (contradiction' ⟨a+1,h⟩).elim
  obtain ⟨_,a,_,_,_,_,_,h,_⟩ := q
  exact (contradiction' ⟨a+1,h⟩).elim

theorem Changes.positive (r : Changes F x M) (p : System U t F) (hy : y ∈ M.src) :
    0 < peak F y := by
  obtain ⟨g,h⟩ := r.profile.depends p.size hy
  exact (active p (r.profile.inside p hy).2.symm h).trans_le (below F y g)

theorem Changes.bound (r : Changes F x M) (p : System U t F) (hx : x ∈ U) :
    M.src.card ≤ t := by
  have l : 0 < peak F x := Nat.zero_lt_of_lt r.moves.choose_spec
  have e : ∑ _z ∈ M.src, (1 : ℕ) ≤ ∑ z ∈ U.erase x, peak F z :=
    (sum_le_sum (fun z hz => show 1 ≤ peak F z from r.positive p hz)).trans
      (sum_le_sum_of_subset (r.inside p))
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  have ht := p.upper
  unfold ceiling at ht
  rw [← add_sum_erase U _ hx] at ht
  exact e.trans (by omega)

end FracDenom.Controller
