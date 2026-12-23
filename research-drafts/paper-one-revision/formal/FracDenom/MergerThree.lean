/-
With three marks at three rows the low parity pattern occupies every row once.
-/
import FracDenom.MergerQuad

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}
variable {D : X → Marks X I} {w a b : X}


variable {r : I}

theorem ModTwo.three_high (p : ModTwo F x M) (e : M.src = {y,u,v})
    (a : y ≠ u) (b : y ≠ v) (c : u ≠ v) (h : place M f u = place M f v) :
    High F x y f := by
  intro σ
  apply not_loss.mp
  intro hl
  let g := turn f {y} σ
  obtain ⟨i,hi,hj⟩ := third p.1.ge (place M g y) (place M f v)
  have he := (p.2 g).mp hl i
  have hu : place M g u ≠ i := by simpa [g,place_turn,a.symm,h] using hj.symm
  have hv : place M g v ≠ i := by simpa [g,place_turn,b.symm] using hj.symm
  simp [occurrences,e,filter_insert,filter_singleton,hi.symm,hu,hv,a,b,c] at he

theorem ModTwo.three_moves (p : ModTwo F x M) (q : Profile F x M) (e : M.src = {y,u,v})
    (a : y ≠ u) (b : y ≠ v) (c : u ≠ v) (h : place M f u ≠ place M f v) :
    Varies F x y f := by
  obtain ⟨i,hi,hj⟩ := third p.1.ge (place M f u) (place M f v)
  let σ := Equiv.swap (place M f y) i
  apply q.reacts p.1.ge (show y ∈ M.src by simp [e]) (σ:=σ)
  apply (p.2 _).mpr
  let g := turn f {y} σ
  have hu : place M g u = place M f u := by simp [g,place_turn,a.symm]
  have hv : place M g v = place M f v := by simp [g,place_turn,b.symm]
  have hy : place M g y = i := by simp [g,place_turn,σ]
  intro r
  change occurrences M g r % 2 = _
  rcases only_three p.1 h hi hj r with rfl|rfl|rfl <;>
    simp [occurrences,e,filter_insert,filter_singleton,hu,hv,hy,h,h.symm,hi,hj,hi.symm,hj.symm,a,b,c]

end FracDenom.Merger
