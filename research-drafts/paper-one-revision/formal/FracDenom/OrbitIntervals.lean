/-
Neighbors and maximum independent sets of positions on a circular clique.
-/
import FracDenom.OrbitExact

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {A B : Finset (Site p)}

abbrev Neighbors (i j : Site p) := (Rings.circle p.q p.h).Adj i j

theorem edges (i : Site p) : Neighbors i (i+p.h) :=
  Rings.jump p.left i le_rfl (by have := p.left.room; omega)

theorem edges_more (i : Site p) : Neighbors i (i+p.h+1) := by
  simpa [add_assoc] using Rings.jump p.left i (n := p.h+1) (by omega)
    (by have := p.left.room; omega)

def Clear (A : Finset (Site p)) :=
  ∀ ⦃i j⦄, Neighbors i j → i ∈ A → j ∉ A

theorem Clear.indep (v : Clear A) :
    (Rings.circle p.q p.h).IsIndepSet (A : Set (Site p)) :=
  fun _ hi _ hj _ e => v e hi hj

theorem Clear.bound (v : Clear A) (_hp : 0 < p.h) : A.card ≤ p.h :=
  Rings.indep_bound p.left v.indep

theorem Clear.interval (v : Clear A) (_hp : 0 < p.h) (he : A.card = p.h) :
    ∃ i, A = arc p.h i := by
  obtain ⟨i,hi⟩ := Rings.indep_star p.left v.indep he
  refine ⟨i+1-p.h,?_⟩
  ext j
  rw [hi]
  constructor
  · rintro hm
    obtain ⟨x,hx,hv⟩ := mem_arc.mp hm
    exact mem_arc.mpr ⟨p.h-(x+1),by omega,by
      rw [Nat.cast_sub (by omega),Nat.cast_succ,← hv]; abel⟩
  intro hm
  obtain ⟨x,hx,hv⟩ := mem_arc.mp hm
  exact mem_arc.mpr ⟨p.h-(x+1),by omega,by rw [Nat.cast_sub (by omega),Nat.cast_succ,← hv]; abel⟩

end FracDenom.Orbit
