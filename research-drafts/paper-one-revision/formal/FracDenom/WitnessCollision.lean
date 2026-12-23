/-
A different singleton label prevents an equal nonzero triple containing it.
-/
import FracDenom.WitnessCluster

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


theorem Low.erase (p : Low L W m f) (hx : x ∈ S)
    (hs : tag W f S = some i) (he : tag W f {x} = some j) (hij : i ≠ j)
    (hr : r ≠ i) (hr' : r ≠ j) : tag W f (S.erase x) = some r := by
  have q := p.join (disjoint_singleton_left.mpr (notMem_erase x S))
  rw [singleton_union,insert_erase hx] at q
  exact q.rotate.rotate.missing hs he hij hr hr'

theorem Low.collision (p : Low L W m f) (d : Disjoint S T)
    (hs : tag W f S = some i) (ht : tag W f T = some i)
    (hx : x ∈ S) (he : tag W f {x} = some j) (hij : i ≠ j) :
    tag W f (S ∪ T) ≠ some i := by
  obtain ⟨r,hr,hr'⟩ := third p.size i j
  have ha := p.erase hx hs he hij hr hr'
  have hb := (p.join (T:=T)
    (disjoint_singleton_left.mpr (Finset.disjoint_left.mp d hx))).missing he ht hij.symm hr' hr
  have dc : Disjoint (S.erase x) ({x} ∪ T) :=
    disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr (notMem_erase x S),
      d.mono_left (erase_subset ..)⟩
  have e : S.erase x ∪ ({x} ∪ T) = S ∪ T := by
    rw [← union_assoc,union_comm _ {x},singleton_union,insert_erase hx]
  have := (p.join dc).same ha hb
  rw [e] at this
  rintro hi
  rw [hi] at this
  simp [hr.symm] at this

end FracDenom.Witness
