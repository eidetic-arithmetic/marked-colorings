/-
Assign the canonical state to each trace that fits a full
interval. Isolated traces are left with a constant default.
-/
import FracDenom.OrbitFaces

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}

inductive Rep : Trace p → Finset (Site p) → Prop
  | large (i : Site p) : Rep (full i) (arc p.h i)
  | small (i : Site p) : Rep (short i) (arc (p.h-1) i)
  | inner (i j : Site p) (hm : j ∈ arc p.h i) (hl : j ≠ i) (hr : j ≠ last i) :
      Rep (dent i j) ((arc p.h i).erase j)

def Fits (A : Finset (Site p)) := ∃ a, Rep a A

noncomputable def state (A : Finset (Site p)) : Trace p :=
  open Classical in if e : Fits A then e.choose else full 0

theorem Fits.rep (v : Fits A) : Rep (state A) A := by
  classical
  rw [state,dite_eq_left v]; exact v.choose_spec

theorem Rep.subset (v : Rep a A) : A ⊆ arc p.h (anchor a) := by
  cases v with
  | large => exact Subset.rfl
  | small => exact shorter _
  | inner => exact erase_subset ..

theorem Rep.size (v : Rep a A) (hp : 0 < p.h) : (A.card:ℤ)+defect a = p.h := by
  cases v with
  | large => rw [defect,arc_card (by have := p.left.room; omega),add_zero]
  | small => simp only [defect]; rw [arc_card (by have := p.left.room; omega)]; omega
  | inner i j hm =>
    simp only [defect]; rw [card_erase_of_mem hm,arc_card (by have := p.left.room; omega)]
    omega

theorem erase_last (hp : 0 < p.h) (i : Site p) : (arc p.h i).erase (last i) = arc (p.h-1) i := by
  symm
  apply eq_of_subset_of_card_le
  · exact fun _ hi => mem_erase.mpr
      ⟨fun e => trimmed hp i (e ▸ hi),shorter _ hi⟩
  rw [card_erase_of_mem (end_mem hp _),arc_card (by have := p.left.room; omega),
    arc_card (by have := p.left.room; omega)]

theorem erase_front (hp : 0 < p.h) (i : Site p) : (arc p.h i).erase i = arc (p.h-1) (i+1) := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    refine mem_erase.mpr ⟨fun e => front (i+1) (by rw [add_sub_cancel_right]; exact e ▸ hj),?_⟩
    obtain ⟨t,ht,rfl⟩ := mem_arc.mp hj
    exact mem_arc.mpr ⟨t+1,by omega,by rw [Nat.cast_succ]; abel⟩
  rw [card_erase_of_mem (self_mem hp _),arc_card (by have := p.left.room; omega),
    arc_card (by have := p.left.room; omega)]

theorem fits_erase (hp : 0 < p.h) (hj : j ∈ arc p.h i) : Fits ((arc p.h i).erase j) := by
  by_cases he : j = i
  · rw [he,erase_front hp]; exact ⟨_,.small _⟩
  by_cases hv : j = last i
  · rw [hv,erase_last hp]; exact ⟨_,.small _⟩
  exact ⟨_,.inner i j hj he hv⟩

end FracDenom.Orbit
