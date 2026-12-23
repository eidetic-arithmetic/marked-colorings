/-
Assign the canonical state to each trace that fits a full
interval. Isolated traces are left with a constant default.
-/
import FracDenom.ClockFaces

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site h)}

inductive Rep : Trace h → Finset (Site h) → Prop
  | large (i : Site h) : Rep (full i) (arc h i)
  | small (i : Site h) : Rep (short i) (arc (h-1) i)
  | inner (i j : Site h) (hm : j ∈ arc h i) (hl : j ≠ i) (hr : j ≠ last i) :
      Rep (dent i j) ((arc h i).erase j)

def Fits (A : Finset (Site h)) := ∃ a, Rep a A

noncomputable def state (A : Finset (Site h)) : Trace h :=
  open Classical in if e : Fits A then e.choose else full 0

theorem Fits.rep (v : Fits A) : Rep (state A) A := by
  classical
  rw [state,dite_eq_left v]; exact v.choose_spec

theorem Rep.subset (v : Rep a A) : A ⊆ arc h (anchor a) := by
  cases v with
  | large => exact Subset.rfl
  | small => exact shorter _
  | inner => exact erase_subset ..

theorem Rep.size (v : Rep a A) (hp : 0 < h) : (A.card:ℤ)+defect a = h := by
  cases v with
  | large => rw [defect,arc_card (by unfold period; omega),add_zero]
  | small => simp only [defect]; rw [arc_card (by unfold period; omega)]; omega
  | inner i j hm =>
    simp only [defect]; rw [card_erase_of_mem hm,arc_card (by unfold period; omega)]
    omega

theorem erase_last (hp : 0 < h) (i : Site h) : (arc h i).erase (last i) = arc (h-1) i := by
  symm
  apply eq_of_subset_of_card_le
  · exact fun _ hi => mem_erase.mpr
      ⟨fun e => trimmed hp i (e ▸ hi),shorter _ hi⟩
  rw [card_erase_of_mem (end_mem hp _),arc_card (by unfold period; omega),
    arc_card (by unfold period; omega)]

theorem erase_front (hp : 0 < h) (i : Site h) : (arc h i).erase i = arc (h-1) (i+1) := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    refine mem_erase.mpr ⟨fun e => front (i+1) (by rw [add_sub_cancel_right]; exact e ▸ hj),?_⟩
    obtain ⟨t,ht,rfl⟩ := mem_arc.mp hj
    exact mem_arc.mpr ⟨t+1,by omega,by rw [Nat.cast_succ]; abel⟩
  rw [card_erase_of_mem (self_mem hp _),arc_card (by unfold period; omega),
    arc_card (by unfold period; omega)]

theorem fits_erase (hp : 0 < h) (hj : j ∈ arc h i) : Fits ((arc h i).erase j) := by
  by_cases he : j = i
  · rw [he,erase_front hp]; exact ⟨_,.small _⟩
  by_cases hv : j = last i
  · rw [hv,erase_last hp]; exact ⟨_,.small _⟩
  exact ⟨_,.inner i j hj he hv⟩

end FracDenom.OddPal
