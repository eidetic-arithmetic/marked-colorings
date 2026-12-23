/-
The maximum independent sets of the odd cycle are full
intervals. The two disjoint arcs start h or h+1 sites apart.
-/
import FracDenom.ClockExact

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {A B : Finset (Site h)}

theorem ratio (hp : 0 < h) : Rings.Ratio (period h) h := by
  refine ⟨hp,by unfold period; omega,?_⟩
  unfold period
  simp

theorem adjacent (hp : 0 < h) :
    Disjoint (arc h i) (arc h j) ↔ j = i+h ∨ i = j+h := by
  refine ⟨fun hd => ?_,?_⟩
  · have hl : h ≤ (j-i).val :=
      le_of_not_gt fun h => disjoint_left.mp hd (mem_val.mpr h) (self_mem hp _)
    have hu : h ≤ (i-j).val :=
      le_of_not_gt fun h => disjoint_left.mp hd (self_mem hp _) (mem_val.mpr h)
    have he : (j-i).val + (i-j).val ≤ period h := by
      have hi := ZMod.val_lt (j-i)
      have hh : (i-j) = (↑(period h - (j-i).val) : Site h) := by
        have := ZMod.val_lt (j-i)
        rw [Nat.cast_sub (by omega),ZMod.natCast_self,ZMod.natCast_zmod_val]; abel
      rw [hh,ZMod.val_natCast_of_lt (by omega)]
      omega
    change (j-i).val + (i-j).val ≤ 2*h+1 at he
    rcases (by omega : (j-i).val = h ∨ (i-j).val = h) with e|e
    · left; simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using
        (congrArg (fun n : ℕ => i+(n:Site h)) e : i+(j-i).val = i+(h:Site h))
    right; simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using
      (congrArg (fun n : ℕ => j+(n:Site h)) e : j+(i-j).val = j+(h:Site h))
  rintro (rfl|rfl)
  · exact Rings.disjoint_of_adj (Rings.jump (ratio hp) _ le_rfl (by unfold period; omega))
  exact (Rings.disjoint_of_adj (Rings.jump (ratio hp) _ le_rfl (by unfold period; omega))).symm

def Clear (A : Finset (Site h)) := ∀ i ∈ A, i+h ∉ A

theorem Clear.indep (v : Clear A) (hp : 0 < h) :
    (Rings.circle (period h) h).IsIndepSet (A : Set (Site h)) := by
  intro i hi j hj _ e
  rcases (adjacent hp).mp (Rings.disjoint_of_adj e) with rfl|rfl
  · exact v _ hi hj
  exact v _ hj hi

theorem Clear.bound (v : Clear A) (hp : 0 < h) : A.card ≤ h :=
  Rings.indep_bound (ratio hp) (v.indep hp)

theorem Clear.interval (v : Clear A) (hp : 0 < h) (he : A.card = h) :
    ∃ i, A = arc h i := by
  obtain ⟨i,hi⟩ := Rings.indep_star (ratio hp) (v.indep hp) he
  refine ⟨i+1-h,?_⟩
  ext j
  rw [hi]
  constructor
  · rintro hm
    obtain ⟨x,hx,hv⟩ := mem_arc.mp hm
    exact mem_arc.mpr ⟨h-(x+1),by omega,by
      rw [Nat.cast_sub (by omega),Nat.cast_succ,← hv]; abel⟩
  intro hm
  obtain ⟨x,hx,hv⟩ := mem_arc.mp hm
  exact mem_arc.mpr ⟨h-(x+1),by omega,by rw [Nat.cast_sub (by omega),Nat.cast_succ,← hv]; abel⟩

end FracDenom.OddPal
