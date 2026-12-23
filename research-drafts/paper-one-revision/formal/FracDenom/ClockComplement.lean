/-
An interval avoids either neighboring interval. Their union with it misses just the corresponding exposed end.
-/
import FracDenom.ClockFix

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}

theorem apart_end (hp : 0 < h) (i : Site h) : i+(h:Site h) ≠ i-1 := by
  intro he
  have hv : (h:Site h) = 0 := by linear_combination twice h - he
  have hu := congrArg ZMod.val hv
  rw [ZMod.val_natCast_of_lt (by unfold period; omega),ZMod.val_zero] at hu
  omega

theorem front_full (i : Site h) : i-1 ∉ arc h i := by
  rw [Rings.mem_val,show i-1-i= -(1:Site h) by abel,
    show -(1:Site h) = ↑(period h-1) by
      rw [Nat.cast_sub (by unfold period; omega),ZMod.natCast_self,Nat.cast_one,zero_sub],
    ZMod.val_natCast_of_lt (by unfold period; omega)]
  unfold period; omega

theorem beyond (i : Site h) : i+h ∉ arc h i := by
  rw [Rings.mem_val,add_sub_cancel_left,ZMod.val_natCast_of_lt (by unfold period; omega)]
  exact lt_irrefl _

theorem complement (hp : 0 < h) (i : Site h) :
    arc h i ∪ arc h (i+h) = univ.erase (i-1) := by
  have hv : i-1 = i+(h:Site h)+h := by linear_combination -twice h
  apply eq_of_subset_of_card_le
  · intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_union.mp hx).elim (front_full i) (hv.symm ▸ beyond (i+(h:Site h)))
  rw [card_union_of_disjoint ((adjacent hp).mpr (Or.inl rfl)),arc_card (by unfold period; omega),
    arc_card (by unfold period; omega),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  unfold period; omega

theorem other_end (hp : 0 < h) (i : Site h) :
    arc h i ∪ arc h (i-h) = univ.erase (i+h) := by
  have he := complement hp (i-(h:Site h))
  rwa [sub_add_cancel,union_comm,show i-(h:Site h)-1=i+h by linear_combination -twice h] at he

theorem crossing (ha : j ∈ arc h i) (hb : j+1 ∉ arc h i) :
    j+1 = i+h := by
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp ha
  have hs : t+1 = h := by
    by_contra hn
    exact hb (mem_arc.mpr ⟨t+1,by omega,by rw [Nat.cast_succ,add_assoc]⟩)
  rw [add_assoc,← Nat.cast_succ,show t.succ = h from hs]

theorem entering (ha : j ∉ arc h i) (hb : j+1 ∈ arc h i) : j = i-1 := by
  obtain ⟨t,ht,hv⟩ := mem_arc.mp hb
  cases t with
  | zero => simpa [eq_sub_iff_add_eq] using hv.symm
  | succ t =>
    rw [Nat.cast_succ,← add_assoc] at hv
    exact (ha (mem_arc.mpr ⟨t,by omega,add_right_cancel hv⟩)).elim

end FracDenom.OddPal
