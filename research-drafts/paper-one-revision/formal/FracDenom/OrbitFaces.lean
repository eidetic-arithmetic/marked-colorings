/-
An interval containing both extreme points is determined.
An initial segment can be completed at either end.
-/
import FracDenom.OrbitIntervals

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}

theorem left_of_gap (hu : n < p.h) (hi : i ∈ arc p.h j) (hk : i+n ∈ arc p.h j) :
    ∃ t : ℕ, t+n < p.h ∧ j+t = i := by
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hi
  obtain ⟨u,hv,he⟩ := mem_arc.mp hk
  rw [add_assoc,← Nat.cast_add] at he
  have he' := Rings.cast_eq (by have := p.left.room; omega : u < p.q)
    (by have := p.left.room; omega : t+n < p.q) (add_left_cancel he)
  exact ⟨t,by omega,rfl⟩

theorem end_mem (hp : 0 < p.h) (i : Site p) : last i ∈ arc p.h i :=
  mem_arc.mpr ⟨p.h-1,by omega,by rw [Nat.cast_sub hp,Nat.cast_one,last,add_sub_assoc]⟩

theorem full_host (hp : 0 < p.h) (hi : i ∈ arc p.h j) (hk : last i ∈ arc p.h j) : j = i := by
  obtain ⟨t,ht,he⟩ := left_of_gap (n := p.h-1) (by omega) hi (by
    rw [Nat.cast_sub hp,Nat.cast_one,← add_sub_assoc]; exact hk)
  simpa only [show t = 0 by omega,Nat.cast_zero,add_zero] using he

theorem short_host (hp : 2 ≤ p.h) (he : arc (p.h-1) i ⊆ arc p.h j) : j = i ∨ j = i-1 := by
  have hi := he (self_mem (by omega) i)
  have hk := he (mem_arc.mpr ⟨p.h-2,by omega,rfl⟩)
  obtain ⟨t,ht,hu⟩ := left_of_gap (n := p.h-2) (by omega) hi hk
  rcases (by omega : t = 0 ∨ t = 1) with hv|hv
  · left; simpa [hv] using hu
  right; rw [eq_sub_iff_add_eq]; simpa [hv] using hu

theorem shorter (i : Site p) : arc (p.h-1) i ⊆ arc p.h i := by
  intro j hj
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hj
  exact mem_arc.mpr ⟨t,by omega,rfl⟩

theorem trimmed (hp : 0 < p.h) (i : Site p) : last i ∉ arc (p.h-1) i := by
  rw [Rings.mem_val,last,show i+p.h-1-i=(p.h:Site p)-1 by abel,
    ← Nat.cast_one (R := Site p),← Nat.cast_sub hp,
    ZMod.val_natCast_of_lt (by have := p.left.room; omega)]
  exact lt_irrefl _

theorem front (i : Site p) : i-1 ∉ arc (p.h-1) i := by
  rw [Rings.mem_val,show i-1-i= -(1:Site p) by abel,
    show -(1:Site p) = ↑(p.q-1) by
      rw [Nat.cast_sub (by have := p.left.room; omega),ZMod.natCast_self,Nat.cast_one,zero_sub],
    ZMod.val_natCast_of_lt (by have := p.left.room; omega)]
  have := p.left.room; omega

end FracDenom.Orbit
