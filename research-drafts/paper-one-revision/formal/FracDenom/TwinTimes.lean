/-
A relation on two sides, with arbitrary end lists. Duplicate
the input, recurse on one copy and add the other along a geodesic.
-/
import FracDenom.TwinCopy
import FracDenom.RouteLinks

namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

variable {q n : ℕ}

def times (q : ℕ) : Rule :=
  ⟨fun b m X Y Z => gap X Z = q*gap X Y ∧
    (b = true → gap X Y ≤ m ∧ gap X Z ≤ 2*m)⟩

theorem times_zero : Sketch (times 0) 1 := by
  refine Scheme.edit ?_ (blank.first (t := .low 3) (by decide))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨h,_⟩
    change 3*m ≤ meet X Z at h
    exact ⟨by unfold gap; omega,by simp⟩
  rintro ⟨h,_⟩
  have := meet_le X Z
  unfold gap at h
  exact ⟨show 3*m = meet X Z by omega,trivial⟩

theorem times_one : Sketch (times 1) 34 := by
  refine Scheme.edit ?_ equal_rule
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · intro e
    exact ⟨by rw [one_mul,equal_le hn hk e],by simp⟩
  rintro ⟨h,f⟩
  have := f rfl
  rw [one_mul] at h
  exact equal_fill hn hk h.symm (by omega)

theorem times_succ (p : Sketch (times q) n) : Sketch (times (q+1)) (n+83) := by
  have c := equal_rule.via (duplicate_rule.node route_rule p.swap.turn)
  refine Scheme.grow (by omega) (Scheme.edit ?_ c)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨B,e,⟨U,d,r,⟨h,_⟩⟩,_⟩
    have u := equal_le hn hk e
    obtain ⟨v,w⟩ := duplicate_le hn hk d
    have f := route_le hn hk r
    change gap U Z = q * gap U B at h
    rw [gap_comm Z U,h,← w,← v,← u] at f
    exact ⟨by rw [add_mul,one_mul]; omega,by simp⟩
  rintro ⟨e,f⟩
  obtain ⟨h,g⟩ := f rfl
  rw [add_mul,one_mul,add_comm] at e
  obtain ⟨U,r,u,v⟩ := divide e
  obtain ⟨B,d,a,b⟩ := duplicate_fill hn hk X U (by omega)
  have t := gap_comm Z U
  refine ⟨B,equal_fill hn hk (by omega) (by omega),⟨U,d,route_fill hn hk r
    (by omega) (by omega),?_⟩,trivial⟩
  exact ⟨show gap U Z = q*gap U B by rw [b,u,← t,v],fun _ => by omega⟩

end FracDenom.Twin
