/-
A disjoint window can include a prescribed letter even after the forbidden window gains one end.
-/
import FracDenom.OrbitFix

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y v : Color p}


theorem avoid {r : ℕ} (he : r+p.m ≤ p.n) (hy : y ∉ arc r x) :
    ∃ z, y ∈ arc p.m z ∧ Disjoint (arc r x) (arc p.m z) := by
  have hm := p.right.den
  let j := (y-x).val
  have hj : j < p.n := ZMod.val_lt _
  have hl : r ≤ j := le_of_not_gt (mt mem_val.mpr hy)
  let a := min j (p.n-p.m)
  refine ⟨x+a,mem_arc.mpr ⟨j-a,by unfold a; omega,?_⟩,?_⟩
  · rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le (min_le_left _ _)]
    simp [j]
  rw [Finset.disjoint_left]
  intro w hw hv
  obtain ⟨s,hs,rfl⟩ := mem_arc.mp hw
  obtain ⟨t,ht,hh⟩ := mem_arc.mp hv
  rw [add_assoc,← Nat.cast_add] at hh
  have ha : r ≤ a := by unfold a; omega
  have hb : a+p.m ≤ p.n := by unfold a; omega
  have := Rings.cast_eq (by omega) (by omega) (add_left_cancel hh)
  omega

theorem neighbor (hi : y ∉ arc p.m x) :
    ∃ z, y ∈ arc p.m z ∧ Disjoint (arc p.m x) (arc p.m z) :=
  avoid (by have := p.right.room; omega) hi

theorem more_right (x : Color p) :
    insert (x+p.m) (arc p.m x) = arc (p.m+1) x := by
  rw [arc,arc,range_add_one,image_insert]

theorem more_left (x : Color p) :
    insert (x-1) (arc p.m x) = arc (p.m+1) (x-1) := by
  ext y
  rw [mem_insert,mem_arc,mem_arc]
  constructor
  · rintro (rfl|⟨t,ht,rfl⟩)
    · exact ⟨0,by omega,by simp⟩
    exact ⟨t+1,by omega,by rw [Nat.cast_succ]; abel⟩
  rintro ⟨_|t,ht,rfl⟩
  · simp
  exact Or.inr ⟨t,by omega,by rw [Nat.cast_succ]; abel⟩

theorem avoid_end (hi : y ∉ arc p.m x) (he : y ≠ v)
    (hz : v = x-1 ∨ v = x+p.m) :
    ∃ z, y ∈ arc p.m z ∧ Disjoint (insert v (arc p.m x)) (arc p.m z) := by
  have hu : y ∉ insert v (arc p.m x) := by simp [hi,he]
  have hl : p.m+1+p.m ≤ p.n := by have := p.right.room; omega
  rcases hz with rfl|rfl
  · rw [more_left] at hu ⊢
    exact avoid hl hu
  rw [more_right] at hu ⊢
  exact avoid hl hu

end FracDenom.Orbit
