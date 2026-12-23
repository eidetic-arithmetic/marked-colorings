/-
Monotone lifts send arcs at neighboring positions to disjoint arcs.
-/
import FracDenom.OrbitRound

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings (arc self_mem mem_arc)
variable {q h n m i j z : ℕ}


theorem ends_apart [NeZero q] {x y : ZMod q} (hh : 0 < h)
    (e : Disjoint (arc h x) (arc h y)) (le : x.val ≤ y.val) :
    x.val + h ≤ y.val ∧ y.val + h ≤ x.val+q := by
  have no := Finset.disjoint_left.mp e
  constructor
  · by_contra! hlt
    refine no (mem_arc.mpr ⟨y.val-x.val,by omega,?_⟩) (self_mem hh _)
    rw [Nat.cast_sub le,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]; abel
  by_contra! hlt
  have := ZMod.val_lt y
  refine no (self_mem hh _) (mem_arc.mpr ⟨x.val+q-y.val,by omega,?_⟩)
  rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]; abel

theorem separate [NeZero n] (h₁ : i+m ≤ j) (h₂ : j+m ≤ i+n) :
    Disjoint (arc m (i:ZMod n)) (arc m (j:ZMod n)) := by
  rw [Finset.disjoint_left]
  intro y hi hj
  obtain ⟨a,ha,rfl⟩ := mem_arc.mp hi
  obtain ⟨b,hb,he⟩ := mem_arc.mp hj
  have eq : (↑(j+b-i) : ZMod n) = a := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,he,add_sub_cancel_left]
  have := Rings.cast_eq (by omega) (by omega) eq
  omega

def ray (q n : ℕ) [NeZero q] (z : ℕ) (x : ZMod q) : ZMod n := scale q n z x.val

theorem ray_disjoint [NeZero q] [NeZero n] {x y : ZMod q} (hh : 0 < h)
    (e : Disjoint (arc h x) (arc h y)) (hv : q*m ≤ n*h) (z : ℕ) :
    Disjoint (arc m (ray q n z x)) (arc m (ray q n z y)) := by
  have hq := NeZero.pos q
  wlog le : x.val ≤ y.val generalizing x y
  · exact (this e.symm (le_of_not_ge le)).symm
  obtain ⟨hl,hr⟩ := ends_apart hh e le
  exact separate (scale_rise hq hv hl z)
    (by rw [← scale_shift hq]; exact scale_rise hq hv hr z)

end FracDenom.Orbit
