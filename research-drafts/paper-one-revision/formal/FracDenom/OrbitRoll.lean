/-
A rotating frame on the first circular palette. Each step advances one site.
-/
import FracDenom.OrbitVisits
import FracDenom.OrbitMaps

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}


abbrev Near (x y : Color p) := (Rings.circle p.n p.m).Adj x y
def Maps (L : Site p → Color p) := ∀ ⦃i j⦄, Neighbors i j → Near (L i) (L j)

def pivot (p : Band) (z : ℕ) := ray p.q p.n (p.n+z)

theorem pivot_maps (p : Band) (z : ℕ) : Maps (pivot p z) := by
  intro i j he
  refine Rings.adj_of_disjoint p.right.den (ray_disjoint p.left.den
    (Rings.disjoint_of_adj he) ?_ _)
  rw [mul_comm p.n,p.gap]; omega

def timing (z : ℕ) (i : Site p) := phase 1 (-p.n:Site p) z i

theorem pivot_eq (z : ℕ) (i : Site p) :
    (p.q:Color p)*pivot p z i = z+(timing z i).val := by
  have he : -(p.n:Site p)*i.val-↑(p.n+z) = timing z i := by
    rw [ZMod.natCast_zmod_val,Nat.cast_add,timing,phase,Nat.cast_one,mul_one]; abel
  rw [pivot,ray,← Nat.cast_mul,scale_wait,he]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]

theorem rotation (p : Band) (z : ℕ) (i : Site p) :
    pivot p (z+p.n) i = pivot p z (i+1) := by
  have he : timing (z+p.n) i = timing z (i+1) := by
    unfold timing phase; push_cast; ring
  apply p.sec
  dsimp only
  rw [pivot_eq,pivot_eq,he,Nat.cast_add,ZMod.natCast_self,add_zero]

theorem lap (p : Band) (z : ℕ) (i : Site p) :
    pivot p (z+p.q) i = pivot p z i + 1 := by
  have ht : timing (z+p.q) i = timing z i := by
    rw [timing,timing,phase,phase,Nat.cast_add,ZMod.natCast_self,add_zero]
  apply p.sec
  dsimp only
  rw [pivot_eq,mul_add,pivot_eq,ht,Nat.cast_add,mul_one,add_right_comm]

theorem pivot_laps (p : Band) (z n : ℕ) (i : Site p) :
    pivot p (z+n*p.q) i = pivot p z i + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← add_assoc,lap,ih,Nat.cast_succ,add_assoc]

theorem closed (p : Band) (z : ℕ) (i : Site p) :
    pivot p (z+p.q*p.n) i = pivot p z i := by
  rw [mul_comm p.q,pivot_laps,ZMod.natCast_self,add_zero]

end FracDenom.Orbit
