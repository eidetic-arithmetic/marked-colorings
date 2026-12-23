/-
All the small lists can simultaneously gain one name at zero.
-/
import FracDenom.OrbitBudget

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}


def extraOffer (p : Band) (s : ℕ) : Finset (ZMod (budget p s)) := arc (s+1) 0

theorem full_extraOffer (p : Band) (s : ℕ) : (extraOffer p s).card = s+1 :=
  arc_card (by have := wide p s; omega) _

theorem proper_extraOffer (hs : s < p.m) (hy : Near (0 : Color p) y) :
    Disjoint (extraOffer p s) (offer p s y) := by
  obtain ⟨hl,hr⟩ := ends_apart p.right.den (Rings.disjoint_of_adj hy) (by simp)
  simp only [ZMod.val_zero,zero_add] at hl hr
  have hn := NeZero.pos p.n
  have hi := incline hs
  have ht := scale_bounds hn (budget p s) 0 y.val
  have h₁ : s < scale p.n (budget p s) 0 y.val := by
    have := Nat.mul_le_mul_left (budget p s) hl
    exact lt_of_mul_lt_mul_left (by omega : p.n*s < p.n*scale p.n (budget p s) 0 y.val)
      (Nat.zero_le _)
  have h₂ : scale p.n (budget p s) 0 y.val + s ≤ budget p s := by
    have ht := scale_rise hn hi.le (show y.val+p.m ≤ 0+p.n by omega) 0
    rwa [scale_shift hn,scale_start hn,zero_add] at ht
  rw [Finset.disjoint_left]
  intro v hv he
  obtain ⟨k,hk,rfl⟩ := mem_arc.mp hv
  obtain ⟨l,hll,eq⟩ := mem_arc.mp he
  rw [zero_add,ray,← Nat.cast_add] at eq
  have := Rings.cast_eq (by omega) (by omega) eq
  omega

def basepoint (p : Band) : Site p → Color p := ray p.q p.n 0

theorem basepoint_zero (p : Band) : basepoint p 0 = 0 := by
  rw [basepoint,ray,ZMod.val_zero,scale_start (NeZero.pos _),Nat.cast_zero]

theorem basepoint_maps (p : Band) : Maps (basepoint p) :=
  fun _ _ e => Rings.adj_of_disjoint p.right.den
    (ray_disjoint p.left.den (Rings.disjoint_of_adj e)
      (show p.q*p.m ≤ p.n*p.h by rw [mul_comm p.n,p.gap]; omega) 0)

end FracDenom.Orbit
