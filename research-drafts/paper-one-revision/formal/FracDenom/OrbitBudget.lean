/-
Strict budgets below the first palette. Consecutive starts can agree in every small test.
-/
import FracDenom.OrbitConverse

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}


def budget (p : Band) (s : ℕ) := p.q*s/p.h + 1

instance (p : Band) (s : ℕ) : NeZero (budget p s) := ⟨Nat.succ_ne_zero _⟩

theorem fits : budget p s ≤ n ↔ p.q*s < p.h*n := by
  rw [mul_comm p.h,← Nat.div_lt_iff_lt_mul p.left.den]
  rfl

theorem tight (p : Band) (s : ℕ) : p.q*s < p.h*budget p s := fits.mp le_rfl

theorem wide (p : Band) (s : ℕ) : 2*s < budget p s := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le p.h)
  rw [← mul_assoc,mul_comm p.h]
  exact (Nat.mul_le_mul_right _ p.left.room.le).trans_lt (tight p s)

theorem early (hs : s < p.m) : budget p s < p.n := by
  have h := Nat.mul_le_mul_left p.q hs
  have he := p.gap
  have := p.right.three
  have hg := p.left.lt
  rw [Nat.mul_succ] at h
  have hm := Nat.mul_sub p.h p.n 1
  rw [mul_one] at hm
  have hl : budget p s ≤ p.n-1 := fits.mpr (by omega)
  omega

theorem incline (hs : s < p.m) : p.n*s < budget p s*p.m := by
  have hv := Nat.mul_le_mul_right p.m (tight p s)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le p.h)
  rw [← mul_assoc,p.gap,Nat.succ_mul,mul_assoc,mul_comm p.m s,← mul_assoc,
    ← mul_assoc]
  rw [Nat.succ_mul] at hv
  omega

def offer (p : Band) (s : ℕ) (x : Color p) : Finset (ZMod (budget p s)) :=
  arc s (ray p.n (budget p s) 0 x)

theorem full_offer (p : Band) (s : ℕ) (x : Color p) : (offer p s x).card = s :=
  arc_card (by have := wide p s; omega) _

theorem proper_offer (hs : s < p.m) (h : Near x y) : Disjoint (offer p s x) (offer p s y) :=
  ray_disjoint p.right.den (Rings.disjoint_of_adj h) (incline hs).le 0

theorem last_offer (hs : s < p.m) : offer p s (-1) = offer p s 0 := by
  have hn := NeZero.pos p.n
  have he := scale_bounds hn (budget p s) 0 (p.n-1)
  have hl := early hs
  have hh := Nat.mul_sub (budget p s) p.n 1
  rw [mul_one,mul_comm _ p.n] at hh
  have eq : scale p.n (budget p s) 0 (p.n-1) = budget p s := by
    apply le_antisymm
    · by_contra! hv
      have := Nat.mul_le_mul_left p.n hv
      rw [Nat.mul_succ] at this
      omega
    by_contra! hv
    have := Nat.mul_le_mul_left p.n hv
    rw [Nat.mul_succ] at this
    omega
  have hv : (-1 : Color p).val = p.n-1 := by
    have ht : (↑(p.n-1) : Color p) = -1 := by
      rw [Nat.cast_sub hn,ZMod.natCast_self,Nat.cast_one,zero_sub]
    rw [← ht,ZMod.val_natCast_of_lt (by omega)]
  simp only [offer,ray,hv,eq,ZMod.natCast_self,ZMod.val_zero,
    scale_start hn,Nat.cast_zero]

end FracDenom.Orbit
