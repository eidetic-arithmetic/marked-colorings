/-
The integer points in the dilations of a pair of neighboring
fractions are in bijection with the representations by their
denominators. This remains true on the selected multiples after
scaling both denominators by g.
-/
import FracDenom.CeilGraph

namespace FracDenom.Rounded

variable {g u v a b k m z A C : ℕ}

structure Neighbors (u v a b : ℕ) : Prop where
  left : 0 < u
  right : 0 < v
  low : a ≤ u
  high : b ≤ v
  unit : u*b = v*a+1

theorem neighbors (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) :
    ∃ a b, Neighbors u v a b := by
  by_cases e : v = 1
  · subst v
    exact ⟨u-1,1,hu,by decide,by omega,le_rfl,by omega⟩
  obtain ⟨b,hb,f⟩ := Nat.exists_mul_mod_eq_one_of_coprime h (by omega)
  have t := Nat.div_add_mod (u*b) v
  rw [f] at t
  refine ⟨u*b/v,b,hu,hv,?_,hb.le,t.symm⟩
  have g := Nat.mul_le_mul_left u hb.le
  rw [mul_comm u v] at g
  exact Nat.le_of_mul_le_mul_left (by omega) hv

def Generated (u v m : ℕ) := ∃ A C : ℕ, m = u*A + v*C

def block (hg : 0 < g) : Band := ⟨g,1,1,hg,le_rfl,by omega⟩

def free : Band := ⟨1,0,3,by decide,by decide,by decide⟩

theorem free_fits (m : ℕ) : free.fits m := ⟨0,by simp [Band.atScale,free]⟩

theorem block_iff (hg : 0 < g) : (block hg).fits m ↔ g ∣ m := by
  simp only [Band.fits,Band.atScale,block,one_mul,← le_antisymm_iff]
  rfl

def Neighbors.band (h : Neighbors u v a b) (hg : 0 < g) : Band :=
  ⟨g*(u*v),v*a,u*b,Nat.mul_pos hg (Nat.mul_pos h.left h.right),by rw [h.unit]; omega,by
    have e := Nat.mul_le_mul_left u h.high
    have f := Nat.le_mul_of_pos_left (u*v) hg
    omega⟩

theorem Neighbors.atScale (h : Neighbors u v a b) (hg : 0 < g) :
    (h.band hg).atScale (g*k) z ↔ a*k ≤ u*z ∧ v*z ≤ b*k := by
  change v*a*(g*k) ≤ g*(u*v)*z ∧ g*(u*v)*z ≤ u*b*(g*k) ↔ _
  have e : g*(u*v)*z = g*v*(u*z) := by ring
  have f : g*(u*v)*z = g*u*(v*z) := by ring
  rw [show v*a*(g*k) = g*v*(a*k) by ring,show u*b*(g*k) = g*u*(b*k) by ring]
  exact and_congr (by rw [e,mul_le_mul_iff_right₀ (Nat.mul_pos hg h.right)])
    (by rw [f,mul_le_mul_iff_right₀ (Nat.mul_pos hg h.left)])

theorem Neighbors.encode (h : Neighbors u v a b) (e : k = u*A+v*C) (w : z = a*A+b*C) :
    b*k = v*z+A ∧ u*z = a*k+C := by
  subst k z
  constructor
  · linarith only [congrArg (· * A) h.unit]
  linarith only [congrArg (· * C) h.unit]

theorem Neighbors.decode (h : Neighbors u v a b) (w : a*k ≤ u*z ∧ v*z ≤ b*k) :
    k = u*(b*k-v*z)+v*(u*z-a*k) ∧ z = a*(b*k-v*z)+b*(u*z-a*k) := by
  have e := Nat.sub_add_cancel w.1
  have f := Nat.sub_add_cancel w.2
  constructor
  · linarith only [congrArg (u * ·) f,congrArg (v * ·) e,congrArg (· * k) h.unit]
  linarith only [congrArg (a * ·) f,congrArg (b * ·) e,congrArg (· * z) h.unit]

theorem Neighbors.fits (h : Neighbors u v a b) (hg : 0 < g) :
    (h.band hg).fits (g*k) ↔ Generated u v k := by
  constructor
  · rintro ⟨z,f⟩
    exact ⟨_,_,(h.decode ((h.atScale hg).mp f)).1⟩
  rintro ⟨A,C,e⟩
  have f := h.encode e (rfl : a*A+b*C = _)
  exact ⟨a*A+b*C,(h.atScale hg).mpr (by omega)⟩

end FracDenom.Rounded
