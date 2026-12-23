/-
One graph for the whole table. The order depends on the number
of generators and the number of bits needed per generator after
taking account of the density in the two-dimensional cone.
-/
import FracDenom.FanSlice

open Finset SimpleGraph
namespace FracDenom.Fan
open Balance PairTable Petal

variable {H N r d : ℕ} {T : Finset Pair}

theorem Input.valid (h : Input H T) : Wide.Valid (span T) := by
  obtain ⟨A,B,C,_,_,_,_,e⟩ := h.parts
  rw [← e]
  exact combine_valid _ _ _

theorem Input.live (h : Input H T) (t : T.Nonempty) : span T ≠ ⊥ := by
  obtain ⟨p,g⟩ := t
  intro e
  have u : p ∈ span T := AddSubmonoid.subset_closure g
  rw [e,AddSubmonoid.mem_bot] at u
  exact (h p g).1.ne' (congrArg Prod.fst u)

theorem reserve (a : H^2 ≤ r*2^d) : H*(H/2^d) ≤ r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans ((pow_two H) ▸ a)

def cost (r d : ℕ) := 63+175*(7019+(40736+402*d)*r)

theorem Input.rule (h : Input H T) (c : #T ≤ r) (a : H^2 ≤ r*2^d) :
    Sketch (front (Wide.rows (span T))) (7019+(40736+402*d)*r) := by
  obtain ⟨A,B,C,f,g,j,q,e⟩ := h.parts
  have p := Wide.start ((f.test d).combine (g.test d) (j.test d))
  rw [e] at p
  apply Scheme.grow _ p
  have i := Nat.mul_le_mul_left (unit d) (q.trans c)
  rw [mul_add,mul_add] at i
  have := reserve a
  unfold budget
  unfold unit at i ⊢
  simp only [add_mul,mul_assoc] at i ⊢
  omega

theorem graph (h : Input H T) (t : T.Nonempty) (c : #T ≤ r) (a : H^2 ≤ r*2^d)
    (v : cost r d ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (x y : Fin N),
      Shows G x y (Wide.rows (span T)) ∧ monoid G x y = span T ∧
      {z | Mass G x y (8/3) z} = convexHull ℝ (rates Wide.num Wide.den T) := by
  have w := h.valid
  obtain ⟨G,x,y,g⟩ := install (h.rule c a) (Wide.live (h.live t) w) (N := N) v
  refine ⟨G,x,y,g,Wide.ident w g,?_⟩
  rw [g.mass,Wide.values_eq w]
  apply rates_closure
  rintro ⟨m,z⟩ f p
  change 3*m = 0 at p
  have l : z ≤ 3*m := w (m,z) f
  exact Prod.ext (show m = 0 by omega) (show z = 0 by omega)

end FracDenom.Fan
