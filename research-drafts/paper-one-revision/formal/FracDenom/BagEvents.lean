/-
Local events add across the split. Common optimality and any
tight coverage propagate separately to both summands.
-/
import FracDenom.BagSplit

open Finset SimpleGraph
namespace FracDenom.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j k : ℕ} {B : V → Finset V} {f g h : FracColoring G}

theorem bag_weight (v : V) (e : BagSum B k i j f g h) :
    (k:ℝ)*f.weight = i*g.weight + j*h.weight := by
  rw [← restrict_total (B := B) f v,← restrict_total (B := B) g v,
    ← restrict_total (B := B) h v,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun S _ => e v S)

theorem bag_test (v : V) (P : Finset V → Prop) [DecidablePred P]
    (u : ∀ S, P S ↔ P (S ∩ B v)) (f : FracColoring G) :
    (∑ S ∈ univ.filter P, f.w S) = ∑ S ∈ univ.filter P, restrict B f v S := by
  unfold restrict
  rw [sum_fib (fun S => S ∩ B v) f.w P]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext S
  simp only [mem_filter,mem_univ,true_and]
  exact u S

theorem BagSum.test (e : BagSum B k i j f g h) (v : V)
    (P : Finset V → Prop) [DecidablePred P] (u : ∀ S, P S ↔ P (S ∩ B v)) :
    (k:ℝ)*(∑ S ∈ univ.filter P, f.w S) =
      i*(∑ S ∈ univ.filter P, g.w S) + j*(∑ S ∈ univ.filter P, h.w S) := by
  rw [bag_test v P u f,bag_test v P u g,bag_test v P u h,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun S _ => e v S)

theorem fixed_sum {x y z : ℝ} (a : z ≤ x) (b : z ≤ y) (hi : 0 < i) (hj : 0 < j)
    (s : k = i+j) (e : (k:ℝ)*z = i*x+j*y) : x = z ∧ y = z := by
  rw [s,Nat.cast_add,add_mul] at e
  constructor
  · exact le_antisymm (le_of_mul_le_mul_left
      (by linarith only [e,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg j : (0:ℝ) ≤ j)]) (by positivity : (0:ℝ) < i)) a
  exact le_antisymm (le_of_mul_le_mul_left
    (by linarith only [e,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg i : (0:ℝ) ≤ i)])
    (by positivity : (0:ℝ) < j)) b

theorem BagSum.opt (e : BagSum B k i j f g h) (hi : 0 < i) (hj : 0 < j)
    (s : k = i+j) (v : V) (p : f.weight = fracChromaticNumber G) :
    g.weight = fracChromaticNumber G ∧ h.weight = fracChromaticNumber G :=
  fixed_sum (fracChromaticNumber_le g) (fracChromaticNumber_le h) hi hj s
    (by rw [← p]; exact bag_weight v e)

theorem BagSum.tight (e : BagSum B k i j f g h) (hi : 0 < i) (hj : 0 < j)
    (s : k = i+j) (v : V) (l : v ∈ B v) (t : f.TightAt v) :
    g.TightAt v ∧ h.TightAt v := by
  have x := e.test v (fun S => v ∈ S) (by simp [l])
  rw [show (∑ S ∈ univ.filter (fun S : Finset V => v ∈ S), f.w S) = 1 from t] at x
  exact fixed_sum (g.cover v) (h.cover v) hi hj s x

end FracDenom.Tree
