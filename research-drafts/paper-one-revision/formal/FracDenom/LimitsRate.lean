/-
Cross-multiplied rate tests and the exact effect of agreement on a tail.
-/
import FracDenom.LimitsBelow

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings


def Floor (f : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ s, a*s ≤ b*f s

structure Rate (f : ℕ → ℕ) (a b : ℕ) : Prop where
  pos : 0 < b
  floor : Floor f a b
  touch : ∃ t > 0, a*t = b*f t

theorem Rate.best (r : Rate f a b) : ∃ t, Best f t ∧ a*t = b*f t := by
  obtain ⟨t,h,e⟩ := r.touch
  refine ⟨t,⟨h,fun i => Nat.le_of_mul_le_mul_left ?_ r.pos⟩,e⟩
  rw [← mul_assoc,← e,mul_right_comm,mul_comm _ t,mul_left_comm b t]
  exact Nat.mul_le_mul_left _ (r.floor i)

theorem Rate.compare (r : Rate f a b) (e : Floor f p q) : p*b ≤ q*a := by
  obtain ⟨t,h,h'⟩ := r.touch
  apply Nat.le_of_mul_le_mul_right _ h
  rw [mul_assoc,mul_assoc,h',mul_left_comm p,mul_left_comm q]
  exact Nat.mul_le_mul_left _ (e t)

theorem Rate.least (r : Rate f a b) (h : p*b ≤ q*a) : Floor f p q := by
  intro t
  have y := Nat.mul_le_mul_right t h
  rw [mul_assoc,mul_left_comm,mul_assoc] at y
  apply Nat.le_of_mul_le_mul_left _ r.pos
  exact y.trans (by rw [mul_left_comm b q]; exact Nat.mul_le_mul_left _ (r.floor t))

theorem best_rate (h : Best f t) : Rate f (f t) t :=
  ⟨h.1,h.2,t,h.1,mul_comm ..⟩

theorem rate (h : Price f) : ∃ a b, Rate f a b := by
  obtain ⟨t,e⟩ := minimum h
  exact ⟨_,_,best_rate e⟩

theorem rate_of_tail (w : PriceSeries f) (r : Rate f a b) (h : f ≤ u)
    (e : Splice.FiniteChange f u) : Rate u a b := by
  obtain ⟨t,p,d⟩ := r.touch
  obtain ⟨N,k⟩ := e
  let j := N+1
  have l : N ≤ j*t := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ p)
  have F : Floor u a b := fun i => (r.floor i).trans (Nat.mul_le_mul_left _ (h i))
  refine ⟨r.pos,F,j*t,Nat.mul_pos (Nat.succ_pos _) p,(F _).antisymm ?_⟩
  rw [k _ l,mul_left_comm a j,d,mul_left_comm j b]
  have i := Nat.mul_le_mul_left b (w.mult_le j t)
  exact i

theorem global_of_forces (h : LocalPrice f) (e : Forces f) : Price f := by
  obtain ⟨L,hL⟩ := e
  have j := hL _ (price f L) (fun t ht h => fits _ _ _ ht (by omega))
  rw [← j.antisymm (agrees h L)]
  exact price ..

theorem missed (h : LocalPrice f) (e : ¬∃ q, Best f q) (ht : 0 < t) :
    2*t < f t := by
  apply strict _ e ht
  intro s
  by_contra! k
  exact e (minimum (global_of_forces h (low k)))

theorem local_prefix (h : LocalPrice f) (L : ℕ) :
    ∃ g, Price g ∧ f ≤ g ∧ ∀ t ≤ L, g t = f t :=
  ⟨_,price _ L,agrees h L,fun _ ht => entry h (by omega)⟩

end FracDenom.Limits
