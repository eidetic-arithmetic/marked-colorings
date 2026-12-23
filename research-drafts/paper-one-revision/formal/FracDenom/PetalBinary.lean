/-
After reading t digits backwards from b, the possible residues
are those of the 2^t consecutive integers starting at 2^t b.
Choose a multiple of a in that interval. Both representatives
0 and a terminate the construction.
-/
import FracDenom.PetalMinus

namespace FracDenom.Petal
open Balance Excess Halves

variable {a b r i n t : ℕ}

theorem digit (hb : b < a) (hi : i ≤ 1) (_hr : r < 2^t)
    (h : a ∣ 2^(t+1)*b+(2^t*i+r))
    (ih : ∀ p, p ≤ a → a ∣ 2^t*p+r → Sketch (carry a p) n) :
    Sketch (carry a b) (n+80) := by
  have g : a ∣ 2^t*(2*b+i)+r := by
    rw [show 2^t*(2*b+i)+r = 2^(t+1)*b+(2^t*i+r) by rw [pow_succ]; ring]
    exact h
  have use_prev (p : ℕ) (hp : p < a) (hd : a ∣ 2^t*(p+i)+r) :
      Sketch (carry a p) (n+40) := by
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact (ih p hp.le (by simpa using hd)).grow (by omega)
    exact decrement (ih _ hp hd) hp
  by_cases u : 2*b < a
  · exact (digit_small (use_prev _ u g) u.le).grow (by omega)
  have e : a+(2*b-a) = 2*b := by omega
  have v : a ∣ 2^t*((2*b-a)+i)+r := by
    have hx : 2^t*(2*b+i)+r = 2^t*a+(2^t*((2*b-a)+i)+r) := by
      rw [← add_assoc,← mul_add,← add_assoc,e]
    rw [hx] at g
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp g
  exact (digit_large (use_prev _ (by omega) v) e hb.le).grow (by omega)

theorem binary (hb : b ≤ a) (hr : r < 2^t) (h : a ∣ 2^t*b+r) :
    Sketch (carry a b) (23+80*t) := by
  induction t generalizing b r with
  | zero =>
    have e : r = 0 := by omega
    simp [e] at h
    by_cases u : b = 0
    · subst b; exact (start a).grow (by decide)
    rw [le_antisymm hb (Nat.le_of_dvd (by omega) h)]
    exact last a
  | succ t ih =>
    by_cases hba : b = a
    · subst b; exact (last a).grow (by omega)
    rw [pow_succ'] at hr
    rw [show 23+80*(t+1) = 23+80*t+80 by omega]
    by_cases g : r < 2^t
    · exact digit (i := 0) (by omega) (by decide) g (by simpa using h)
        (fun _ hp hd => ih hp g hd)
    have e : r - 2^t < 2^t := by omega
    exact digit (i := 1) (by omega) (by decide) e
      (by rw [mul_one,Nat.add_sub_of_le (by omega : 2^t ≤ r)]; exact h)
      (fun _ hp hd => ih hp e hd)

theorem carry_any (hb : b ≤ a) (ht : a < 2^t) :
    Sketch (carry a b) (23+80*t) := by
  by_cases ha : a = 0
  · subst a; rw [show b = 0 by omega]; exact (start 0).grow (by omega)
  let x := 2^t*b
  have h : x%a < a := Nat.mod_lt _ (by omega)
  refine binary hb (r := a-x%a) (by omega) ?_
  refine ⟨x/a+1,?_⟩
  rw [mul_add,mul_one]
  change x+(a-x%a) = _
  have := Nat.div_add_mod x a
  omega

end FracDenom.Petal
