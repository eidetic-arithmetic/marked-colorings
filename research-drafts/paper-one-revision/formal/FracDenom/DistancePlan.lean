/-
At the recurrence step and all its multiples the rounded
triangle implies an unrounded one. This is where the two
rounding corrections can be omitted on a whole progression.
-/
import FracDenom.DistanceCap

namespace FracDenom.Distance
open Changes

variable {q D u v s : ℕ} {a b : ℕ → ℕ}

theorem Plan.rate (h : Plan D q a b) : left D * a q + right D * b q ≤ q := by
  let k := left D + right D + 1
  have hu := h.triangle (q*k)
  rw [h.schedule.first.mul,h.schedule.second.mul,need,need,← mul_assoc,← mul_assoc] at hu
  by_contra! he
  have ha := Nat.mul_le_mul_right k (Nat.succ_le_of_lt he)
  rw [Nat.succ_mul,add_mul] at ha
  unfold k at *
  omega

def target (q u : ℕ) (a : ℕ → ℕ) (s : ℕ) :=
  if q*2 ∣ s then u*a s else need u (a s)

theorem target_ceil (hu : 0 < u) (q : ℕ) (a : ℕ → ℕ) (s e : ℕ) :
    target q u a s ≤ u*e ↔ a s ≤ e := by
  unfold target
  split
  · exact mul_le_mul_iff_right₀ hu
  exact need_exact hu

theorem target_cap (h : Plan D q a b) (s : ℕ) :
    target q (left D) a s + target q (right D) b s ≤ s := by
  unfold target
  split
  · rename_i e
    obtain ⟨k,rfl⟩ := dvd_trans (dvd_mul_right q 2) e
    rw [h.schedule.first.mul,h.schedule.second.mul,← mul_assoc,← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ h.rate
  exact h.triangle _

theorem target_next (ha : Line q a) (hu : 0 < u) (hs : q*2 ≤ s) :
    target q u a (s+q*2) = target q u a s + target q u a (q*2) := by
  have hh := (ha.multiple (show 0 < 2 by decide)).next s hs
  simp only [target,Nat.dvd_add_self_right,dvd_refl,ite_true,hh,mul_add]
  split
  · rfl
  by_cases he : a q = 0
  · simp [ha.mul,he]
  have hn : a q ≤ a s := by
    have hm := ha.next (s-q) (by omega)
    rw [show s-q+q = s by omega] at hm
    omega
  have hl := Nat.le_mul_of_pos_right u (show 0 < a s by omega)
  unfold need
  rw [mul_add]
  omega

theorem Plan.targets (h : Plan D q a b) :
    Schedule (q*2) (target q (left D) a) (target q (right D) b) :=
  ⟨Nat.mul_pos h.positive (by decide),target_cap h,
    fun _ => target_next h.schedule.first (bounds h.distance).1,
    fun _ => target_next h.schedule.second (bounds h.distance).2⟩

end FracDenom.Distance
