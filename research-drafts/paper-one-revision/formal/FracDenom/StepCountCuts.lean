/-
Finite arithmetic bounds for steps whose product exceeds the divisor in their row.
-/
import FracDenom.StepCountTable

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def Above (B n : ℕ) :=
  ∀ (r : Fin (2*B)) (j : Fin B), 2 ≤ r.val → 0 < j.val → r.val+2*j.val < 2*B →
    B < r.val*j.val → r.val*j.val < n ∧
    ((r.val-2)/2+(j.val-1))*B*(r.val*j.val) ≤ n*(r.val*j.val-B)

def Direct (B d : ℕ) :=
  ∀ (r : Fin (2*B)) (j : Fin B), 2 ≤ r.val → 0 < j.val → r.val+2*j.val < 2*B →
    B < r.val*j.val → r.val*j.val < d ∧ estimate d r.val j.val ≤ target d B

instance (B n : ℕ) : Decidable (Above B n) := by unfold Above; infer_instance
instance (B d : ℕ) : Decidable (Direct B d) := by unfold Direct; infer_instance

theorem Above.direct (h : Above B n) (hn : n ≤ d) (hB : 0 < B) : Direct B d := by
  intro r j hr hj hc hv
  obtain ⟨ht,hu⟩ := h r j hr hj hc hv
  exact ⟨ht.trans_le hn,(estimate_le hB hv (hu.trans (Nat.mul_le_mul_right _ hn))).trans
    (baseline ..)⟩

theorem cut2 : Above 2 0 := by decide +kernel
theorem cut3 : Above 3 0 := by decide +kernel
theorem cut4 : Above 4 20 := by decide +kernel
theorem cut5 : Above 5 60 := by decide +kernel
theorem cut7 : Above 7 168 := by decide +kernel
theorem cut8 : Above 8 216 := by decide +kernel

theorem small4 : Direct 4 12 := by decide +kernel
theorem small5 : Direct 5 18 ∧ Direct 5 42 ∧ Direct 5 54 := by decide +kernel
theorem small7 : Direct 7 150 := by decide +kernel
theorem small8 : Direct 8 210 := by decide +kernel

theorem bulk (hd : 0 < d) (h₁ : d ≠ 6) (h₂ : d ≠ 30) (h₃ : d ≠ 90) :
    Direct (level d) d := by
  rcases levels d with ⟨h,-⟩|⟨h,-⟩|⟨h,hv,ht⟩|⟨h,hv,ht⟩|⟨h,hv,-⟩|⟨h,hv⟩ <;> rw [h]
  · exact cut2.direct (by omega) (by decide)
  · exact cut3.direct (by omega) (by decide)
  · by_cases e : d = 12
    · rw [e]; exact small4
    exact cut4.direct (by omega) (by decide)
  · rcases (show d = 18 ∨ d = 42 ∨ d = 54 ∨ 60 ≤ d by omega) with rfl|rfl|rfl|h
    · exact small5.1
    · exact small5.2.1
    · exact small5.2.2
    exact cut5.direct h (by decide)
  · by_cases e : d = 150
    · rw [e]; exact small7
    exact cut7.direct (by omega) (by decide)
  by_cases e : d = 210
  · rw [e]; exact small8
  exact cut8.direct (by omega) (by decide)

end FracDenom.StepCount
