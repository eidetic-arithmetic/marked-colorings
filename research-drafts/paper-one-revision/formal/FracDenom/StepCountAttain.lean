/-
Certifying lower bounds by a progression and a few additional eligible indices.
-/
import FracDenom.StepCountUpper

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def Attain (d a n : ℕ) := ∃ E, Loose d a E ∧ E.card = n

def Achievable (d n : ℕ) := ∃ a, Slope d a ∧ Attain d a n

theorem Run.take (h : Run d a r j c u m l) :
    ∃ E, Loose d a E ∧ E.card = m+(if l = 0 then 0 else 1) ∧
      ∀ t ∈ E, u ≤ t ∧ l ≤ err d a t := by
  let N := m+(if l = 0 then 0 else 1)
  let f := fun i : ℕ => u+i*r
  have hi : Function.Injective f :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_right (h.up.trans h.under) (Nat.add_left_cancel he)
  refine ⟨(range N).image f,?_,(card_image_of_injective _ hi).trans (card_range _),?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hv := mem_range.mp hi
    unfold N at hv
    have hu : i ≤ m := by split at hv <;> omega
    obtain ⟨hg,he⟩ := h.point hu
    refine ⟨hg,hg.le.lt_of_ne ?_⟩
    intro hw
    rw [hw,err_last] at he
    by_cases eq : l = 0
    · rw [eq,ite_eq_left rfl] at hv
      have := Nat.mul_pos (by omega : 0 < m-i) h.drop
      omega
    omega
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have hv := mem_range.mp hi
  unfold N at hv
  have he := (h.point (show i ≤ m by split at hv <;> omega)).2
  unfold f
  omega

theorem Run.extras (h : Run d a r j c u m l) (w : Loose d a E)
    (he : ∀ t ∈ E, t < u ∨ err d a t < l) :
    Attain d a (m+(if l = 0 then 0 else 1)+E.card) := by
  obtain ⟨F,hf,hc,hu⟩ := h.take
  have hd : Disjoint F E := Finset.disjoint_left.mpr fun t ht hv => by
    have := hu t ht; have := he t hv; omega
  refine ⟨F ∪ E,?_,by rw [card_union_of_disjoint hd,hc]⟩
  intro t ht
  exact (mem_union.mp ht).elim (hf t) (w t)

theorem Run.alone (h : Run d a r j c u m l) :
    Attain d a (m+(if l = 0 then 0 else 1)) := by
  obtain ⟨E,hw,hc,-⟩ := h.take
  exact ⟨E,hw,hc⟩

end FracDenom.StepCount
