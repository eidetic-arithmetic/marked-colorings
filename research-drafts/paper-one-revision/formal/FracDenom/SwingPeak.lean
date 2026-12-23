/-
A connected component can be given a unique residue of maximum
rounding error. Its slope and maximum error are uniform in the
requested residue. No primality or coprimality is required.
-/
import FracDenom.SwingTest

open Finset
namespace FracDenom.Swing

variable {p r : ℕ}

structure Peak (p r : ℕ) (e : ℕ → ℕ) : Prop where
  price : Price (fun s => 8*p*s + e s)
  small : ∀ s, e s ≤ 2*p
  zero : ∀ s, p ∣ s → e s = 0
  high : ∀ s, e s = 2*p ↔ s%p = r

theorem peak (hr : Away p r) : ∃ e, Peak p r e := by
  obtain ⟨f,hf,he⟩ := hr.list
  let e (s : ℕ) := ∑ i, fee p (f i) s
  have hz : (∑ _i : Fin p, (2 : ℕ)) = 2*p := by simp [mul_comm]
  refine ⟨e,?_,fun s => ?_,fun s h => ?_,fun s => ?_⟩
  · have ht := Price.sum univ (fun i s => 8*s+fee p (f i) s)
      (fun i _ => Price.test (hf i).1 (hf i).2)
    convert ht using 1
    funext s
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    unfold e
    ring
  · exact (sum_le_sum (fun i _ => fee_le p (f i) s)).trans_eq hz
  · exact sum_eq_zero fun i _ => fee_zero h (f i)
  · rw [← he,← hz]
    have h (i : Fin p) (_ : i ∈ univ) : fee p (f i) s ≤ 2 := fee_le ..
    simpa only [mem_univ,forall_true_left,fee_top] using sum_eq_sum_iff_of_le h

end FracDenom.Swing
