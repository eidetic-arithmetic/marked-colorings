/-
An order-only bound for the beginning of the final affine regime.
It applies simultaneously to all multiples of the least period.
-/
import FracDenom.PricePeriod

open SimpleGraph
namespace FracDenom
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s q M d T w : ℕ}

def priceBound (N : ℕ) := (2^N+1)*N^N

lemma atomBound_pos {N : ℕ} (h : 0 < N) : 0 < atomBound N :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.sqrt_pos.mpr (pow_pos h _))

lemma priceBound_le {N : ℕ} (hq : q^2 ≤ N^N) :
    (q-1)*(atomBound N-1) ≤ priceBound N := by
  have he : q ≤ LPBasis.rayBound N := Nat.le_sqrt.mpr (by simpa [sq] using hq)
  apply le_trans (Nat.mul_le_mul ((Nat.sub_le q 1).trans he) (Nat.sub_le (atomBound N) 1))
  rw [atomBound,mul_left_comm,priceBound]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le ..)

theorem Shifts.later {p : ℕ → ℕ} {L : ℕ} (h : Shifts p T d w) (hl : T ≤ L) :
    Shifts p L d w := fun _ hs => h _ (hl.trans hs)

namespace foldPrice

/-- Every shift in the eventual regime already works by this bound.
A shift can be tested in finitely many prices via the conductor. -/
theorem all_periods (a : V) (G : SimpleGraph V) (d : ℕ) :
    (∃ T w, Shifts (foldPrice G) T d w) ↔
      tightGcd G ∣ d ∧ ∃ w : ℕ, (w : ℝ) = fracChromaticNumber G * d ∧
        Shifts (foldPrice G) (priceBound (Fintype.card V)) d w := by
  refine ⟨fun ⟨_,_,h⟩ => ?_,fun ⟨_,w,_,he⟩ => ⟨_,w,he⟩⟩
  obtain ⟨q,hq,ht,hb⟩ := small_tight_fold G
  have hd := (necessary h).2
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  exact ⟨hd,shift_of_dvd hq ht
    ((at_period hq ht (atomBound_pos hn) (pieces a G)).later (priceBound_le hb)) hd⟩

theorem by_size (a : V) (G : SimpleGraph V) (d : ℕ) :
    (∃ w, Shifts (foldPrice G) (priceBound (Fintype.card V)) d w) ↔ tightGcd G ∣ d := by
  refine ⟨fun ⟨_,h⟩ => (necessary h).2,fun hd => ?_⟩
  obtain ⟨q,hq,ht,hb⟩ := small_tight_fold G
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  obtain ⟨w,hw⟩ := (least_period hq ht (atomBound_pos hn) (pieces a G) d).mpr hd
  exact ⟨w,hw.later (priceBound_le hb)⟩

theorem tight_by_size (a : V) (hs : priceBound (Fintype.card V) ≤ s) :
    TightFold G s ↔ tightGcd G ∣ s := by
  obtain ⟨q,hq,ht,hb⟩ := small_tight_fold G
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  exact conductor hq ht (atomBound_pos hn) (pieces a G) ((priceBound_le hb).trans hs)

omit [Fintype V] [DecidableEq V] in
/-- One finite block decides any candidate affine recursion. -/
theorem check_shift (hq : 0 < q) (h : Shifts (foldPrice G) T q (foldPrice G q))
    (k d w : ℕ) :
    Shifts (foldPrice G) k d w ↔ ∀ s, k ≤ s → s < max k T + q →
      foldPrice G (s+d) = foldPrice G s + w := by
  refine ⟨fun h _ he _ => h _ he,fun h' s hs => ?_⟩
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hl : s < max k T + q
    · exact h' _ hs hl
    have he := ih (s-q) (by omega) (by omega)
    have h1 := h (s-q) (by omega)
    have h2 := h (s-q+d) (by omega)
    rw [show s-q+q=s by omega] at h1
    rw [show s-q+d+q=s+d by omega] at h2
    omega

end foldPrice
end FracDenom
