/-
The least period of the minimum prices, with a uniform bound for both
the transient and the conductor of the tight orders.
-/
import FracDenom.FoldPrice
import FracDenom.PeakPeriod

open SimpleGraph
namespace FracDenom

def Shifts (p : ℕ → ℕ) (T d w : ℕ) : Prop :=
  ∀ s ≥ T, p (s+d) = p s + w

variable {T q M d s k w n : ℕ}

theorem Shifts.iterate {p : ℕ → ℕ} (h : Shifts p T d w) (hs : T ≤ s) (k : ℕ) :
    p (s+k*d) = p s+k*w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc,h _ (by omega),ih,add_assoc]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem TightFold.gcd (h : TightFold G q) : tightGcd G ∣ q :=
  Nat.setGcd_dvd_of_mem (show q ∈ tightScales G from h)

theorem TightFold.times (h : TightFold G q) (k : ℕ) : TightFold G (k*q) := by
  rw [foldPrice.tight_iff,foldPrice.mult h,Nat.cast_mul,foldPrice.tight_iff.mp h,Nat.cast_mul,
    mul_left_comm]

namespace foldPrice

noncomputable def defect (G : SimpleGraph V) (s : ℕ) : ℝ :=
  foldPrice G s - fracChromaticNumber G * s

theorem zero_iff : defect G s = 0 ↔ TightFold G s := sub_eq_zero.trans tight_iff.symm

lemma append (ht : TightFold G d) (s : ℕ) : defect G (s+d) ≤ defect G s := by
  have he : (foldPrice G (s+d) : ℝ) ≤ foldPrice G s + (foldPrice G d : ℝ) :=
    by exact_mod_cast (series G).add s d
  rw [tight_iff.mp ht] at he
  simp only [defect,Nat.cast_add,mul_add]
  linarith

theorem at_period (hq : 0 < q) (ht : TightFold G q) (hM : 0 < M)
    (hb : PriceSeries.Pieces (foldPrice G) M) :
    Shifts (foldPrice G) ((q-1)*(M-1)) q (foldPrice G q) :=
  fun _ hs => (series G).step hb hq hM (lower G) (tight_iff.mp ht) hs

lemma cycle (ht : TightFold G q) (h : Shifts (foldPrice G) T q (foldPrice G q))
    (hs : T ≤ s) (k : ℕ) : defect G (s+k*q) = defect G s := by
  unfold defect
  rw [h.iterate hs,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,tight_iff.mp ht]
  ring

theorem same_defect (hq : 0 < q) (ht : TightFold G q)
    (h : Shifts (foldPrice G) T q (foldPrice G q)) (hs : T ≤ s)
    (hd : tightGcd G ∣ d) : defect G (s+d) = defect G s := by
  obtain ⟨B,hB⟩ := tight_eventually G
  let k := B+d
  have hl : B+d ≤ k*q := Nat.le_mul_of_pos_right k hq
  have hv : tightGcd G ∣ k*q := ht.gcd.trans (dvd_mul_left _ _)
  apply le_antisymm
  · have he := append (hB (d+k*q) (by omega) (dvd_add hd hv)) s
    rw [← add_assoc,cycle ht h (show T ≤ s+d by omega)] at he
    exact he
  · have he := append (hB (k*q-d) (by omega) (Nat.dvd_sub hv hd)) (s+d)
    rw [show s+d+(k*q-d) = s+k*q by omega,cycle ht h hs] at he
    exact he

lemma real_eq (h : defect G (s+d) = defect G s) :
    (foldPrice G (s+d) : ℝ) = foldPrice G s + fracChromaticNumber G * d := by
  unfold defect at h
  rw [Nat.cast_add,mul_add] at h
  linarith

theorem shift_of_dvd (hq : 0 < q) (ht : TightFold G q)
    (h : Shifts (foldPrice G) T q (foldPrice G q)) (hd : tightGcd G ∣ d) :
    ∃ w : ℕ, (w : ℝ) = fracChromaticNumber G * d ∧ Shifts (foldPrice G) T d w := by
  have he := fun s hs => real_eq (same_defect hq ht h (s := s) hs hd)
  have hne : 0 ≤ fracChromaticNumber G * d := by
    apply nonneg_of_mul_nonneg_left _ (show (0 : ℝ) < q by positivity)
    rw [mul_right_comm,← tight_iff.mp ht]
    positivity
  have hl : foldPrice G T ≤ foldPrice G (T+d) := by
    have := he T le_rfl
    exact_mod_cast (show (foldPrice G T : ℝ) ≤ foldPrice G (T+d) by linarith)
  let w := foldPrice G (T+d)-foldPrice G T
  have hw : (w : ℝ) = fracChromaticNumber G * d := by
    unfold w
    rw [Nat.cast_sub hl,he T le_rfl,add_sub_cancel_left]
  refine ⟨w,hw,fun s hs => ?_⟩
  have e := he s hs
  rw [← hw] at e
  exact_mod_cast e

theorem necessary (h : Shifts (foldPrice G) T d w) :
    (w : ℝ) = fracChromaticNumber G * d ∧ tightGcd G ∣ d := by
  obtain ⟨q,hq,ht,-⟩ := small_tight_fold G
  let t := T*q
  have he : T ≤ t := Nat.le_mul_of_pos_right T hq
  have h1 : TightFold G t := ht.times T
  have h2 : TightFold G (t+q*d) := h1.add (by rw [mul_comm]; exact ht.times _)
  have h3 := tight_iff.mp h2
  rw [h.iterate he,Nat.cast_add,tight_iff.mp h1,Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at h3
  unfold t at h3
  push_cast at h3
  have hw : (w : ℝ) = fracChromaticNumber G * d := by
    apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by positivity)
    linarith
  have hd : TightFold G (t+d) := by
    rw [tight_iff,h _ he,Nat.cast_add,tight_iff.mp h1,hw,Nat.cast_add,mul_add]
  exact ⟨hw,(Nat.dvd_add_right h1.gcd).mp hd.gcd⟩

theorem least_period (hq : 0 < q) (ht : TightFold G q) (hM : 0 < M)
    (hb : PriceSeries.Pieces (foldPrice G) M) (d : ℕ) :
    (∃ w, Shifts (foldPrice G) ((q-1)*(M-1)) d w) ↔
      tightGcd G ∣ d := by
  refine ⟨fun ⟨_,h⟩ => (necessary h).2,fun hd => ?_⟩
  obtain ⟨w,-,hw⟩ := shift_of_dvd hq ht (at_period hq ht hM hb) hd
  exact ⟨w,hw⟩

theorem conductor (hq : 0 < q) (ht : TightFold G q) (hM : 0 < M)
    (hb : PriceSeries.Pieces (foldPrice G) M) (hs : (q-1)*(M-1) ≤ s) :
    TightFold G s ↔ tightGcd G ∣ s := by
  refine ⟨TightFold.gcd,fun hd => ?_⟩
  have he := same_defect hq ht (at_period hq ht hM hb) hs
    (show tightGcd G ∣ s*q - s from Nat.dvd_sub (hd.trans (dvd_mul_right _ _)) hd)
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right s hq)] at he
  exact zero_iff.mp (he.symm.trans (zero_iff.mpr (ht.times s)))

end foldPrice
end FracDenom
