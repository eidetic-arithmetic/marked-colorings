/-
At the maximum fractional rate even the prices beyond the independent interval are uniquely determined.
-/
import FracDenom.AllCeilingsInterval

open Finset SimpleGraph
namespace FracDenom.AllCeilings

open Rings Swing Interpolation CeilingTests
variable {P d c r n t s h q k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}

theorem upper_ratio (hl : 0 < L) (hc : 2 ≤ c) : Ratio (c*L+1) L := by
  have := Nat.mul_le_mul_right L hc
  exact ⟨hl,by omega,by simp⟩

theorem upper_tests (hl : 0 < L) (hc : 2 ≤ c) (hb : 2 ≤ L → 3 ≤ c) :
    Universal (roundUp (c*L+1) L) (Icc 1 L) := by
  rw [interval_iff (upper_ratio hl hc) Nat.one_pos hl rfl hl,one_mul]
  rcases eq_or_lt_of_le (show 1 ≤ L from hl) with v|v
  · subst L; omega
  have := Nat.mul_le_mul_right L (hb v)
  omega

theorem upper_initial (hl : 0 < L) (c : ℕ) (hs : 0 < s) (hu : s ≤ L) :
    roundUp (c*L+1) L s = c*s+1 :=
  initial hl Nat.one_pos rfl hs (by simpa)

theorem extend_cap (hf : Price f) (hl : 0 < L)
    (hw : ∀ s, 0 < s → s ≤ L → f s ≤ c*s+1) (s : ℕ) : f s ≤ roundUp (c*L+1) L s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases e : s ≤ L
    · rcases eq_zero_or_pos s with rfl|hs
      · obtain ⟨V,j,G,hg⟩ := hf
        rw [← hg,(foldPrice.series G).zero]
        exact Nat.zero_le _
      rw [upper_initial hl _ hs e]
      exact hw s hs e
    have ha := hf.subadd L (s-L)
    rw [Nat.add_sub_of_le (by omega)] at ha
    have hb := ih (s-L) (by omega)
    have ht := hw L hl le_rfl
    have hw := rounded_add hl (c*L+1) 1 (s-L)
    rw [mul_one,mul_one,Nat.add_sub_of_le (by omega)] at hw
    exact ha.trans ((Nat.add_le_add ht hb).trans_eq hw.symm)

theorem dominates (hu : Universal f (Icc 1 L)) (hl : 0 < L) (hk : f 1 = c+1) (s : ℕ) :
    f s ≤ roundUp (c*L+1) L s :=
  extend_cap ((Low.criterion ..).mp hu).2.1 hl (fun _ => cap hu hk) s

theorem rigidity (hu : Universal f (Icc 1 L)) (hl : 0 < L) (hk : f 1 = c+1)
    (he : ∀ s, (c*L+1)*s ≤ L*f s) : f = roundUp (c*L+1) L :=
  funext fun s => le_antisymm (dominates hu hl hk s) ((rounded hl).mpr (he s))

theorem maximum_loose (hd : 0 < d) (hc : 3 ≤ c) :
    Ratio (c*d+1) d ∧ Universal (roundUp (c*d+1) d) (Icc 1 d) ∧
      ∀ P, Ratio P d → ∀ E, Universal (roundUp P d) E → d ∉ E → E.card ≤ d-1 := by
  refine ⟨upper_ratio hd (by omega),upper_tests hd (by omega) (fun _ => hc),?_⟩
  intro P u E he hn
  have h : E ⊆ Ico 1 d := by
    intro t ht
    have hv := (classify u).mp he t ht
    exact mem_Ico.mpr ⟨hv.1,lt_of_le_of_ne hv.2.1 fun e => hn (e ▸ ht)⟩
  simpa using card_le_card h

end FracDenom.AllCeilings
