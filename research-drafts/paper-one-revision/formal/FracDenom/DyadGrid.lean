/-
The congruence that chooses the two digit strings. The same proof
handles a dyadic refinement of any reduced price.
-/
import FracDenom.DyadBits

namespace FracDenom.Dyad

variable {s r x t w : ℕ}

def Grid (s r w : ℕ) := ∀ d, ∃ j < s, s ∣ w*d + r*j

theorem Grid.of_coprime (hs : 0 < s) (hr : Nat.Coprime s r) (w : ℕ) : Grid s r w := by
  intro d
  let m := w*d
  obtain ⟨j,hj,he⟩ := Nat.exists_mul_mod_eq_of_coprime (s*m-m) hr.symm hs.ne'
  refine ⟨j,hj,?_⟩
  change s ∣ m+r*j
  have hm : m ≤ s*m := by simpa using Nat.mul_le_mul_right m hs
  have hh : Nat.ModEq s (r*j) (s*m-m) := he
  have h := hh.add_left m
  rw [Nat.add_sub_of_le hm] at h
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))

theorem Grid.scale {d w' : ℕ} (h : Grid s r w) (hd : 0 < d) (hw : w' = w*d) :
    Grid (s*d) (r*d) w' := by
  intro x
  obtain ⟨j,hj,i,hi⟩ := h x
  refine ⟨j,hj.trans_le (by simpa using Nat.mul_le_mul_left s hd),i,?_⟩
  rw [hw]
  linarith only [congrArg (fun z => z*d) hi]

theorem Grid.find (h : Grid s r w) (hs : 0 < s) (hw : r*s ≤ w) (hsw : s ≤ w)
    (hl : 5*s ≤ x+40*r) (hu : x+40*r ≤ 7*s) :
    ∃ i ≤ w*4, ∃ j ≤ w*4, At s r (w*4) i j x := by
  by_cases ht : x+40*r = 7*s
  · refine ⟨w*4,le_rfl,0,by omega,?_⟩
    unfold At
    rw [ht]
    ring
  let d := x+40*r-5*s
  have hd : d+5*s = x+40*r := by unfold d; omega
  have hd' : d+1 ≤ 2*s := by omega
  obtain ⟨j,hj,u,hu'⟩ := h d
  have hj' := (Nat.mul_le_mul_left r hj.le).trans hw
  refine ⟨2*u,?_,j,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hs
    linarith only [Nat.mul_le_mul_left w hd',hu',hj']
  · omega
  · unfold At
    linarith only [hu',congrArg (fun z => z*w) hd]

theorem interval (h : 44*r ≤ s) (hs : 0 < s) (hw : s*s ≤ 2^t)
    (hg : Grid s r (2^t)) (hl : 5*s ≤ x+40*r) (hu : x+40*r ≤ 7*s) :
    Code (4*s) (4*r) x (111+90*(t+2)) := by
  obtain ⟨i,hi,j,hj,he⟩ := hg.find hs ((Nat.mul_le_mul_right s (by omega : r ≤ s)).trans hw)
    (le_trans (by simpa using Nat.mul_le_mul_left s hs) hw) hl hu
  rw [show 2^t*4 = (2:ℕ)^(t+2) by ring] at hi hj he
  exact bits h hi hj he

end FracDenom.Dyad
