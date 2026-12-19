/-
Removal of any prescribed number of equal-grade blocks.
-/
import FracDenom.StretchReserve
import FracDenom.ExcessRecord

open Finset
namespace FracDenom.Stretch
open Excess LPBasis

variable {R C : Type} [Fintype C] {A : R → C → ℤ} {b : R → ℤ}
    {z : C → ℕ} {o : C} {D E B h W P N : ℕ}

theorem sum_points {I : Type} [Fintype I] {f : I → C → ℕ}
    (hf : ∀ i, Point A b P (f i)) :
    Point A b (Fintype.card I*P) (∑ i, f i) := by
  intro i
  simp only [Finset.sum_apply,Nat.cast_sum,Finset.mul_sum]
  rw [sum_comm]
  simp [fun j => hf j i,mul_assoc]

theorem blocks [Fintype R] (hA : ∀ i j, A i j ^ 2 ≤ 1) (hh : 0 < h)
    (hr : Fintype.card R ≤ h) (hw : Fintype.card C ≤ W)
    (hp : 0 < P) (hd : ∀ i : Fin (rayBound h), Pack.unit i ∣ P)
    (hz : Point A b D z) (he : E + N*P = D)
    (ht : rayBound h ^ 3 + rayBound h * z o + W * rayBound h ≤ E) :
    ∃ u : C → ℕ, ∃ f : Fin N → C → ℕ,
      z = u + ∑ i, f i ∧ u o = z o ∧ Point A b E u ∧
      ∀ i, f i o = 0 ∧ Point A b P (f i) := by
  induction N generalizing z D with
  | zero =>
    simp only [zero_mul,add_zero] at he
    subst D
    exact ⟨z,Fin.elim0,by simp,rfl,hz,fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.succ_mul] at he
    obtain ⟨w,hl,hc,hf⟩ := Pack.block hA hh hr hw hp hd (o := o) hz (by omega)
    have ho : (z-w) o = z o := by simp [hc]
    obtain ⟨u,f,he',hu,ha,hf'⟩ := ih (hz.sub hf (by omega) hl) (by omega) (by rwa [ho])
    refine ⟨u,Fin.cons w f,?_,hu.trans ho,ha,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [add_left_comm,← he',add_tsub_cancel_of_le hl]
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro hc hf
    | succ j => simpa using hf' j

def height (r m : ℕ) := Excess.rows r m + 1
def width (r m : ℕ) := Excess.columns r m + 2
def small (r m : ℕ) := rayBound (height r m)
def buffer (r m : ℕ) := small r m ^ 3 + width r m * small r m
def onset (r m : ℕ) := small r m + buffer r m
def period (r m : ℕ) := 2 * onset r m * (small r m).factorial

variable {r m : ℕ}

theorem small_pos (r m : ℕ) : 0 < small r m := by
  unfold small rayBound height
  exact Nat.sqrt_pos.mpr (by positivity)

theorem period_pos (r m : ℕ) : 0 < period r m :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.add_pos_left (small_pos r m) _)) (Nat.factorial_pos _)

theorem period_even (r m : ℕ) : Even (period r m) := by
  unfold period
  rw [mul_assoc]
  exact even_two_mul _

theorem period_dvd (i : Fin (small r m)) : Pack.unit i ∣ period r m :=
  dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.succ_pos _) i.isLt) _

theorem buffer_le (r m : ℕ) : buffer r m ≤ period r m :=
  ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

end FracDenom.Stretch
