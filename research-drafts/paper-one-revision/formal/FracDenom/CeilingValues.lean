/-
Empty tables are the only exception to exact rounding.
Every positive multiple of the denominator remains tight
when all the selected tests are loose.
-/
import FracDenom.CeilingTests

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

variable {V I : Type} [Fintype V] {G : SimpleGraph V} {a : I → V}
    {R : Record (roundUp p k) I}

theorem price (d : Ratio p k) (w : Report G a (roundUp p k) E R) (s : ℕ) :
    foldPrice G s = roundUp p k s + Interpolation.bit (s ∈ E ∧ ∀ X, ¬R s X) := by
  classical
  have hw : Low.Answer G a (roundUp p k) (fun t X => t ∈ E → R t X) :=
    ⟨⟨w.budget,w.extra⟩,w.floor⟩
  refine Mixed.price (g := fun t => roundUp p k t + Interpolation.bit (t ∈ E ∧ ∀ X, ¬R t X))
    hw (minimum d).scale s (Nat.le_add_right ..) ?_ ?_
  · rw [bit_of]; split <;> omega
  rw [bit_of]
  by_cases e : s ∈ E
  · simp [e]
  obtain ⟨X⟩ := palette_nonempty (show s ≤ roundUp p k s by
    have := (minimum d).scale.room s; omega)
  exact iff_of_true ⟨fun _ => X,fun he => (e he).elim⟩ (by simp [e])

theorem Exact.ordinary (c : Exact r h p k E) (hr : 0 < r) :
    roundUp p k 1 = 3 := by
  have h₁ := three c.ratio
  refine (le_antisymm ((rounded c.ratio.den).mpr ?_) h₁)
  have hx := c.close
  rw [mul_one]
  apply Nat.le_of_mul_le_mul_right _ hr
  nlinarith [Nat.mul_le_mul_left k (show 2*r+1 ≤ 3*r by omega)]

theorem Exact.three_color (c : Exact r h p k E) (hr : 1 < r)
    (w : Report G a (roundUp p k) E R) : foldPrice G 1 = 3 := by
  classical
  have hh : 1 ∉ E := fun he => hr.not_ge (c.range _ he).1
  rw [price c.ratio w,bit_of,ite_eq_right (fun h => hh h.1),add_zero]
  exact c.ordinary (by omega)

variable [DecidableEq V]

theorem fraction (d : Ratio p k) (w : Report G a (roundUp p k) E R) :
    fracChromaticNumber G = (p:ℝ)/k := by
  classical
  have hk := d.den
  apply le_antisymm
  · let l := E.sup id + 1
    have hl : 0 < l := Nat.succ_pos _
    have hs : k*l ∉ E := fun e => (Nat.not_succ_le_self (E.sup id))
      ((Nat.le_mul_of_pos_left l hk).trans (le_sup (f := id) e))
    have h : HasFold G (k*l) (p*l) := by
      rw [← foldPrice.le,price d w,bit_of,ite_eq_right (fun h => hs h.1),add_zero,rounded_mul hk]
    apply (h.ratio (Nat.mul_pos hk hl)).trans_eq
    push_cast
    field_simp
  obtain ⟨q,hq,⟨n,hn,he⟩,-⟩ := small_tight_fold G
  have hi : (p:ℝ)*q ≤ (k:ℝ)*n := by exact_mod_cast (rounded hk).mp (w.floor hn)
  rw [he,← mul_assoc] at hi
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact le_of_mul_le_mul_right hi (by positivity)

theorem tight (d : Ratio p k) (w : Report G a (roundUp p k) E R) (s : ℕ) :
    TightFold G s ↔ k ∣ s ∧ ∃ X, s ∈ E → R s X := by
  have he := fraction d w
  rw [← w.fits,← foldPrice.le]
  by_cases h : k ∣ s
  · obtain ⟨j,rfl⟩ := h
    have hu := w.floor (foldPrice.has G (k*j))
    rw [rounded_mul d.den] at hu
    rw [tight_at d he,rounded_mul d.den]
    exact ⟨fun e => ⟨dvd_mul_right ..,e.le⟩,fun h => h.2.antisymm hu⟩
  exact iff_of_false (fun ht => h (multiple d he ht)) (fun e => h e.1)

theorem Exact.values (c : Exact r h p k E) (hr : 0 < r)
    (w : Report G a (roundUp p k) E R) :
    fracChromaticNumber G = (p:ℝ)/k ∧ ∀ s, TightFold G s ↔ k ∣ s := by
  refine ⟨fraction c.ratio w,fun s => ?_⟩
  rw [tight c.ratio w]
  refine ⟨And.left,fun e => ⟨e,?_⟩⟩
  obtain ⟨X⟩ := palette_nonempty (show s ≤ roundUp p k s by
    have := (minimum c.ratio).scale.room s; omega)
  refine ⟨fun _ => X,fun hs => ?_⟩
  have hh := c.range _ hs
  have := Nat.le_of_dvd (hr.trans_le hh.1) e
  omega

end FracDenom.CeilingTests
