/-
Delete one palette from an initial block. The extra cycle and sums of earlier palettes cover the remaining requirements.
-/
import FracDenom.ClockConverse
import FracDenom.PentagonImplication

open Finset SimpleGraph
namespace FracDenom.OddPal
open Swing Interpolation Rings

variable {h a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

abbrev Layers := Pentagon.Layers

abbrev trial (h b p : ℕ) := graph h (D := fun k : Layers b p => k.val)

theorem failure (hp : 3 ≤ h) (b p : ℕ) :
    ¬ HasFold (trial h b p) (fold h b) (size h b) := by
  classical
  rw [trial,palette_iff hp]
  rintro ⟨i,hi⟩
  rcases mem_insert.mp i.property with he|he
  · change i.val = b at hi; omega
  exact (mem_erase.mp he).1 hi

theorem offered (h : ℕ) (ha : a ≤ p) (he : a ≠ b) :
    HasFold (trial h b p) (fold h a) (size h a) := by
  let i : Layers b p := ⟨a,mem_insert_of_mem (mem_erase.mpr ⟨he,mem_range.mpr (by omega)⟩)⟩
  exact ⟨Name h a,inferInstance,ZMod.card _,⟨readout h _ i⟩⟩

theorem first (hp : 3 ≤ h) (b p : ℕ) : HasFold (trial h b p) (h-2) (period (h-2)) := by
  refine ⟨Extra h,inferInstance,ZMod.card _,⟨⟨fun X => arc (h-2) X.1,?_,?_⟩⟩⟩
  · exact fun _ => arc_card (by unfold period; omega) _
  exact fun _ _ he => (adjacent (by omega : 0 < h-2)).mpr he.2.1

theorem descend {V : Type} {G : SimpleGraph V} (hs : s ≤ t)
    (v : HasFold G t (2*t+n)) : HasFold G s (2*s+n) := by
  induction t,hs using Nat.le_induction with
  | base => exact v
  | succ t _ ih =>
    apply ih
    rw [show 2*(t+1)+n = (2*t+n)+2 by omega] at v
    exact Descent.lower (by omega) v

theorem spare (h : ℕ) (b p : ℕ) :
    HasFold (trial h b p) (fold h b) (size h b+1) := by
  let i : Layers b p := ⟨b+1,mem_insert_self ..⟩
  have hv : HasFold (trial h b p) (fold h (b+1)) (size h (b+1)) :=
    ⟨Name h (b+1),inferInstance,ZMod.card _,⟨readout h _ i⟩⟩
  rw [width] at hv ⊢
  rw [add_assoc]
  exact descend (by unfold fold; rw [Nat.mul_succ]; omega) hv

theorem under (hp : 3 ≤ h) (ha : a ≤ p) :
    HasFold (trial h a p) (fold h a-1) (2*(fold h a-1)+(a+1)) := by
  cases a with
  | zero =>
    rw [show fold h 0-1 = h-2 by simp [fold]; omega]
    exact first hp 0 p
  | succ a =>
    have hv := (offered h (show 0 ≤ p by omega) (show 0 ≠ a+1 by omega)).add
      (offered h (show a ≤ p by omega) (show a ≠ a+1 by omega))
    have he : fold h 0 + fold h a = fold h (a+1)-1 := by
      unfold fold; rw [Nat.mul_succ,mul_zero]; omega
    rw [width,width,show 2*fold h 0+(0+1)+(2*fold h a+(a+1)) =
      2*(fold h 0+fold h a)+(a+1+1) by omega,he] at hv
    exact hv

end FracDenom.OddPal
