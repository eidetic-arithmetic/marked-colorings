/-
Separate a pair of positions from the sum before or after binding them together.
-/
import FracDenom.MergerBind

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


noncomputable def others (U : Finset X) (x y : X) := (U.erase y).erase x

omit [Fintype I] in
@[simp] theorem mem_others : z ∈ others U x y ↔ z ≠ x ∧ z ≠ y ∧ z ∈ U := by
  simp [others]

omit [Fintype I] in
theorem reconstruct (hx : x ∈ U) (hy : y ∈ U) (h : x ≠ y) :
    insert y (insert x (others U x y)) = U := by
  unfold others
  rw [insert_erase (mem_erase.mpr ⟨h,hx⟩),insert_erase hy]

theorem bind_one (F : (X → I) → Finset Ω) (f : Frame X I) (h : x ≠ y) (σ : Equiv.Perm I) :
    one (joinAt F x y σ) x f = face F (pin f x y σ) {x,y} := by
  unfold one
  rw [face_pin F f x y σ (by simp [h.symm])]
  simp [pair_comm]

theorem bind_other (F : (X → I) → Finset Ω) (f : Frame X I)
    (a : z ≠ x) (b : z ≠ y) (σ : Equiv.Perm I) :
    one (joinAt F x y σ) z f = one F z (pin f x y σ) := by
  unfold one
  rw [face_pin F f x y σ (by simp [b.symm])]
  simp [a.symm]

omit [Fintype I] in
theorem peel_sum (r : X → ℕ) (hx : x ∈ U) (hy : y ∈ U) (h : x ≠ y) :
    ∑ z ∈ U, r z = r x + r y + ∑ z ∈ others U x y, r z := by
  have a := add_sum_erase U r hy
  have b := add_sum_erase (U.erase y) r (mem_erase.mpr ⟨h,hx⟩)
  unfold others
  omega

theorem peel (F : (X → I) → Finset Ω) (f : Frame X I) (hx : x ∈ U) (h : x ≠ y) :
    bill (joinAt F x y (ratio f x y)) f (U.erase y) =
      face F f {x,y} + bill F f (others U x y) := by
  unfold bill others
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨h,hx⟩),bind_one F f h,pin_ratio]
  congr 1
  apply sum_congr rfl
  intro z hz
  obtain ⟨a,b,_⟩ := mem_others.mp hz
  rw [bind_other F f a b,pin_ratio]

end FracDenom.Merger
