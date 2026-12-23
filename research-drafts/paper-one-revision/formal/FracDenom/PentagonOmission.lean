/-
Omit one odd fold from a finite block. The product of the
remaining odd palettes fits every other strict budget.
-/
import FracDenom.PentagonProjection
import FracDenom.CeilingOdd

open Finset SimpleGraph
namespace FracDenom.Pentagon
open Swing Interpolation Rings

variable {a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

abbrev Layers (b p : ℕ) := ↥(insert (b+1) ((range (p+1)).erase b))

instance (b p : ℕ) : Nonempty (Layers b p) := ⟨⟨_,mem_insert_self ..⟩⟩

abbrev trial (b p : ℕ) := graph (D := fun k : Layers b p => k.val)

theorem failure (b p : ℕ) : ¬ HasFold (trial b p) (fold b) (size b) := by
  classical
  rintro ⟨Ω,_,hn,⟨F⟩⟩
  obtain ⟨i,hi,_⟩ := projection F hn
  rcases mem_insert.mp i.property with he|he
  · change i.val = b at hi; omega
  exact (mem_erase.mp he).1 hi

theorem offered (ha : a ≤ p) (he : a ≠ b) :
    HasFold (trial b p) (fold a) (size a) := by
  let i : Layers b p := ⟨a,mem_insert_of_mem (mem_erase.mpr ⟨he,mem_range.mpr (by omega)⟩)⟩
  exact ⟨Name a,inferInstance,ZMod.card _,
    ⟨⟨fun X => (X i).val,fun X => (X i).property,fun _ _ h => h i⟩⟩⟩

theorem even_offer (ha : a ≤ p) (hz : 0 < a) :
    HasFold (trial b p) (2*a) (5*a+1) := by
  by_cases he : a = b
  · subst b
    have ht := (offered (a := 0) (b := a) (by omega : 0 ≤ p) (by omega)).add
      (offered (a := a-1) (by omega) (by omega))
    unfold fold size at ht
    rwa [show 2*0+1+(2*(a-1)+1) = 2*a by omega,
      show 5*0+3+(5*(a-1)+3) = 5*a+1 by omega] at ht
  exact Descent.lower (by omega) (offered ha he)

theorem fit (hs : s ≤ p) (he : s ≠ fold b) (hn : 5*s < 2*n) :
    HasFold (trial b p) s n := by
  rcases eq_zero_or_pos s with rfl|hz
  · exact HasFold.zero _ _
  unfold fold at he
  rcases Nat.even_or_odd s with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [show a+a=2*a by omega]
    exact (even_offer (by omega : a ≤ p) (by omega)).pad (by omega)
  exact (offered (by omega : a ≤ p) (by omega)).pad (by unfold size; omega)

end FracDenom.Pentagon
