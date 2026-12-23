/-
A binary relation on lists of fixed size. Duplicating vertices
in the distance graph gives a test for equality, irrespective
of the positive threshold r.
-/
import FracDenom.TableCore

open Finset
namespace FracDenom.Interpolation

abbrev Palette (n t : ℕ) := {X : Finset (Fin n) // X.card = t}

variable {n t r : ℕ}

@[simp] theorem palette_card (X : Palette n t) : X.val.card = t := X.property

def Apart (r : ℕ) (X Y : Palette n t) := r ≤ (Y.val \ X.val).card

theorem apart_iff (hr : r ≤ t) (X Y : Palette n t) :
    Apart r X Y ↔ (X.val ∩ Y.val).card < t-r+1 := by
  have hh := card_sdiff_add_card_inter Y.val X.val
  rw [inter_comm,Y.property] at hh
  unfold Apart
  omega

theorem distance_core (hn : t+2^t*t*t < n) (hw : 2*t ≤ n) (hr : r ≤ t) (hp : 0 < r)
    {f : Palette n t → Palette n t} (hf : ∀ X Y, Apart r X Y → Apart r (f X) (f Y)) :
    Function.Injective f := by
  let F (X : Finset (Fin n)) := if h : X.card = t then (f ⟨X,h⟩).val else X
  have he (X : Palette n t) : F X.val = (f X).val := by simp [F]
  have h : Preserves univ t (t-r+1) F := by
    constructor
    · intro X hx
      have hc := (mem_powersetCard.mp hx).2
      exact mem_powersetCard.mpr ⟨subset_univ _,by simp [F,hc]⟩
    intro X hx Y hy e
    let x : Palette n t := ⟨X,(mem_powersetCard.mp hx).2⟩
    let y : Palette n t := ⟨Y,(mem_powersetCard.mp hy).2⟩
    change (F x.val ∩ F y.val).card < _
    rw [he,he]
    exact (apart_iff hr _ _).mp (hf x y ((apart_iff hr ..).mpr e))
  have hh := core h (by simpa) (by simp; omega) (by omega) (by omega)
  intro X Y hxy
  exact Subtype.ext (hh (show X.val ∈ univ.powersetCard t by simp)
    (show Y.val ∈ univ.powersetCard t by simp) (by rw [he,he,hxy]))

theorem double (hn : t+2^t*t*t < n) (hw : 2*t ≤ n) (hr : r ≤ t) (hp : 0 < r)
    {f : (Palette n t × Bool) → Palette n t}
    (hf : ∀ X Y, Apart r X.1 Y.1 → Apart r (f X) (f Y)) (x : Palette n t) :
    f (x,false) = f (x,true) := by
  classical
  have h (b : Palette n t → Bool) : Function.Injective (fun X => f (X,b X)) :=
    distance_core hn hw hr hp fun X Y => hf (X,b X) (Y,b Y)
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective (h (fun _ => false)) (f (x,true))
  by_cases e : y = x
  · subst y; exact hy
  have hi := h (fun z => decide (z = x))
  exact (e (hi (by simpa [e] using hy))).elim

end FracDenom.Interpolation
