/-
Replacing the transversal letter in a single row of a two-block section.
-/
import FracDenom.PanelsSlot

open Finset
namespace FracDenom.Panels

open TwoBlock SwitchRows
open scoped Classical
variable {I X K V : Type} {κ : X → K} {m : K → ℕ} {k l : K}
variable {S T U W : Finset X} {R H : I → Finset X} {A B C D : I → X}
variable {i j r s o : I} {x y z : X}
variable {f : V → X} {e e' : Finset V} {P Q : I → V}

noncomputable def fill (H : I → Finset X) (A B : I → X) (r : I) := H r ∪ {A r,B r}

noncomputable def replaceAt (R : I → Finset X) (A : I → X) (i j : I) :=
  insert (A i) ((R j).erase (A j))

theorem fill_swap (H : I → Finset X) (A B : I → X) : fill H B A = fill H A B :=
  funext fun r => by rw [fill,fill,pair_comm]

theorem fill_restore (a : Path κ k R A) (b : Path κ k R B) :
    fill (rest R A B) A B = R := by
  funext i
  exact sdiff_union_of_subset (by simp [insert_subset_iff,a.mem,b.mem])

theorem fill_change (H : I → Finset X) (A B : I → X) (Z : Finset I) :
    fill H (changeAt A B Z) (changeAt B A Z) = fill H A B := by
  funext r
  by_cases h : r ∈ Z <;> simp [fill,h,pair_comm]

theorem place_edge (H : I → Finset X) (f : V → X) (u v : V) (i : I) :
    place H f i {u,v} = H i ∪ {f u,f v} := by simp [place]

theorem Slot.replaceAt_eq (p : Slot κ m H f) (g : Split P Q) (i j : I) :
    replaceAt (fill H (f ∘ P) (f ∘ Q)) (f ∘ P) i j = place H f j {P i,Q j} := by
  rw [replaceAt,fill,place_edge]
  simp only [Function.comp_apply]
  have n := p.inj.ne (g.gap j j)
  have d := p.outside j (P j)
  ext x
  simp only [mem_insert,mem_singleton,mem_erase,mem_union]
  grind

theorem Slot.board (p : Slot κ m H f) (g : Split P Q) :
    Board κ m (fill H (f ∘ P) (f ∘ Q)) := by
  have q : fill H (f ∘ P) (f ∘ Q) = fun j => place H f j (diag P Q j) :=
    funext fun j => (place_edge H f (P j) (Q j) j).symm
  rw [q]
  exact ⟨fun r => p.panel _ _ (g.matching.card r),
    fun _ _ n => p.disjoint n (g.matching.apart n)⟩

@[simp] theorem read_left (A B : I → X) : letters A B ∘ left I = A := rfl
@[simp] theorem read_right (A B : I → X) : letters A B ∘ right I = B := rfl

theorem map_change (f : V → X) (P Q : I → V) (Z : Finset I) :
    f ∘ changeAt P Q Z = changeAt (f ∘ P) (f ∘ Q) Z := by
  funext i
  by_cases d : i ∈ Z <;> simp [d]

end FracDenom.Panels
