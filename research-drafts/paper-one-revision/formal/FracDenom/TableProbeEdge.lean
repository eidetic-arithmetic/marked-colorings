/-
One fixed readout edge. Each data edge chooses one fold on
which inserting the readout costs a name. Any subset of the
first L folds is programmable on the same graph.
-/
import FracDenom.TableBoolean

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Critical Diagram

abbrev Slot (L : ℕ) := {s // s ∈ Icc 1 L}

variable {V : Type} {L p : ℕ}

def chosen (L : ℕ) (s : ℕ) (A : Finset (Option (Slot L))) :=
  none ∈ A ∧ ∃ i : Slot L, i.val = s ∧ some i ∈ A

def program (L : ℕ) (E : Finset ℕ) : Finset (Option (Slot L)) :=
  (univ.filter fun i : Slot L => i.val ∈ E).image some

theorem selected_bit (E : Finset ℕ) (he : E ⊆ Icc 1 L) (s : ℕ) :
    (s ∈ Icc 1 L ∧ chosen L s (insert none (program L E))) ↔ s ∈ E := by
  constructor
  · rintro ⟨_,_,i,rfl,hi⟩
    simpa [program] using hi
  intro hs
  exact ⟨he hs,mem_insert_self ..,⟨s,he hs⟩,rfl,mem_insert_of_mem
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hs⟩))⟩

theorem readout [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {e : Option (Slot L) → V × V} (h : Scores G e p L (chosen L)) (E : Finset ℕ)
    (he : E ⊆ Icc 1 L) (s : ℕ) :
    let H := Diagram.select G e (program L E)
    foldPrice H s = budget p L s ∧
      foldPrice (H ⊔ edge (e none).1 (e none).2) s = budget p L s + if s ∈ E then 1 else 0 := by
  dsimp only
  rw [← select_insert,(h _).2.2,(h _).2.2,selected_bit E he,bit_of (s ∈ E)]
  simp [bit,chosen,program]

theorem program_mono (L : ℕ) (s : ℕ) : Monotone (chosen L s) := by
  rintro A B h ⟨ha,i,he,hi⟩
  exact ⟨h ha,i,he,h hi⟩

end FracDenom.Interpolation
