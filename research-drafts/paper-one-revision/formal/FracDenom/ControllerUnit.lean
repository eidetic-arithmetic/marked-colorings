/-
The fold is sharp. All the marked weights must be one and unused positions have weight zero.
-/
import FracDenom.ControllerRead

open Finset
namespace FracDenom.Controller

open Witness Merger Majority
open scoped Classical
variable {X I : Type} [Fintype I]
variable {M : Marks X I} {U : Finset X}
variable {x y : X} {v w : X → I} {i j k : I} {f : Frame X I}

variable (r : Design U x M)


noncomputable def basic (x : X) (M : Marks X I) (z : X) := if z ∈ insert x M.src then 1 else 0

omit [Fintype I] in
theorem sum_basic (h : M.src ⊆ U.erase x) (hx : x ∈ U) :
    ∑ z ∈ U, basic x M z = M.src.card+1 := by
  have n : x ∉ M.src := fun a => (mem_erase.mp (h a)).1 rfl
  have e : U.filter (fun z => z ∈ insert x M.src) = insert x M.src := by
    have h' := insert_subset hx (h.trans (erase_subset _ _))
    exact Subset.antisymm (fun _ b => (mem_filter.mp b).2)
      (fun _ b => mem_filter.mpr ⟨h' b,b⟩)
  simp only [basic,sum_boole,Nat.cast_id,e,card_insert_of_notMem n]

variable [Fintype X]

theorem Design.one : peak r.lists x = 1 := by
  obtain ⟨u,hu,z,hz,e⟩ := one_lt_card.mp r.width
  obtain ⟨g,q,_⟩ := separate_marks r.rate M M e
  have a : ¬ SameRow M g := by
    rintro ⟨_,h⟩
    exact q ((h _ hu).trans (h _ hz).symm)
  obtain ⟨f,hf⟩ := reaches r.lists x
  have := below r.lists x g
  rw [r.amount,ite_eq_right a] at this
  rw [r.amount] at hf
  split at hf <;> omega

theorem Design.changes : Changes r.lists x M := by
  have e (f : Frame X I) : Loss r.lists x f ↔ SameRow M f := by
    rw [Loss,r.one,r.amount]
    split
    · exact iff_of_true (by decide) (by assumption)
    exact iff_of_false (by decide) (by assumption)
  refine ⟨⟨fun z => Equiv.swap (M.letter z) r.a,(e _).mpr ⟨r.a,?_⟩⟩,e⟩
  intro z _
  simp [place,loc]

theorem Design.peak_eq (h : y ∈ U) : peak r.lists y = basic x M y := by
  have l (z) (_ : z ∈ U) : basic x M z ≤ peak r.lists z := by
    unfold basic
    split
    next a =>
      rcases mem_insert.mp a with h|h
      · rw [h,r.one]
      exact r.changes.positive r.system h
    exact Nat.zero_le _
  exact ((sum_eq_sum_iff_of_le l).mp
    (le_antisymm (sum_le_sum l) ((sum_basic r.region r.target).symm ▸ r.system.upper)) y h).symm

theorem Design.other (h : y ∈ U) (d : y ≠ x) (f : Frame X I) :
    Merger.one r.lists y f = basic x M y := by
  have a : ¬Fixed r.lists x := fun q => not_loss.mpr (q _) r.changes.moves.choose_spec
  exact (unique r.system r.target a h d f).trans (r.peak_eq h)

end FracDenom.Controller
