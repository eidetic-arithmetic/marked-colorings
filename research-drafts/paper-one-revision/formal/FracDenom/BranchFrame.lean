/-
Reserve a switch for every bit. With all of them present, there
are still only two possible high-degree vertices on the boundary.
-/
import FracDenom.BranchBook

open Finset SimpleGraph
namespace FracDenom.Branch

variable {W : Type}

def frame (A : Set W) : SimpleGraph (Bank W) where
  Adj x y := (bank W).Adj x y ∨ ∃ w ∈ A, (edge (first W) (flag w true)).Adj x y
  symm := ⟨fun _ _ h => h.imp Adj.symm (by
    rintro ⟨w,hw,e⟩; exact ⟨w,hw,e.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (by rintro ⟨_,_,e⟩; exact e.ne rfl)⟩

theorem all_on (A : Set W) : frame A ≤ frame Set.univ :=
  fun _ _ e => e.imp id (by rintro ⟨w,_,h⟩; exact ⟨w,Set.mem_univ _,h⟩)

@[simp] theorem empty : frame (∅ : Set W) = bank W := by
  ext
  simp [frame]

theorem more_on (A : Set W) (w : W) :
    frame (insert w A) = frame A ⊔ edge (first W) (flag w true) := by
  ext
  simp only [frame,sup_adj,Set.mem_insert_iff]
  grind

variable [Fintype W]

theorem frame_count (A : Set W) :
    ∑ x, ((frame A).neighborSet x).ncard ≤ 5*Fintype.card (Bank W) := by
  classical
  let b := Fintype.card (Bank W)
  have bound (x) : ((frame A).neighborSet x).ncard ≤ b :=
    (Set.ncard_le_card _).trans_eq (Nat.card_eq_fintype_card)
  have point (x : Bank W) : ((frame A).neighborSet x).ncard ≤ 3 +
      (if x = none then b else 0) + (if x = first W then b else 0) := by
    by_cases hx : x = first W
    · rw [ite_eq_left hx]
      exact (bound _).trans (Nat.le_add_left ..)
    rcases x with _|⟨i,t⟩
    · simpa [b] using (bound none).trans (show b ≤ 3+b+(if (none : Bank W) = first W then b else 0)
        by omega)
    apply le_trans (b := 3) _ (by omega)
    let a : Finset (Bank W) := {none,first W,some (i,!t)}
    have ha : a.card ≤ 3 := (card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
    refine (ncard_le_finset (S := a) ?_).trans ha
    intro y hy
    rcases (show (frame A).Adj (some (i,t)) y from hy) with e|⟨w,_,e⟩
    · rcases y with _|⟨j,u⟩
      · simp [a]
      · obtain ⟨rfl,hne⟩ := (show i = j ∧ t ≠ u from e)
        simp [a]
        grind [cases Bool]
    · rcases ((edge_adj ..).mp e).1 with ⟨he,_⟩|⟨_,he⟩
      · exact (hx he).elim
      · simp [a,he]
  refine (sum_le_sum (s := univ) fun x _ => point x).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_eq',mem_univ,
    ite_true,b]
  omega

end FracDenom.Branch
