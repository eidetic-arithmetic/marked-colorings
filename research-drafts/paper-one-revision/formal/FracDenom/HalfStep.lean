/-
The four boundary lists of a width-three block. A two-edge path
costs one unit of d. A pair of common neighbors with a three-edge
path between them gives the stronger lower bound on overlap.
-/
import FracDenom.ExcessLine
import FracDenom.ThetaFill

open Finset
namespace FracDenom.Halves
open Excess

variable {Ω : Type} [DecidableEq Ω] {k d : ℕ}

def meet (A B : State Ω k) := (A.val ∩ B.val).card
def near (d : ℕ) (A B : State Ω k) := k ≤ meet A B + d
def strong (d : ℕ) (A B : State Ω k) := 2*k ≤ meet A B + 2*d

structure Fits (d : ℕ) (A B C D E F : State Ω k) : Prop where
  ac : near d A C
  ad : near d A D
  bc : near d B C
  bd : near d B D
  ce : apart C E
  de : apart D E
  af : apart A F
  be : strong d B E
  cf : strong d C F
  df : strong d D F

def step (d : ℕ) (A B C D : State Ω k) := ∃ E F, Fits d A B C D E F

variable {A B C D E F : State Ω k}

theorem meet_le (A B : State Ω k) : meet A B ≤ k :=
  (card_le_card inter_subset_left).trans_eq A.property

theorem meet_comm (A B : State Ω k) : meet A B = meet B A := by
  unfold meet; rw [inter_comm]

theorem room (B E : State Ω k) {X : Finset Ω} (h : Disjoint X E.val) :
    (B.val ∩ X).card + meet B E ≤ k := by
  have t := card_le_card (union_subset (inter_subset_left (s₁ := B.val) (s₂ := X))
    (inter_subset_left (s₁ := B.val) (s₂ := E.val)))
  rw [card_union_of_disjoint (h.mono inter_subset_right inter_subset_right),B.property] at t
  exact t

theorem Fits.excess (h : Fits d A B C D E F) : 2*k ≤ 3*d := by
  have h₁ := room B E (X := C.val) h.ce
  have h₂ := h.bc
  have h₃ := h.be
  unfold near at h₂
  unfold strong at h₃
  change meet B C + meet B E ≤ k at h₁
  omega

def diff (C D : Finset Ω) := (C ∪ D) \ (C ∩ D)

theorem diff_count (A C D : Finset Ω) :
    (A ∩ diff C D).card + 2*(A ∩ (C ∩ D)).card = (A ∩ C).card + (A ∩ D).card ∧
    (A ∩ diff C D).card + (A ∩ (C ∩ D)).card = (A ∩ (C ∪ D)).card := by
  have h₁ := card_union_add_card_inter (A ∩ C) (A ∩ D)
  have h₂ := card_sdiff_add_card_eq_card
    (inter_subset_inter (Subset.refl A) (show C ∩ D ⊆ C ∪ D from
      inter_subset_left.trans subset_union_left))
  rw [← inter_union_distrib_left,show (A ∩ C) ∩ (A ∩ D) = A ∩ (C ∩ D) by
    ext; simp; tauto] at h₁
  rw [show (A ∩ (C ∪ D)) \ (A ∩ (C ∩ D)) = A ∩ diff C D by ext; simp [diff]; tauto] at h₂
  omega

theorem Fits.right (h : Fits d A B C D E F) :
    (B.val ∩ diff C.val D.val).card + 4*k ≤ 6*d := by
  have h₁ := room B E (X := C.val ∪ D.val) (disjoint_union_left.mpr ⟨h.ce,h.de⟩)
  obtain ⟨h₂,h₃⟩ := diff_count B.val C.val D.val
  have h₄ := h.be
  have h₅ := h.bc
  have h₆ := h.bd
  unfold strong meet at h₄
  unfold near meet at h₅ h₆
  unfold meet at h₁
  omega

theorem Fits.left (h : Fits d A B C D E F) :
    8*k ≤ (A.val ∩ diff C.val D.val).card + 2*meet C D + 10*d := by
  obtain ⟨h₁,h₂⟩ := diff_count F.val C.val D.val
  have h₃ := card_le_card (inter_subset_left (s₁ := F.val) (s₂ := C.val ∪ D.val))
  rw [F.property] at h₃
  have h₄ := card_le_card (union_subset
    (inter_subset_right (s₁ := A.val) (s₂ := C.val ∩ D.val))
    (inter_subset_right (s₁ := F.val) (s₂ := C.val ∩ D.val)))
  rw [card_union_of_disjoint ((show Disjoint A.val F.val from h.af).mono
    inter_subset_left inter_subset_left)] at h₄
  have h₅ := h.cf
  have h₆ := h.df
  unfold strong at h₅ h₆
  rw [meet_comm] at h₅ h₆
  have h₇ := h.ac
  have h₈ := h.ad
  have h₉ := (diff_count A.val C.val D.val).1
  unfold near at h₇ h₈
  unfold meet at h₅ h₆ h₇ h₈ ⊢
  omega

theorem Fits.bound (h : Fits d A B C D E F) :
    meet A B + 11*k ≤ 2*meet C D + 16*d := by
  let T := diff C.val D.val
  have h₁ := card_le_card (union_subset (inter_subset_left (s₁ := A.val) (s₂ := B.val))
    (inter_subset_left (s₁ := A.val) (s₂ := T)))
  rw [A.property] at h₁
  have h₂ := card_le_card (inter_subset_inter
    (inter_subset_right (s₁ := A.val) (s₂ := B.val))
    (inter_subset_right (s₁ := A.val) (s₂ := T)))
  have h₃ := card_union_add_card_inter (A.val ∩ B.val) (A.val ∩ T)
  have h₄ := h.left
  have h₅ := h.right
  change (A.val ∩ B.val).card + _ ≤ _
  unfold T at h₁ h₂ h₃
  omega

end FracDenom.Halves
