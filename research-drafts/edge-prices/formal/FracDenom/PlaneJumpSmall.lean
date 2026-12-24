/-
Omitting two of the seven unmarked positions, or a further position with no common neighbors.
-/
import FracDenom.PlaneJumpSize

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


variable [Fintype V]

theorem eight_needed (p : Projection G a b f) (h : ¬ Block G a b 2) :
    8 ≤ Fintype.card V := by
  let S := univ.image f
  let D := univ \ S
  have l : #S ≤ Fintype.card V := card_image_le.trans_eq card_univ
  have c : #D + #S = 9 := by
    simpa only [card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ S)
  by_contra! r
  obtain ⟨i,u,j,t,ne⟩ := Finset.one_lt_card.mp (show 1 < #D by omega)
  have y (i : Fin 9) (v : i ∈ D) (x) : f x ≠ i :=
    fun e => (mem_sdiff.mp v).2 (mem_image.mpr ⟨x,mem_univ _,e⟩)
  have e (i : Fin 9) (v : i ∈ D) : 2 ≤ i := by
    have s := y i v a
    have t := y i v b
    rw [(p.first a).mpr rfl] at s
    rw [(p.second b).mpr rfl] at t
    omega
  apply h
  rcases ne.lt_or_gt with k|k
  · exact use_outside p (two_out _ (in_pairs (e i u) k))
      (fun x => by simp [y i u x,y j t x])
  exact use_outside p (two_out _ (in_pairs (e j t) k))
    (fun x => by simp [y i u x,y j t x])

theorem seven_needed (p : Projection G a b f) (t : ∀ v, ¬ (G.Adj a v ∧ G.Adj b v))
    (h : ¬ Block G a b 1) : 7 ≤ Fintype.card V := by
  let S : Finset (Fin 9) := {0,1,2,3,4,5,6}
  suffices u : S ⊆ univ.image f by
    have y := (card_le_card u).trans card_image_le
    rwa [card_univ,show #S = 7 by decide] at y
  intro i e
  by_contra w
  have j (x : V) : f x ≠ i := fun v => w (mem_image.mpr ⟨x,mem_univ _,v⟩)
  have r := j a
  have s := j b
  rw [(p.first a).mpr rfl] at r
  rw [(p.second b).mpr rfl] at s
  have l : i ∈ [2,3,4,5,6] := by
    simp [S] at e
    simp
    tauto
  apply h
  apply use_outside p (three_out i l)
  intro x
  have v : ¬ (f x = 7 ∨ f x = 8) := fun g => t x (p.common x g)
  simp [j x,v]

end FracDenom.PlaneJump
