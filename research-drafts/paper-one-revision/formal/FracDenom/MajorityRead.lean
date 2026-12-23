/-
Read the weight from the actual lists by bounding repetitions on one row and one column.
-/
import FracDenom.MajorityArms
import FracDenom.MajorityClass

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}
variable {σ : Equiv.Perm I} {D : Finset Ω} {u v w : I}

noncomputable def weight (W : I → I → I → Finset Ω) (σ : Equiv.Perm I) :=
  sInf (Set.range fun i => (echoes fun j => W i j (σ j)).card)

theorem Cube.read (p : Cube t W) (he : b+d=t)
    (hr : (echoes fun i => W i y (σ y)).card ≤ d)
    (hc : (echoes fun j => W x j (σ j)).card ≤ b) :
    weight W σ = b := by
  let f (i) := (echoes fun j => W i j (σ j)).card
  have hs : (Set.range f).Nonempty := ⟨_,x,rfl⟩
  have he' : sInf (Set.range f) ≤ f x := Nat.sInf_le (Set.mem_range_self x)
  obtain ⟨i,hi⟩ := Nat.sInf_mem hs
  have hn : t ≤ (echoes fun i => W i y (σ y)).card + f i :=
    arms (U := fun i => W i y (σ y)) (V := fun j => W i j (σ j)) (i := i) (j := y)
      p.size p.names (fun _ => p.lists ..) (fun _ => p.lists ..) rfl
      (fun _ _ h g => p.apart h (Ne.symm g) (σ.injective.ne (Ne.symm g)))
  change f x ≤ b at hc
  change sInf (Set.range f) = b
  omega

theorem row_bound (m : Marking W)
    (hD : ∀ a ∈ m.M, ∀ i j, i ≠ j → a ∈ W i y z → a ∈ W j y z → a ∈ D) :
    (echoes fun i => W i y z).card ≤ m.rot.pa y + m.rot.rot.pa z + D.card := by
  have hs : (echoes fun i => W i y z) ⊆ m.Q y ∪ m.R z ∪ D := by
    intro a ha
    obtain ⟨i,j,hn,hi,hj⟩ := echo_mem.mp ha
    rcases m.seen i y z a hi with h|h|h|h
    · exact (hn (m.first.1 i a h j y z hj)).elim
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    exact mem_union_right _ (hD a h i j hn hi hj)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem column_bound (m : Marking W) (σ : Equiv.Perm I)
    (hD : ∀ a ∈ m.M, ∀ i j, i ≠ j → a ∈ W x i (σ i) → a ∈ W x j (σ j) → a ∈ D) :
    (echoes fun j => W x j (σ j)).card ≤ m.pa x + D.card := by
  have hs : (echoes fun j => W x j (σ j)) ⊆ m.P x ∪ D := by
    intro a ha
    obtain ⟨i,j,hn,hi,hj⟩ := echo_mem.mp ha
    rcases m.seen x i (σ i) a hi with h|h|h|h
    · exact mem_union_left _ h
    · exact (hn (m.second.1 i a h j (σ j) x hj)).elim
    · exact (σ.injective.ne hn (m.third.1 _ a h (σ j) x j hj)).elim
    exact mem_union_right _ (hD a h i j hn hi hj)
  exact (card_le_card hs).trans (card_union_le _ _)

end FracDenom.Majority
