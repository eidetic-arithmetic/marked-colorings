/-
Collapsing groups of coordinates gives an additive set function on a power of a complete graph.
-/
import FracDenom.BlocksWeights
import FracDenom.BlocksSharp

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U : Type} [DecidableEq U] {L : (U → I) → Finset Ω}

structure Many (t d : ℕ) (L : (U → I) → Finset Ω) : Prop where
  room : Room I Ω t d
  size : ∀ x, (L x).card = t
  apart : ∀ {x y}, (∀ u, x u ≠ y u) → Disjoint (L x) (L y)

theorem Square.same (p : Square t d F) (q : Square t d G) (h : ∀ i j, F i j = G i j) :
    p.b = q.b :=
  p.agree q (D := ∅) (J := ∅) (by simp) (by simp) fun i _ j _ => h i j

def selectBlock (A : Finset U) (i j : I) (u : U) := if u ∈ A then j else i

noncomputable def Many.panel (p : Many t d L) (A : Finset U) :
    Square t d (fun i j => L (selectBlock A i j)) :=
  (arrange p.room ⟨fun _ _ => p.size _,fun h k =>
    p.apart fun u => by unfold selectBlock; split <;> assumption⟩).some

noncomputable def Many.weight (p : Many t d L) (A : Finset U) := (p.panel A).b

variable [Fintype U]

theorem Many.compl (p : Many t d L) (A : Finset U) :
    p.weight A + p.weight Aᶜ = t := by
  have he : (p.panel Aᶜ).b = (p.panel A).r := by
    apply Square.same _ (p.panel A).turn
    intro i j
    apply congrArg L
    funext u
    simp [selectBlock]
  unfold Many.weight
  rw [he,add_comm,(p.panel A).split]

def tripleBlock (A B : Finset U) (x y z : I) (u : U) :=
  if u ∈ A then x else if u ∈ B then y else z

omit [Fintype U] [DecidableEq I] [DecidableEq Ω] in
theorem Many.three (p : Many t d L) (A B : Finset U) :
    Cube t d (fun x y z => L (tripleBlock A B x y z)) where
  room := p.room
  size _ _ _ := p.size _
  apart ha hb hc := p.apart fun u => by unfold tripleBlock; split_ifs <;> assumption

theorem Many.add (p : Many t d L) {A B : Finset U} (h : Disjoint A B) :
    p.weight (A ∪ B) = p.weight A + p.weight B := by
  have q := p.three A B
  have hx : q.face.b = p.weight A := by
    apply Square.same _ (p.panel A)
    intro i j
    apply congrArg L
    funext u
    simp [tripleBlock,selectBlock]
  have hy : q.rot.face.b = p.weight B := by
    apply Square.same _ (p.panel B)
    intro i j
    apply congrArg L
    funext u
    by_cases he : u ∈ A
    · simp [tripleBlock,selectBlock,he,Finset.disjoint_left.mp h he]
    simp [tripleBlock,selectBlock,he]
  have hz : q.rot.rot.face.b = p.weight (A ∪ B)ᶜ := by
    apply Square.same _ (p.panel (A ∪ B)ᶜ)
    intro i j
    apply congrArg L
    funext u
    by_cases hu : u ∈ A <;> simp [tripleBlock,selectBlock,hu]
  have hs := q.sharp
  rw [hx,hy,hz] at hs
  exact Nat.add_right_cancel ((p.compl _).trans hs.symm)

end FracDenom.Blocks
