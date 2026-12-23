/-
A path of accumulators, one two-vertex branch per summand.
-/
import FracDenom.BranchFamily

open Finset SimpleGraph
namespace FracDenom.Branch

variable {B Ω : Type} {n d s : ℕ}

abbrev Point (n : ℕ) := Fin (n+1) ⊕ (Fin n × Bool)

def below : Point n → Point n → Prop
  | .inl j, .inl i => j.val = i.val + 1
  | .inl j, .inr (i,b) => j.val = i.val + 1 ∧ b = true
  | .inr _, .inl _ => False
  | .inr (i,b), .inr (j,c) => i = j ∧ b = true ∧ c = false

def height : Point n → ℕ
  | .inl j => 3*j.val
  | .inr (i,b) => 3*i.val + b.toNat

theorem decreases : ∀ ⦃x y : Point n⦄, below x y → height y < height x := by
  rintro (x|⟨i,b⟩) (y|⟨j,c⟩) <;> simp [below,height] <;> grind

theorem above : ∀ ⦃x y z : Point n⦄, below y x → below z x → y = z := by
  rintro (x|⟨i,b⟩) (y|⟨j,c⟩) (z|⟨l,e⟩) <;> simp [below] <;> grind

def tag : Point n → Bool
  | .inl _ => false
  | .inr _ => true

theorem binary (x : Point n) : {y | below x y}.ncard ≤ 2 := by
  have hinj : Set.InjOn tag {y | below x y} := by
    rintro (a|⟨i,b⟩) h (c|⟨j,d⟩) e
    all_goals
      rcases x with x|⟨k,g⟩ <;> simp [below,tag] at * <;> grind
  rw [← hinj.ncard_image]
  exact (Set.ncard_le_card _).trans (by simp)

variable [DecidableEq B]

structure Contacts (B : Type) (n : ℕ) where
  p : B
  q : B
  r : B
  last : B
  row : Fin n → Finset B

namespace Contacts

variable (C : Contacts B n)

def ask : Point n → Finset B
  | .inl j => (if j = 0 then {C.q,C.r} else ∅) ∪ (if j.val = n then {C.last} else ∅)
  | .inr (_,true) => {C.p}
  | .inr (i,false) => insert C.q (C.row i)

def tree : Wood B where
  X := Point n
  fin := inferInstance
  dec := inferInstance
  rank := height
  down := below
  step := decreases
  parent := above
  cap := binary
  ask := C.ask
  top := by
    rintro (x|⟨i,b⟩)
    · by_cases h : x.val = n
      · left
        exact ⟨C.last,by simp [ask,h]⟩
      · right
        exact ⟨.inl ⟨x.val+1,by omega⟩,rfl⟩
    · cases b <;> left <;> simp [ask]

theorem count : Fintype.card C.tree.X = 3*n+1 := by
  change Fintype.card (Point n) = _
  simp only [Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem bounded (h : ∀ i, (C.row i).card ≤ d) : C.tree.Bounded (d+3) := by
  rintro (x|⟨i,b⟩)
  · change (C.ask (.inl x)).card ≤ _
    rw [ask]
    refine (card_union_le ..).trans ?_
    have hc : (insert C.q {C.r} : Finset B).card ≤ 2 :=
      (card_insert_le ..).trans (by simp)
    split_ifs <;> simp <;> omega
  · cases b
    · exact (card_insert_le ..).trans ((Nat.succ_le_succ (h i)).trans (by omega))
    · change (C.ask (.inr (i,true))).card ≤ _
      simp [ask]

end Contacts
end FracDenom.Branch
