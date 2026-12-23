/-
Rules on the three corners of a triangle. At false a rule is a
necessary condition for a coloring. At true it is a sufficient
condition for extending the named boundary lists. Refinement lets
us forget an internal vertex as soon as both directions are proved.
-/
import FracDenom.BalanceTravel

open Finset
namespace FracDenom.Balance
open Excess Halves

inductive Test
  | edge
  | low (c : ℕ)
  | high (c : ℕ)

def Test.cost : Test → ℕ
  | .edge => 0
  | .low c | .high c => c

def cmp (b : Bool) (x y : ℕ) : Prop := if b then x = y else x ≤ y

structure Rule where
  holds : {Ω : Type} → [DecidableEq Ω] → {k : ℕ} →
    Bool → ℕ → State Ω k → State Ω k → State Ω k → Prop

variable {Ω : Type} [DecidableEq Ω] {k m : ℕ}

def Test.check (t : Test) (b : Bool) (m : ℕ) (X Y : State Ω k) : Prop :=
  match t with
  | .edge => apart X Y
  | .low c => cmp b (c*m) (meet X Y)
  | .high c => cmp b (meet X Y) (c*m)

def idle : Rule := ⟨@fun _ _ _ _ _ _ _ _ => True⟩

def Rule.swap (P : Rule) : Rule :=
  ⟨@fun _ _ _ b m X Y Z => P.holds b m Y X Z⟩

def Rule.turn (P : Rule) : Rule :=
  ⟨@fun _ _ _ b m X Y Z => P.holds b m X Z Y⟩

def require (t : Test) (P : Rule) : Rule :=
  ⟨@fun _ _ _ b m X Y Z => t.check b m X Y ∧ P.holds b m X Y Z⟩

def node (P Q R : Rule) : Rule :=
  ⟨@fun _ _ _ b m X Y Z => ∃ W, P.holds b m X Y W ∧ Q.holds b m X Z W ∧ R.holds b m Y Z W⟩

def Refines (P Q : Rule) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ},
    Fintype.card Ω = 256*m → k = 96*m → ∀ X Y Z : State Ω k,
    (P.holds false m X Y Z → Q.holds false m X Y Z) ∧
    (Q.holds true m X Y Z → P.holds true m X Y Z)

/-- The budget counts vertices placed inside triangles and tests
put on sides. Each side test uses a bounded number of vertices. -/
inductive Draw : Rule → ℕ → Prop
  | nil : Draw idle 0
  | swap {P n} : Draw P n → Draw P.swap n
  | turn {P n} : Draw P n → Draw P.turn n
  | side {P n t} : t.cost ≤ 96 → Draw P n → Draw (require t P) (n+1)
  | node {P Q R i j l} : Draw P i → Draw Q j → Draw R l →
      Draw (Balance.node P Q R) (i+j+l+1)
  | edit {P Q n} : Refines P Q → Draw P n → Draw Q n
  | grow {P i j} : i ≤ j → Draw P i → Draw P j

variable {P Q R : Rule} {i j l : ℕ} {s t u : Test}

def side₁₃ (t : Test) (P : Rule) := (require t P.turn).turn
def side₂₃ (t : Test) (P : Rule) := (side₁₃ t P.swap).swap

theorem Draw.first (ht : t.cost ≤ 96) (h : Draw P i) : Draw (side₁₃ t P) (i+1) :=
  (h.turn.side ht).turn

theorem Draw.second (ht : t.cost ≤ 96) (h : Draw P i) : Draw (side₂₃ t P) (i+1) :=
  (h.swap.first ht).swap

def fan (s t u : Test) : Rule :=
  ⟨@fun _ _ _ b m X Y Z => ∃ H, s.check b m H X ∧ t.check b m H Y ∧ u.check b m H Z⟩

theorem Test.sym (s : Test) (b : Bool) (m : ℕ) (X Y : State Ω k) :
    s.check b m X Y → s.check b m Y X := by
  cases s with
  | edge => exact Excess.sym _ _
  | low | high => simp only [Test.check,meet_comm X Y]; exact id

theorem fan_draw (hs : s.cost ≤ 96) (ht : t.cost ≤ 96) (hu : u.cost ≤ 96) :
    Draw (fan s t u) 4 := by
  have h := Draw.node ((Draw.nil.second ht).first hs) (Draw.nil.second hu) Draw.nil
  refine Draw.edit ?_ h
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,⟨x,y,_⟩,⟨z,_⟩,_⟩
    exact ⟨W,s.sym _ _ _ _ x,t.sym _ _ _ _ y,u.sym _ _ _ _ z⟩
  rintro ⟨W,x,y,z⟩
  exact ⟨W,⟨s.sym _ _ _ _ x,t.sym _ _ _ _ y,trivial⟩,⟨u.sym _ _ _ _ z,trivial⟩,trivial⟩

end FracDenom.Balance
