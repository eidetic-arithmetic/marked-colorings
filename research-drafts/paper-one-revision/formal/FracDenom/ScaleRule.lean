/-
Use an arbitrary unit in a triangular rule. At scale l the input
has 8 l m names and each list has size 3 l m. The same placement
proof applies whenever the constant side tests are available.
-/
import FracDenom.BalanceRule

namespace FracDenom.Balance
open Excess Halves

def OnScale (l : ℕ) (P Q : Rule) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ},
    Fintype.card Ω = (8*l)*m → k = (3*l)*m → ∀ X Y Z : State Ω k,
    (P.holds false m X Y Z → Q.holds false m X Y Z) ∧
    (Q.holds true m X Y Z → P.holds true m X Y Z)

/-- The budget counts vertices placed inside triangles and tests
put on sides. Each side test uses a bounded number of vertices. -/
inductive Scheme (l : ℕ) : Rule → ℕ → Prop
  | nil : Scheme l idle 0
  | swap {P n} : Scheme l P n → Scheme l P.swap n
  | turn {P n} : Scheme l P n → Scheme l P.turn n
  | side {P n t} : t.cost ≤ (3*l) → Scheme l P n → Scheme l (require t P) (n+1)
  | node {P Q R i j v} : Scheme l P i → Scheme l Q j → Scheme l R v →
      Scheme l (Balance.node P Q R) (i+j+v+1)
  | edit {P Q n} : OnScale l P Q → Scheme l P n → Scheme l Q n
  | grow {P i j} : i ≤ j → Scheme l P i → Scheme l P j

variable {l : ℕ} {P Q R : Rule} {i j : ℕ} {s t u : Test}

theorem Scheme.first (ht : t.cost ≤ (3*l)) (h : Scheme l P i) : Scheme l (side₁₃ t P) (i+1) :=
  (h.turn.side ht).turn

theorem Scheme.second (ht : t.cost ≤ (3*l)) (h : Scheme l P i) : Scheme l (side₂₃ t P) (i+1) :=
  (h.swap.first ht).swap

theorem scheme_fan (hs : s.cost ≤ (3*l)) (ht : t.cost ≤ (3*l)) (hu : u.cost ≤ (3*l)) :
    Scheme l (fan s t u) 4 := by
  have h : Scheme l _ 4 := Scheme.node ((Scheme.nil.second ht).first hs) (Scheme.nil.second hu) Scheme.nil
  refine Scheme.edit ?_ h
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,⟨x,y,_⟩,⟨z,_⟩,_⟩
    exact ⟨W,s.sym _ _ _ _ x,t.sym _ _ _ _ y,u.sym _ _ _ _ z⟩
  rintro ⟨W,x,y,z⟩
  exact ⟨W,⟨s.sym _ _ _ _ x,t.sym _ _ _ _ y,trivial⟩,⟨u.sym _ _ _ _ z,trivial⟩,trivial⟩

theorem Draw.on_scale {P : Rule} {n : ℕ} (h : Draw P n) : Scheme 32 P n := by
  induction h with
  | nil => exact .nil
  | swap _ ih => exact .swap ih
  | turn _ ih => exact .turn ih
  | side ht _ ih => exact .side ht ih
  | node _ _ _ x y z => exact .node x y z
  | edit e _ ih => exact .edit e ih
  | grow e _ ih => exact .grow e ih

end FracDenom.Balance
