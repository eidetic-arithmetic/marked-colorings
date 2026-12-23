/-
Equilateral tests at small and large distances. The large
test works with arbitrary input lists in the upper range.
-/
import FracDenom.FanCore
import FracDenom.WideEqual

namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

def block := node ((side₁₃ (.high 2) (side₁₃ (.low 2) Wide.path))) Twin.equal.swap
    (node (side₂₃ (.high 2) (side₂₃ (.low 2) Wide.path.swap)) regular Wide.path)

theorem block_rule : Sketch block 587 :=
  ((Wide.path_rule.first (by decide)).first (by decide)).node Twin.equal_rule.swap
    (((Wide.path_rule.swap.second (by decide)).second (by decide)).node
      regular_rule Wide.path_rule)

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ} {A B C : State Ω k}

theorem block_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (g : block.holds false m A B C) :
    gap A B = gap A C ∧ gap A B = gap B C := by
  obtain ⟨D,⟨p,q,t⟩,e,E,⟨i,j,u⟩,⟨s,l,_⟩,w⟩ := g
  have r := Twin.equal_le hn hk e
  change gap C A = gap C D at r
  change gap A B = gap A D + gap B D at t
  change gap C B = gap C E + gap B E at u
  change gap C D = gap C E + gap D E at w
  change meet A D ≤ 2*m at p
  change 2*m ≤ meet A D at q
  change meet C E ≤ 2*m at i
  change 2*m ≤ meet C E at j
  rw [gap_comm C A] at r
  rw [gap_comm C B] at u
  have := gap_add A D
  have := gap_add C E
  omega

theorem block_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (A B : State Ω k) (h : m ≤ gap A B) (u : gap A B ≤ 2*m) :
    ∃ C, block.holds true m A B C ∧ gap A C = gap A B ∧ gap B C = gap A B := by
  obtain ⟨C,D,E,a,b,t,i,r,o,w,j,g⟩ := build hn hk A B h u
  have := gap_add A D
  have := gap_add C E
  refine ⟨C,⟨D,⟨show meet A D = 2*m by omega,show 2*m = meet A D by omega,t⟩,?_,
    E,⟨show meet C E = 2*m by omega,show 2*m = meet C E by omega,o⟩,g,w⟩,a,b⟩
  exact Twin.equal_fill hn hk ((gap_comm C A).trans r) (by rw [gap_comm C A]; omega)

def zone (b : Bool) (m u : ℕ) : Prop := if b then m ≤ u ∧ u ≤ 2*m else u ≤ m

def equi (b : Bool) : Rule :=
  ⟨fun c m A B C => gap A B = gap A C ∧ gap A B = gap B C ∧
    (c = true → zone b m (gap A B))⟩

theorem equi_rule (b : Bool) : Sketch (equi b) 656 := by
  cases b
  · refine Scheme.grow (by decide) (Scheme.edit ?_ regular_rule)
    intro Ω _ _ k m _ hk A B C
    constructor
    · rintro ⟨u,v,_⟩
      exact ⟨u,v,by simp⟩
    rintro ⟨u,v,w⟩
    have g : gap A B ≤ m := w rfl
    exact ⟨u,v,fun _ => by omega⟩
  refine Scheme.edit ?_ (block_rule.node Twin.equal_rule Twin.equal_rule)
  intro Ω _ _ k m hn hk A B C
  constructor
  · rintro ⟨H,d,e,f⟩
    obtain ⟨a,b⟩ := block_le hn hk d
    have u := Twin.equal_le hn hk e
    have v := Twin.equal_le hn hk f
    exact ⟨a.trans u.symm,b.trans v.symm,by simp⟩
  rintro ⟨a,b,o⟩
  have l : m ≤ gap A B ∧ gap A B ≤ 2*m := o rfl
  obtain ⟨H,d,p,q⟩ := block_fill hn hk A B l.1 l.2
  exact ⟨H,d,Twin.equal_fill hn hk (a.symm.trans p.symm) (by omega),
    Twin.equal_fill hn hk (b.symm.trans q.symm) (by omega)⟩

end FracDenom.Fan
