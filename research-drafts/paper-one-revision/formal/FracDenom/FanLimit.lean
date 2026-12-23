/-
Normalize both distances to the anchor before using a shared
triangle test. The exchange size is the sum plus its first
coordinate. All boundary lists are allowed.
-/
import FracDenom.FanAnchor

namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m x p : ℕ}
    {X A B : State Ω k} {S : M} {n : ℕ}

theorem anchor (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (t : gap A B = p+x) (e : gap X A = gap X B+x) (i : x ≤ p) (j : p ≤ m) :
    ∃ H K, gap X A = gap X H + gap A H ∧ gap X B = gap X H + gap B H ∧
      gap A K = gap A H + gap K H ∧ gap B K = gap B H + gap K H ∧
      gap K A = 2*m ∧ gap K A = gap K B+x := by
  rcases le_total (gap X A) (2*m) with u|u
  · obtain ⟨K,a,b,f⟩ := outwards hn hk t e j u
    have z : gap X X = 0 := by simp [gap,meet,X.property]
    refine ⟨X,K,by rw [z,zero_add,gap_comm],by rw [z,zero_add,gap_comm],a,b,f,?_⟩
    rw [gap_comm A K,gap_comm A X] at a
    rw [gap_comm B K,gap_comm B X] at b
    omega
  obtain ⟨H,a,b,f⟩ := inwards (X := X) (B := B) (by omega) u
  have z : gap H H = 0 := by simp [gap,meet,H.property]
  refine ⟨H,H,a,b,by omega,by omega,f,?_⟩
  rw [gap_comm H A,gap_comm H B]
  omega

def outer (S : M) : Spec := fun c m l r t =>
  ∃ x y, (x,y) ∈ S ∧ l = r+x ∧ t = x+y+x ∧ (c = true → x+y ≤ m)

theorem Test.outer (p : Test (amount S) n) : Test (Fan.outer S) (n+2204) := by
  have g := Wide.path_rule.turn.swap
  have w := Scheme.node g g (Scheme.turn (Scheme.swap p.extra))
  refine Scheme.grow (by omega) (Scheme.edit ?_ (Wide.path_rule.node Wide.path_rule w.swap.turn))
  intro Ω _ _ k m hn hk X A B
  constructor
  · rintro ⟨H,a,b,K,f,g,x,y,t,u,v,_⟩
    change gap X A = gap X H + gap A H at a
    change gap X B = gap X H + gap B H at b
    change gap A K = gap A H + gap K H at f
    change gap B K = gap B H + gap K H at g
    rw [gap_comm A K] at f
    rw [gap_comm B K] at g
    exact ⟨x,y,t,by omega,v,by simp⟩
  rintro ⟨x,y,t,e,d,j⟩
  obtain ⟨H,K,a,b,f,g,v,u⟩ := anchor hn hk d e (by omega) (j rfl)
  exact ⟨H,a,b,K,f,g,x,y,t,u,d,fun _ => by have := j rfl; omega⟩

end FracDenom.Fan
