/-
One less name cannot suffice on a single copy. Descent gives the paired bound.
-/
import FracDenom.DoublingExtract
import FracDenom.BoardSpare
import FracDenom.DescentPrices

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}
variable {hc : 3 ≤ c} {B : Fold (graph hc G) Ω (2*k+1)} {z : Tri c}

theorem first_budget (hc : 3 ≤ c) (k : ℕ) :
    c*(2*k+1) + (c-2) + 2 = 2*c*(k+1) := by
  rw [add_assoc, Nat.sub_add_cancel (show 2 ≤ c by omega)]; ring

theorem odd_pull (hc : 3 ≤ c) (u : G.Connected)
    (h : HasFold (graph hc G) (2*k+1) (c*(2*k+1)+(c-2))) :
    HasFold G (k+1) ((2*c-3)*(k+1)) := by
  obtain ⟨Ω,o,n,⟨B⟩⟩ := h
  exact extract u B (by rw [n, first_budget hc])

theorem odd_lower (hc : 3 ≤ c) (u : G.Connected) {n}
    (h : HasFold (graph hc G) (2*k+1) n) : c*(2*k+1)+(c-2) ≤ n := by
  by_contra! a
  obtain ⟨Ω,i,w,⟨B⟩⟩ := h.pad (show n ≤ c*(2*k+1)+(c-2)-1 by omega)
  let r : Ω ↪ Option Ω := ⟨some,Option.some_injective _⟩
  have m : Fintype.card (Option Ω) + 2 = 2*c*(k+1) := by
    rw [Fintype.card_option,w,← first_budget hc]
    omega
  obtain ⟨x⟩ := u.nonempty
  have p := coloring (B.rename r) x none
  obtain ⟨Z,l,q,g⟩ := p.rule hc m
  obtain ⟨e,d,f⟩ := q.used hc p g none
  rw [at_pair _ _ _ _ d] at f
  obtain ⟨o,_,v⟩ := mem_map.mp f
  cases (show some o = none from v)

theorem descend (hc : 3 ≤ c) {H : SimpleGraph V}
    (h : HasFold H (2*(k+1)) (c*(2*(k+1))+d)) :
    HasFold H (2*k+1) (c*(2*k+1)+(c-2)+d) := by
  apply Descent.lower
  · exact le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < c)) (by omega)
  rw [show 2*k+1+1=2*(k+1) by omega, add_right_comm _ d,first_budget hc,
    mul_assoc (2:ℕ) c,mul_left_comm (2:ℕ) c]
  exact h

theorem even_lower (hc : 3 ≤ c) (u : G.Connected) {n}
    (h : HasFold (graph hc G) (2*(k+1)) n) : c*(2*(k+1)) ≤ n := by
  by_contra! a
  have w := first_budget hc k
  rw [mul_assoc (2:ℕ) c,mul_left_comm (2:ℕ) c] at w
  apply (Nat.not_le.mpr (Nat.sub_lt (by omega : 0 < c*(2*k+1)+(c-2)) (show 0 < 1 by decide)))
  apply odd_lower hc u
  apply Descent.lower _ (h.pad (by omega))
  have z := Nat.le_mul_of_pos_left (2*k+1) (by omega : 0<c)
  exact le_trans z (by omega)

end FracDenom.Doubling
