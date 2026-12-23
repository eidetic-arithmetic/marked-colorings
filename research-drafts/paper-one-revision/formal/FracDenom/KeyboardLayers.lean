/-
Six variable increments and four possible resets cover the complete interval.
-/
import FracDenom.KeyboardSingle
import FracDenom.KeyboardShort
import FracDenom.KeyboardTick
import FracDenom.KeyboardCap

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed
variable {P Q : Ends} {N k : ℕ}

variable {M h : ℕ}

theorem seed : Built 7 0 ready (zone 2) := by
  let d := (start_frame (w := 3) (D := 5) le_rfl (by decide))
  have w := d.insert (single_block le_rfl (by decide))
  have r := start_rows.insert d.ne (single_rows 1)
  let E : Empty → Plus (Fin 4) 3 × Plus (Fin 4) 3 := Empty.elim
  refine ⟨Plus (Fin 4) 3,Empty,inferInstance,inferInstance,_,_,_,E,by decide,by decide,
    w.ne,⟨fun i => i.1.elim,fun i => i.elim⟩,fun _ i => i.1.elim,fun i => i.1.elim,
    w.order,w.triangle,w.survives,?_,?_⟩
  · rw [show (univ : Finset Empty) = ∅ by decide,select_empty]
    exact ⟨w.missing,w.degree,w.first,w.second,w.plane,w.width,w.path⟩
  · refine ⟨fun _ h => lt_of_lt_of_le (by decide : 0 < 2) h.1,?_,?_⟩
    · intro T
      have ht : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i => i.elim
      rw [ht,select_empty]
      exact ⟨2,⟨le_rfl,le_rfl⟩,r⟩
    intro q h
    rw [show q = 2 from le_antisymm h.2 h.1]
    exact ⟨∅,by rw [select_empty]; exact r⟩

theorem increment (p : Built N k used S) :
    Built (N+6) (k+1) ready (Next S shift) := append p tick_rule

theorem block (p : Built N k ready (zone M)) (m : 2 ≤ M) :
    Built (N+56) (k+10) ready (zone (2*M+19)) := by
  have h₁ := increment (relax_input (increment (append p short_rule)))
  have h₂ := increment (relax_input (increment (append h₁ single_rule)))
  have h₃ := increment (append h₂ single_rule)
  have h₄ := increment (append h₃ single_rule)
  rw [← interval m]
  exact h₄

def peak (h : ℕ) := 21*2^h-19

lemma peak_eq (h : ℕ) : peak h+19 = 21*2^h := by
  unfold peak
  have : 1 ≤ (2:ℕ)^h := Nat.one_le_pow _ _ (by decide)
  omega

theorem layers (h : ℕ) : 2 ≤ peak h ∧ Built (7+56*h) (10*h) ready (zone (peak h)) := by
  induction h with
  | zero => exact ⟨by decide,seed⟩
  | succ h ih =>
    have e : peak (h+1) = 2*peak h + 19 := by
      have r := peak_eq (h+1)
      rw [pow_succ] at r
      have := peak_eq h
      omega
    rw [e,Nat.mul_succ,Nat.mul_succ,← add_assoc]
    exact ⟨by omega,block ih.2 ih.1⟩

theorem finish (h : ℕ) :
    Built (9+56*h) (10*h+1) done (fun t => 1 ≤ t ∧ t ≤ peak h) := by
  obtain ⟨m,p⟩ := layers h
  rw [← complete m,show 9+56*h=7+56*h+2 by omega]
  exact append p cap_rule

end FracDenom.Keyboard
