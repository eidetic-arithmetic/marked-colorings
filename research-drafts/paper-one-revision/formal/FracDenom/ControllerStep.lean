/-
At a loss, all mergers are free. Two different positions cannot lose one turn apart.
-/
import FracDenom.MergerBundle

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


theorem cheap (p : System U t F) (hx : x ∈ U) (l : Loss F x f) :
    ∀ P ⊆ U, face F f P = bill F f P := by
  rcases p.zero_one f with h|h
  · exact h.2
  have e : bill F f U < ceiling F U :=
    sum_lt_sum (fun i _ => below F i f) ⟨x,hx,l⟩
  have := p.upper
  omega

omit [Fintype X] [Fintype I] in
theorem reverse_turn (f : Frame X I) (S : Finset X) (σ : Equiv.Perm I) :
    turn (turn f S σ) S σ.symm = f := by
  funext a
  ext i
  by_cases h : a ∈ S <;> simp [turn_apply,h]

theorem apart (p : System U t F) (hx : x ∈ U) (hy : y ∈ U) (d : x ≠ y)
    (s : S ⊆ U) (h : x ∉ S) (l : Loss F x f) : ¬ Loss F y (turn f S σ) := by
  intro ly
  let g := turn f S σ
  have e : one F x g = peak F x := not_loss.mp fun a => d (p.single_loss hx hy a ly)
  have hd : Disjoint ({x} : Finset X) S := by simp [h]
  have hl : face F (turn g S σ.symm) {x} < face F g {x} := by
    change one F x (turn (turn f S σ) S σ.symm) < one F x g
    rw [reverse_turn,e]
    exact l
  have r := p.decrease hd hl
  have hh := cheap p hy ly
  rw [hh _ (singleton_subset_iff.mpr hx),hh S s,
      hh _ (union_subset (singleton_subset_iff.mpr hx) s)] at r
  have b : bill F g ({x} ∪ S) = bill F g {x} + bill F g S := sum_union hd
  rw [b] at r
  exact Nat.ne_of_lt (Nat.lt_succ_self _) r

omit [Fintype X] in
theorem own (p : System U t F) (x : X) (f : Frame X I) (σ : Equiv.Perm I) :
    one F x (turn f {x} σ) = one F x f :=
  p.const x fun y _ h => by simp [turn,h]

end FracDenom.Controller
