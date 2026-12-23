/-
If three scores persist, two letters determine every failed substitution.
-/
import FracDenom.PanelsThree

open Finset
namespace FracDenom.Panels

open TwoBlock SwitchRows
open scoped Classical
variable {I X K V : Type} {κ : X → K} {m : K → ℕ} {k l : K}
variable {S T U W : Finset X} {R H : I → Finset X} {A B C D : I → X}
variable {i j r s o : I} {x y z : X}
variable {f : V → X} {e e' : Finset V} {P Q : I → V}
variable {Ω : Type} [Fintype I] [Fintype Ω]
variable {t n : ℕ} {L : Finset X → Finset Ω}
local notation "Perms" => Equiv.Perm I
local notation "id₀" => Equiv.refl I

theorem orders (p : Color I t κ m L) (o : I) (A B C : I → X)
    (G : Perms → Perms → I → Finset X)
    (q : ∀ σ τ : Perms, τ o = o → Three κ k m L n (G σ τ) (A ∘ σ) B (C ∘ τ))
    (e : ∀ σ τ : Perms, τ o = o →
      rest (G σ τ) (A ∘ σ) (C ∘ τ) = rest (G id₀ id₀) A C) :
    ∃ D : Finset I, D.card = 2 ∧ ∀ (σ : Perms) i, i ≠ o →
      (score L (G σ id₀) (changeAt (A ∘ σ) C {i}) ≤ n ↔ σ i ∉ D) := by
  let G₀ := G id₀ id₀
  have h : Three κ k m L n G₀ A B C := q id₀ id₀ rfl
  let F := pairArray L G₀ A C
  have u : value F (left I) (right I) = n := (first h.board h.first h.third h.ac L).trans h.u
  have v : n < value F (right I) (left I) :=
    h.w.trans_eq (second h.board h.first h.third h.ac L).symm
  have y (σ τ : Perms) (a : τ o = o) (S : Finset I) :
      trial (Good F n) (left I ∘ σ) (right I ∘ τ) S ↔
      score L (G σ τ) (changeAt (A ∘ σ) (C ∘ τ) S) ≤ n := by
    unfold trial Good F pairArray
    rw [read_order (h.board.slot h.first h.third h.ac) L (q σ τ a).first
      (q σ τ a).third (e σ τ a)]
  have l : Laws (Good F n) (left I) (right I) o := by
    intro σ τ a i j _
    rw [y σ τ a,y σ τ a,y σ τ a]
    exact (q σ τ a).switch p i j
  obtain ⟨D,d,z⟩ := two (p.pair h.board h.first h.third h.ac) (split I) u v l
  refine ⟨D,d,fun σ i hi => ?_⟩
  exact (y σ id₀ rfl {i}).symm.trans (z σ i hi)

theorem forbid (p : Color I t κ m L) (o : I) (A B C : I → X)
    (G : Perms → Perms → Perms → I → Finset X)
    (q : ∀ σ τ υ : Perms, υ o = o →
      Three κ k m L n (G σ τ υ) (A ∘ σ) (B ∘ τ) (C ∘ υ))
    (a : ∀ σ τ υ : Perms, υ o = o →
      rest (G σ τ υ) (A ∘ σ) (C ∘ υ) = rest (G id₀ τ id₀) A C)
    (b : ∀ σ τ υ : Perms, υ o = o →
      rest (G σ τ υ) (B ∘ τ) (C ∘ υ) = rest (G σ id₀ id₀) B C) : False := by
  refine disagree p.size o
    (p:=fun σ τ i => score L (G σ τ id₀) (changeAt (A ∘ σ) C {i}) ≤ n)
    (q:=fun σ τ i => score L (G σ τ id₀) (changeAt (B ∘ τ) C {i}) ≤ n) ?_ ?_ ?_
  · exact fun τ => orders p o A (B ∘ τ) C (fun σ => G σ τ) (fun σ => q σ τ) (fun σ => a σ τ)
  · exact fun σ => orders p o B (A ∘ σ) C (G σ)
      (fun τ υ l => (q σ τ υ l).symm) (b σ)
  exact fun σ τ i => (q σ τ id₀ rfl).agree p i

end FracDenom.Panels
