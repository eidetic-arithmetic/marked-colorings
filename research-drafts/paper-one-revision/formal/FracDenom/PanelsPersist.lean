/-
Hold the other letters fixed and permute either or both transversals.
-/
import FracDenom.PanelsOrders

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

variable {R' : I → Finset X} {σ τ : Equiv.Perm I}

theorem reordered (q : Board κ m R) (a : Path κ k R A) (b : Path κ k R B) (w : Apart A B)
    (l : Path κ k R' (A ∘ σ)) (r : Path κ k R' (B ∘ τ))
    (e : rest R' (A ∘ σ) (B ∘ τ) = rest R A B) (L : Finset X → Finset Ω) :
    value (pairArray L R A B) (left I ∘ σ) (right I ∘ τ) = score L R' (A ∘ σ) ∧
    value (pairArray L R A B) (right I ∘ τ) (left I ∘ σ) = score L R' (B ∘ τ) := by
  have h := (split I).permute σ τ
  have u := (q.slot a b w).read L h
  have v := (q.slot a b w).read L h.symm
  change value _ _ _ = score L (fill (rest R A B) (A ∘ σ) (B ∘ τ)) (A ∘ σ) at u
  change value _ _ _ = score L (fill (rest R A B) (B ∘ τ) (A ∘ σ)) (B ∘ τ) at v
  rw [← e,fill_restore l r,e] at u
  rw [fill_swap,← e,fill_restore l r,e] at v
  exact ⟨u,v⟩

theorem persist (p : Color I t κ m L) (q : Board κ m R) (a : Path κ k R A)
    (b : Path κ k R B) (w : Apart A B) (l : Path κ k R' (A ∘ σ)) (r : Path κ k R' (B ∘ τ))
    (e : rest R' (A ∘ σ) (B ∘ τ) = rest R A B) :
    max (score L R A) (score L R B) = max (score L R' (A ∘ σ)) (score L R' (B ∘ τ)) ∧
    (score L R A < score L R B → score L R' (B ∘ τ) = score L R B) := by
  obtain ⟨h,v⟩ := reordered q a b w l r e L
  rw [← h,← v,← first q a b w L,← second q a b w L]
  have u := p.pair q a b w
  have y := (split I).permute σ τ
  exact ⟨peak u (split I) y,fun d =>
    stable u (split I) d y fun _ g => (has_comp _ _).mpr g⟩

theorem exclude (p : Color I t κ m L) (q : Board κ m R) (a : Path κ k R A)
    (b : Path κ k R B) (w : Apart A B) (u : score L R A < score L R B) :
    ∃ σ : Equiv.Perm I, EdgeGrid.Sealed (pairArray L R A B) (diag (left I ∘ σ) (right I)) := by
  rw [← first q a b w L,← second q a b w L] at u
  exact exclusion (p.pair q a b w) (split I) u

end FracDenom.Panels
