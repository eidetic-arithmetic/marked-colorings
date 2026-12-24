/-
Paying for an arbitrary class of non-neighbors from one extra marked list.
-/
import FracDenom.NeighborhoodSplit

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}


noncomputable def side (x : V) (P : V → Prop) (s n : ℕ) (v : V) : ℕ :=
  if v = x then n else if P v then s else 0

variable [DecidableEq Ω]
variable {P : V → Prop}

theorem supply (f : Fold G Ω s) (B : Finset Ω) (ne : x ≠ y) (hy : ¬ P y)
    (miss : ∀ v, P v → ¬ G.Adj x v) (uses : ∀ v, P v → f.colors v ⊆ B) :
    Serves (G ⊔ edge x y) (side x P s #B) #B := by
  let L (v) := if v = x then B else if P v then f.colors v else ∅
  refine portion B L ?_ (on_closed ?_ ?_)
  · intro v
    by_cases p : P v
    · simp only [L,side,p,↓reduceIte]
      split_ifs <;> simp [inter_eq_left.mpr (uses v p),f.size]
    by_cases t : v = x <;> simp [L,side,p,t]
  · intro i j a
    unfold L
    split_ifs with h p q r <;> subst_vars <;> try simp
    all_goals first | exact (a.ne rfl).elim | exact f.separate a |
      exact (miss _ (by assumption) a).elim | exact (miss _ (by assumption) a.symm).elim
  simp [L,ne.symm,hy]

end FracDenom.Neighborhood
