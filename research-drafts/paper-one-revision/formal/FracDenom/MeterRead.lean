/-
Read the layered equations and telescope both binary expansions.
-/
import FracDenom.Meter

namespace FracDenom.Meter
open Reg

variable {h u v : ℕ} {R : Type}

def Law [Add R] (u v : ℕ) (f : Var h → R) (i : Fin (h+1)) : Prop :=
  let j := pos h (i.val+1)
  f (i,O) + f (i,O) = f (i,O) ∧
    (i.val < h → f (i,T) + f (i,O) = f (j,T) ∧
      f (j,X) + f (j,X) = f (i,XX) ∧ f (i,XX) + f (term u i) = f (i,X) ∧
      f (j,Y) + f (j,Y) = f (i,YY) ∧ f (i,YY) + f (term v i) = f (i,Y) ∧
      f (j,D) + f (j,D) = f (i,D) ∧ f (j,E) + f (j,E) = f (i,E)) ∧
    (i.val = 0 → f (i,Z) + f (i,D) = f (i,M) ∧ f (i,X) + f (i,E) = f (i,M))

theorem law_iff [Add R] (f : Var h → R) (i : Fin (h+1)) :
    (∀ j, Eqn f (block u v i j)) ↔ Law u v f i := by
  by_cases hl : i.val < h <;> by_cases hz : i.val = 0 <;>
    simp only [block,Law,hl,↓reduceIte] <;> simp [Eqn,Fin.forall_fin_succ,hz] <;> tauto

lemma split (a i : ℕ) : a / 2^(i+1) + a / 2^(i+1) + digit a i = a / 2^i := by
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  unfold digit
  omega

lemma bit (a i : ℕ) : digit a i = 0 ∨ digit a i = 1 := by unfold digit; omega

lemma term_value [Semiring R] {f : Var h → R} (a : ℕ) (i : Fin (h+1)) (e : f (i,O) = 0) :
    f (term a i) = (digit a i : R)*f (i,T) := by
  rcases bit a i.val with hd|hd <;> simp [term,hd,e]

end FracDenom.Meter
