/-
Substituting a test for every edge of a finite relation.
This uses at most the square of the number of variables,
and no relation is imposed at other budgets.
-/
import FracDenom.TableFocus

open Finset
namespace FracDenom.Interpolation
open Swing

variable {I : Type} [Fintype I] {f : ℕ → ℕ} {t g d m e n : ℕ}
    {Q : (I → Palette (f t) t) → Prop} {R : Palette (f t) t → Palette (f t) t → Prop}

def binary {n t : ℕ} (R : Palette n t → Palette n t → Prop) (X : Bool → Palette n t) :=
  R (X false) (X true)

theorem BuiltAt.system (h : BuiltAt f t g d m Q)
    (k : UnitAt f t (g+1) e n (binary R))
    (S : I → I → Prop) (hi : ∀ i, ¬S i i) :
    BuiltAt f t g (d+Fintype.card (I × I)*e) (m+Fintype.card (I × I)*n)
      (fun X => Q X ∧ ∀ i j, S i j → R (X i) (X j)) := by
  classical
  let T := univ.filter (fun z : I × I => S z.1 z.2)
  have hu := h.many k T (fun z => marks z.1 z.2) (fun z hz =>
    marks_inj (show z.1 ≠ z.2 by
      intro he
      have := (mem_filter.mp hz).2
      rw [he] at this
      exact hi _ this))
  have hv := hu.relax (Nat.add_le_add_left (Nat.mul_le_mul_right e (card_le_univ T)) d)
    (Nat.add_le_add_left (Nat.mul_le_mul_right n (card_le_univ T)) m)
  convert hv using 1
  funext X
  simp [T,binary,marks]

theorem merge_size {a b A B : ℕ} (g k : ℕ) :
    a*b^g + k*(A*B^(g+1)) ≤ (a+k*(A*B))*(max b B)^g := by
  rw [add_mul,pow_succ',← mul_assoc A,← mul_assoc k]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left ..) _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right ..) _))

theorem Viable.system (h : Viable f t Q) (k : Viable f t (binary R))
    (S : I → I → Prop) (hi : ∀ i, ¬S i i) :
    Viable f t (fun X => Q X ∧ ∀ i j, S i j → R (X i) (X j)) := by
  obtain ⟨d,a,b,h⟩ := h
  obtain ⟨e,A,B,k⟩ := k
  let K := Fintype.card (I × I)
  refine ⟨d+K*e,a+K*(A*B),max b B,fun g => ?_⟩
  have hu : BuiltAt f t g d (a*b^g) Q := h g
  have hk : BuiltAt f t (g+1) e (A*B^(g+1)) (binary R) := k (g+1)
  exact (hu.system hk.unit S hi).relax le_rfl (merge_size ..)

omit [Fintype I] in
theorem Viable.project {J : Type} (h : Viable f t Q) (hb : Basis f)
    {σ : J → I} (hi : Function.Injective σ) :
    Viable f t (fun Z => ∃ X, Q X ∧ X ∘ σ = Z) := by
  obtain ⟨d,a,b,h⟩ := h
  refine ⟨d,a,b,fun g => ?_⟩
  have hu : BuiltAt f t g d (a*b^g) Q := h g
  exact hu.project (fun s => by have := hb.room s; omega) hi

end FracDenom.Interpolation
