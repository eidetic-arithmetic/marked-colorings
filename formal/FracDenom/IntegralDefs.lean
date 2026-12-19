/-
Integral colorings and scale normalization, independent of the palette
and of the constructions used to obtain colorings.
-/
import FracDenom.Basic

open Finset

namespace FracDenom

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An integral coloring at scale `s` of total weight `b s`: a multiset of independent sets
covering every vertex at least `s` times. -/
structure IntColoring (G : SimpleGraph V) (b s : ℕ) where
  w : Finset V → ℕ
  indep : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)
  total : ∑ I, w I = b * s
  cover : ∀ v, s ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I

/-- The event count of an integral coloring. -/
def intEvent (w : Finset V → ℕ) (A B : Finset V) : ℕ :=
  ∑ I ∈ univ.filter (MeetsBoth A B), w I

end

namespace IntColoring

/-- An integral coloring at scale `s ≥ 1`, divided by `s`. -/
noncomputable def toFrac {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {b s : ℕ}
    (hs : 1 ≤ s) (lam : IntColoring G b s) : FracColoring G where
  w I := lam.w I / s
  nonneg I := by positivity
  indep I hI := by
    by_contra h
    have : lam.w I ≠ 0 := fun h0 => h (by simp [h0])
    exact hI (lam.indep I this)
  cover v := by
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    rw [← Finset.sum_div, le_div_iff₀ hsR, one_mul]
    exact_mod_cast lam.cover v

lemma toFrac_weight {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {b s : ℕ}
    (hs : 1 ≤ s) (lam : IntColoring G b s) : (toFrac hs lam).weight = b := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  unfold FracColoring.weight toFrac
  rw [← Finset.sum_div, div_eq_iff hsR.ne']
  exact_mod_cast lam.total

lemma toFrac_event {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {b s : ℕ}
    (hs : 1 ≤ s) (lam : IntColoring G b s) (A₀ B₀ : Finset V) :
    eventMass (toFrac hs lam).w A₀ B₀ = intEvent lam.w A₀ B₀ / s := by
  unfold eventMass intEvent toFrac
  rw [← Finset.sum_div]; push_cast; rfl


end IntColoring

end FracDenom
