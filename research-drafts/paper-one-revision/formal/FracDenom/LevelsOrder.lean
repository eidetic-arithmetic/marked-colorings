/-
The first discrepancy governs any cover. The other folds have no upper bound.
-/
import FracDenom.LevelsStrict
import FracDenom.SpliceTight

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

def First (f h : ℕ → ℕ) (t : ℕ) :=
  f t < h t ∧ ∀ s, s < t → h s = f s

theorem first (he : f < h) : ∃ t, First f h t := by
  classical
  have hh := Splice.witness he
  exact ⟨Nat.find hh,Nat.find_spec hh,fun _ hs =>
    (not_lt.mp (Nat.find_min hh hs)).antisymm (he.le _)⟩

theorem First.strict (hh : Price h) (a : First f h t) : Strict f t := by
  have he := a.1
  refine ⟨?_,?_⟩
  · by_contra! hn
    rw [show t=0 by omega,(series hh).zero] at he
    omega
  intro i j hi hj e
  have h₁ := hh.subadd i j
  rw [← e,a.2 i (by omega),a.2 j (by omega)] at h₁
  exact he.trans_le h₁

theorem cover (hc : 3 ≤ c) (w : Splice.Covers f h) (hl : Floor c f)
    (a : First f h t) (he : f t < c*t+(c-2)) : h = bump f t := by
  have hb := (increase hc w.low hl he).mpr (a.strict w.high)
  have hu : bump f t ≤ h := by
    intro s
    by_cases e : s = t
    · subst s
      simpa [bump] using a.1
    simpa [bump,e] using w.strict.le s
  have hm := Splice.bump_cover w.low hb
  exact ((w.gap _ hb hm.strict.le hu).resolve_left hm.strict.ne').symm

theorem obstruction (hc : 3 ≤ c) (w : Splice.Covers f h) (hl : Floor c f)
    (hn : ∀ t, h ≠ bump f t) : ∃ t, First f h t ∧ c*t+(c-2) ≤ f t := by
  obtain ⟨t,ht⟩ := first w.strict
  exact ⟨t,ht,le_of_not_gt fun he => hn t (cover hc w hl ht he)⟩

end FracDenom.Levels
