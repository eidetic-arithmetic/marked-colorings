/-
The least price realizing a raised prefix through the wider level.
-/
import FracDenom.HigherRepair

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

variable (a : Band c f h)
include a

theorem Band.partial (l : f t ≤ n) (k : n ≤ h t) : Band c f (atCut f h t n) := by
  have m := cut_bounds a.le l k
  exact ⟨a.base,a.floor,fun i => (m i).1,fun i e =>
    (m i).2.trans (a.cap i (e.trans_le (m i).2))⟩

theorem Band.path (hc : 3 ≤ c) (hh : Price h) (l : f t ≤ n) (k : n ≤ h t) :
    let w := repair (atCut f h t n)
    Price w ∧ f ≤ w ∧ w ≤ h ∧
    (∀ i < t, w i = h i) ∧ n ≤ w t ∧ w (t+1) = max (f (t+1)) (n+2) ∧
    (∀ i ≥ t+2, w i = f i) ∧
    ∀ u, Price u → f ≤ u → (∀ i < t, u i = h i) → n ≤ u t → w ≤ u := by
  have z := cut_bounds a.le l k
  have m := a.partial l k
  have b (i) (hi : t+1 ≤ i) : atCut f h t n i = f i := by
    simp [atCut,show ¬ i<t by omega,show i≠t by omega]
  have e : atCut f h t n t = n := by simp [atCut]
  have h₁ := at_least (atCut f h t n)
  have h₂ := least (show atCut f h t n ≤ h from fun i => (z i).2)
    (rising hc hh a.above)
  refine ⟨m.finite_repair b hc (cut_series (series a.base) (series hh) a.le l k),
    m.le.trans h₁,h₂,?_,e.ge.trans (h₁ t),?_,m.after b hc,?_⟩
  · intro i hi
    exact (h₂ i).antisymm ((show atCut f h t n i = h i by simp [atCut,hi]).ge.trans (h₁ i))
  · rw [repair,e,b _ le_rfl]
  intro u hu g q d
  refine least ?_ (rising hc hu (fun i => (a.floor i).trans (g i)))
  intro i
  unfold atCut
  split
  next y => exact (q i y).ge
  split
  next y => subst i; exact d
  exact g i

theorem Band.prefix (hc : 3 ≤ c) (hh : Price h) (t : ℕ) :
    ∃ w, Price w ∧ f ≤ w ∧ w ≤ h ∧ (∀ i ≤ t, w i = h i) ∧
    w (t+1) = max (f (t+1)) (h t+2) ∧ ∀ i ≥ t+2, w i = f i := by
  obtain ⟨p,l,u,h₁,h₂,h₃,h₄,_⟩ := a.path hc hh (a.le t) le_rfl
  refine ⟨_,p,l,u,fun i hi => ?_,h₃,h₄⟩
  exact hi.eq_or_lt.elim (fun e => by subst i; exact (u t).antisymm h₂) (h₁ i)

end FracDenom.Higher
