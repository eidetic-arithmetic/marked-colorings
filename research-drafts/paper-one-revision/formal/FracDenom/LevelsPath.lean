/-
Every intermediate cost on the path that edits a prefix in order is attainable.
-/
import FracDenom.LevelsOrder

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

def atCut (f h : ℕ → ℕ) (t n s : ℕ) :=
  if s < t then h s else if s = t then n else f s

variable {n : ℕ}

theorem cut_bounds (he : f ≤ h) (hl : f t ≤ n) (hu : n ≤ h t) (i : ℕ) :
    f i ≤ atCut f h t n i ∧ atCut f h t n i ≤ h i := by
  unfold atCut
  split
  · exact ⟨he i,le_rfl⟩
  split
  next e => subst i; exact ⟨hl,hu⟩
  exact ⟨le_rfl,he i⟩

theorem cut_series (hf : PriceSeries f) (hh : PriceSeries h) (he : f ≤ h)
    (hl : f t ≤ n) (hu : n ≤ h t) : PriceSeries (atCut f h t n) := by
  have hb := cut_bounds he hl hu
  have hz : atCut f h t n 0 = 0 := Nat.eq_zero_of_le_zero ((hb _).2.trans_eq hh.zero)
  refine ⟨hz,fun x y => ?_⟩
  rcases eq_zero_or_pos x with rfl|hx
  · simp [hz]
  rcases eq_zero_or_pos y with rfl|hy
  · simp [hz]
  by_cases h₁ : x+y ≤ t
  · have h₂ := ((hb (x+y)).2.trans (hh.add _ _))
    rw [show atCut f h t n x = h x by simp [atCut,show x<t by omega],
        show atCut f h t n y = h y by simp [atCut,show y<t by omega]]
    exact h₂
  rw [show atCut f h t n (x+y) = f (x+y) by
    simp [atCut,show ¬x+y<t by omega,show x+y≠t by omega]]
  exact (hf.add x y).trans (Nat.add_le_add (hb x).1 (hb y).1)

theorem path (hc : 3 ≤ c) (a : Edit c f h) (hh : Price h)
    (hl : f t ≤ n) (hu : n ≤ h t) : Price (atCut f h t n) := by
  have hb := cut_bounds a.le hl hu
  have e : Edit c f (atCut f h t n) :=
    ⟨a.base,a.floor,fun i => (hb i).1,fun i hi =>
      (hb i).2.trans (a.cap i (hi.trans_le (hb i).2))⟩
  have hn (i : ℕ) (hi : t+1 ≤ i) : atCut f h t n i = f i := by
    simp [atCut,show ¬i<t by omega,show i≠t by omega]
  exact (finite hc e hn).mpr (cut_series (series a.base) (series hh) a.le hl hu)

theorem step (hc : 3 ≤ c) (a : Edit c f h) (hh : Price h)
    (hl : f t ≤ n) (hu : n < h t) :
    Splice.Covers (atCut f h t n) (atCut f h t (n+1)) := by
  have he : atCut f h t (n+1) = bump (atCut f h t n) t := by
    funext i
    by_cases hi : i = t <;> simp [bump,atCut,hi]
  have hp := path hc a hh (hl.trans (Nat.le_succ n)) hu
  rw [he] at hp ⊢
  exact Splice.bump_cover (path hc a hh hl hu.le) hp

end FracDenom.Levels
