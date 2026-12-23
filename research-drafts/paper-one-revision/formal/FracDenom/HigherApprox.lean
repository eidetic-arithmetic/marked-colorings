/-
Even without attainment each finite prefix has a graph price above the entire prescription.
-/
import FracDenom.HigherLimit

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

def approach (h : ℕ → ℕ) (c k s : ℕ) := max (h s) (ceiling c k s)

theorem max_series (h₁ : PriceSeries f) (h₂ : PriceSeries h) :
    PriceSeries (fun i => max (f i) (h i)) := by
  refine ⟨by simp [h₁.zero,h₂.zero],fun i j => max_le ?_ ?_⟩
  · exact (h₁.add i j).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..))
  exact (h₂.add i j).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))

theorem max_rise (h₁ : Rise f) (h₂ : Rise h) : Rise (fun i => max (f i) (h i)) := by
  intro s
  dsimp only
  rw [← max_add_add_right]
  exact max_le_max (h₁ s) (h₂ s)

theorem approach_anti (h : ℕ → ℕ) (c : ℕ) (hp : 0 < p) (l : p ≤ k) :
    approach h c k ≤ approach h c p :=
  fun _ => max_le_max le_rfl (Higher.reverse hp l _)

theorem no_contact (h : ℕ → ℕ) (c : ℕ) (hk : 0 < k) :
    ¬Levels.Touch c (approach h c k) := by
  rintro ⟨s,y,e⟩
  exact (ceiling_above hk y).not_ge ((le_max_right ..).trans_eq e)

variable (a : Band c f h)
include a

theorem Band.lift (hc : 3 ≤ c) (hs : PriceSeries h) (hr : Rise h) (hk : 0 < k) :
    Price (approach h c k) := by
  have w := ceiling_price hc hk
  have x : Band c (approach f c k) (approach h c k) := by
    refine ⟨a.base.maximum w,fun i => (a.floor i).trans (le_max_left ..),
      fun i => max_le_max (a.le i) le_rfl,?_⟩
    intro i e
    unfold approach at *
    have := a.cap i (by omega)
    omega
  exact x.sufficient hc (max_series hs (series w))
    (max_rise hr (rising hc w (ceiling_floor hk))) (fun y => (no_contact f c hk y).elim)

theorem Band.agree (n : ¬Levels.Touch c h) (hk : 0 < k) (s : ℕ) (l : s ≤ k) :
    approach h c k s = h s := by
  apply max_eq_left
  rcases eq_zero_or_pos s with rfl|y
  · have e := (ceiling_test (c:=c) (s:=0) (d:=0) hk).mpr (Nat.zero_le _)
    exact e.trans (by simp)
  have b := lt_of_le_of_ne (a.above s) (fun e => n ⟨s,y,e.symm⟩)
  rw [ceiling_prefix hk y l]
  exact b

end FracDenom.Higher
