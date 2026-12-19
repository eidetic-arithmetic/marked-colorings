/- The nonintegral outerplanar value comes from a shortest odd cycle. -/
import FracDenom.OuterplanarGeneral
import FracDenom.ColoringTransport

open FracDenom.ColoringTransport

namespace FracDenom.CliqueSumOuterplanar

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem lower_of_polygon {m : ℕ} (hm : 1 ≤ m) (h : HasPolygon G (2*m+1)) :
    (2*m+1 : ℝ)/m ≤ fracChromaticNumber G := by
  obtain ⟨p,_,hp⟩ := h
  obtain ⟨f,hf⟩ := exists_optimal G
  have hle := fracChromaticNumber_le (pullFrac (H := cycleGraph (2*m+1)) p (fun {_ _} e => hp e) f)
  rw [pullFrac_weight,hf,oddCycle_chi_f m hm] at hle
  simpa using hle

theorem odd_girth {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hnc : IsConvexNonCrossing n G) :
    ((fracChromaticNumber G = 1 ∨ fracChromaticNumber G = 2) ∧
      ∀ m, 1 ≤ m → ¬ HasPolygon G (2*m+1)) ∨
    ∃ m, 1 ≤ m ∧ HasPolygon G (2*m+1) ∧
      (∀ k, 1 ≤ k → HasPolygon G (2*k+1) → m ≤ k) ∧
      fracChromaticNumber G = (2*m+1 : ℝ)/m := by
  have hnone (h : fracChromaticNumber G = 1 ∨ fracChromaticNumber G = 2) :
      ∀ m, 1 ≤ m → ¬ HasPolygon G (2*m+1) := by
    intro m hm hp
    have hpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hle := (div_le_iff₀ hpos).mp (lower_of_polygon hm hp)
    rcases h with h|h <;> rw [h] at hle <;> linarith
  rcases convexNonCrossing_witness n hn G hnc with h|h|⟨m,hm,_,he,hp⟩
  · exact .inl ⟨.inl h,hnone (.inl h)⟩
  · exact .inl ⟨.inr h,hnone (.inr h)⟩
  refine .inr ⟨m,hm,hp,?_,he⟩
  intro k hk hk'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hle := (div_le_div_iff₀ hkpos hm').mp ((lower_of_polygon hk hk').trans_eq he)
  have : (m : ℝ) ≤ k := by linarith
  exact_mod_cast this

end FracDenom.CliqueSumOuterplanar
