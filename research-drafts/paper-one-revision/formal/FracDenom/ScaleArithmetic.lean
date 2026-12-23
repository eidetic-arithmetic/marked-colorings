/-
Numerical estimate for a power r^(r-1) at linear vertex cost,
and transport of a single edge under padding.
-/
import FracDenom.OneEdge

open SimpleGraph
namespace FracDenom

theorem log_predecessor {N C r : ℕ} (hC : 1 ≤ C) (hN : (4 * C) ^ 2 ≤ N) (hmax : N < 2 * C * r) :
    (N : ℝ) * Real.log N / (8 * C) ≤ Real.log (((r : ℕ) : ℝ) ^ (r - 1)) := by
  have hr2 : 2 ≤ r := by
    have : 16 * C ≤ N := by nlinarith
    nlinarith
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by nlinarith)
  have hNpos : (0 : ℝ) < N := by linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr_ge : (N : ℝ) / (2 * C) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    have : (N : ℝ) ≤ 2 * C * r := by exact_mod_cast (le_of_lt hmax)
    linarith
  have hrm1_ge : (N : ℝ) / (4 * C) ≤ ((r - 1 : ℕ) : ℝ) := by
    have h1 : (r : ℝ) / 2 ≤ ((r - 1 : ℕ) : ℝ) := by
      have : r ≤ 2 * (r - 1) := by omega
      have hcast : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (N : ℝ) / (4 * C) = ((N : ℝ) / (2 * C)) / 2 := by ring
    linarith
  have hsq : ((2 * C : ℝ)) ^ 2 ≤ N := by
    have : (2 * C) ^ 2 ≤ N := by nlinarith
    exact_mod_cast this
  have hlogr : Real.log N / 2 ≤ Real.log r := by
    have hdiv : Real.log ((N : ℝ) / (2 * C)) ≤ Real.log r := Real.log_le_log (by positivity) hr_ge
    rw [Real.log_div hNpos.ne' (by positivity)] at hdiv
    have h2 : 2 * Real.log (2 * C) ≤ Real.log N := by
      have := Real.log_le_log (by positivity) hsq
      rwa [Real.log_pow] at this
    linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hrm1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_pow]
  calc (N : ℝ) * Real.log N / (8 * C)
      = ((N : ℝ) / (4 * C)) * (Real.log N / 2) := by ring
    _ ≤ ((r - 1 : ℕ) : ℝ) * Real.log r :=
        mul_le_mul hrm1_ge hlogr (by positivity) hrm1_nn

theorem map_sup_edge {V W : Type} (H : SimpleGraph V) (e : V ↪ W)
    {u v : V} (huv : u ≠ v) :
    (H ⊔ edge u v).map e = H.map e ⊔ edge (e u) (e v) := by
  ext x y
  simp only [SimpleGraph.map_adj, SimpleGraph.sup_adj, edge, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩, rfl, rfl⟩
    · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, fun h => huv (e.injective h)⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, fun h => huv (e.injective h.symm)⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · exact ⟨u, v, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩, rfl, rfl⟩
    · exact ⟨v, u, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩, rfl, rfl⟩

end FracDenom
