/-
Exact price of forbidding the overlap. The smallest count in one
optimal fold fixes the whole new sequence, including its optimum.
-/
import FracDenom.TwoSpectrum

open SimpleGraph
namespace FracDenom.Two

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {i j : V}
    {r l u s δ : ℕ}

theorem Spectrum.joined (h : Spectrum G i j r l u) (he : i ≠ j) :
    HasFold (G ⊔ edge i j) s (2*s+δ) ↔ s ≤ (r-l)*δ := by
  rw [← pairCount.join_iff he,h.test]
  have := Nat.mul_le_mul_right δ (Nat.sub_le r l)
  omega

theorem Spectrum.strict (h : Spectrum G i j r l u) (he : i ≠ j) : l < r := by
  have ha : (G ⊔ edge i j).Adj i j := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩)
  have hc := HasFold.each (G ⊔ edge i j) 1
  generalize 1*Fintype.card V = n at hc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (edge_lower ha hc)
  have hh := (h.joined he).mp hc
  by_contra hn
  rw [Nat.sub_eq_zero_of_le (not_lt.mp hn),zero_mul] at hh
  omega

theorem Spectrum.least (h : Spectrum G i j r l u) (he : i ≠ j) (s : ℕ) :
    LeastFold (G ⊔ edge i j) s (2*s+Rings.roundUp 1 (r-l) s) := by
  have ha : (G ⊔ edge i j).Adj i j := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩)
  have hu (δ : ℕ) : HasFold (G ⊔ edge i j) s (2*s+δ) ↔ Rings.roundUp 1 (r-l) s ≤ δ := by
    rw [h.joined he,Rings.rounded (Nat.sub_pos_of_lt (h.strict he)),one_mul]
  refine ⟨(hu _).mpr le_rfl,?_⟩
  intro n hn
  obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le (edge_lower ha hn)
  exact Nat.add_le_add_left ((hu δ).mp hn) _

theorem Spectrum.value (h : Spectrum G i j r l u) (he : i ≠ j) :
    fracChromaticNumber (G ⊔ edge i j) = 2+1/((r:ℝ)-l) := by
  have ha : (G ⊔ edge i j).Adj i j := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩)
  have hp := h.strict he
  have hp' : 0 < r-l := by omega
  have hd : (0:ℝ) < r-l := sub_pos.mpr (by exact_mod_cast hp)
  apply le_antisymm
  · have hx := ((h.joined (s := r-l) (δ := 1) he).mpr (by simp)).ratio hp'
    refine hx.trans_eq ?_
    push_cast [hp.le]
    field_simp
  · obtain ⟨t,ht,⟨n,hn,hc⟩,_⟩ := small_tight_fold (G ⊔ edge i j)
    obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le (edge_lower ha hn)
    have hh := (h.joined he).mp hn
    have h₁ : (t:ℝ) ≤ ((r:ℝ)-l)*δ := by
      rw [← Nat.cast_sub hp.le]
      exact_mod_cast hh
    push_cast at hc
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < t)
    rw [← hc,add_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add le_rfl ((div_le_iff₀ hd).mpr (by rw [mul_comm]; exact h₁))

theorem Spectrum.rise (h : Spectrum G i j r l u) (he : i ≠ j) (hf : First G r)
    (hG : TreewidthLE G 2) :
    fracChromaticNumber (G ⊔ edge i j) - fracChromaticNumber G =
      (l:ℝ)/(r*((r:ℝ)-l)) := by
  have hr := h.pos
  have hd : (0:ℝ) < r-l := sub_pos.mpr (by exact_mod_cast h.strict he)
  rw [h.value he,hf.value hG]
  field_simp
  ring

end FracDenom.Two
