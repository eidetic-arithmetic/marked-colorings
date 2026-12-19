/-
Affine recurrences of the inverse budget and a uniform two-sided
estimate which needs only one tight order.
-/
import FracDenom.PriceBound

open SimpleGraph
namespace FracDenom
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T b d g q M v s : ℕ}

namespace foldPrice
omit [DecidableEq V] in
theorem linear (G : SimpleGraph V) (s : ℕ) :
    foldPrice G s ≤ s * foldPrice G 1 := by
  simpa using (series G).mult_le s 1

theorem error (hq : 0 < q) (ht : TightFold G q) (s : ℕ) :
    defect G s ≤ (foldPrice G 1 - fracChromaticNumber G : ℝ) * (q-1 : ℕ) := by
  let u := s / q
  let t := s % q
  have he : s = t + u*q := by simpa [t,u,mul_comm] using (Nat.mod_add_div s q).symm
  rw [he]
  refine (append (ht.times u) t).trans ?_
  have hle : fracChromaticNumber G ≤ (foldPrice G 1 : ℝ) := by simpa using lower G 1
  have hr : (t : ℝ) ≤ (q-1 : ℕ) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.mod_lt s hq)
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hle))
  unfold defect
  have hi : (foldPrice G t : ℝ) ≤ t * (foldPrice G 1 : ℝ) := by exact_mod_cast linear G t
  linarith
end foldPrice

namespace reach
variable (hp : (b : ℝ) < fracChromaticNumber G)
include hp

theorem error (hq : 0 < q) (ht : TightFold G q) (d : ℕ) :
    0 ≤ d - (fracChromaticNumber G - b) * reach G b d ∧
    d - (fracChromaticNumber G - b) * reach G b d <
      (fracChromaticNumber G - b) +
        ((foldPrice G 1 : ℝ) - fracChromaticNumber G) * (q-1 : ℕ) := by
  refine ⟨sub_nonneg.mpr (upper hp d),?_⟩
  have hf := lt_of_not_ge (mt foldPrice.le.mp (fails hp d))
  have hl : (b : ℝ)*(reach G b d+1)+d < foldPrice G (reach G b d+1) := by exact_mod_cast hf
  have hr := foldPrice.error hq ht (reach G b d+1)
  unfold foldPrice.defect at hr
  push_cast at hr
  linarith

theorem start (h : (foldPrice G 1 - b) * s ≤ d) : s ≤ reach G b d := by
  apply (iff hp).mpr
  intro t ht
  apply foldPrice.le.mp
  have he := Nat.mul_le_mul_left (foldPrice G 1-b) ht
  have hl := Nat.mul_le_mul_right t (show foldPrice G 1 ≤ b + (foldPrice G 1-b) by omega)
  rw [add_mul,mul_comm (foldPrice G 1) t] at hl
  exact (foldPrice.linear G t).trans (by omega)

theorem shift_at (h : Shifts (foldPrice G) T g (b*g+v)) (hd : T+g ≤ reach G b d) :
    reach G b (d+v) = reach G b d + g := by
  have he (k) (hk : T ≤ k) :
      HasFold G (k+g) (b*(k+g)+(d+v)) ↔ HasFold G k (b*k+d) := by
    rw [← foldPrice.le,← foldPrice.le,h k hk,mul_add]
    omega
  apply le_antisymm
  · by_contra! hh
    apply fails hp d
    exact (he _ (by omega)).mp (all hp (d+v) _ (by omega))
  · apply (iff hp).mpr
    intro s hs
    by_cases ht : s ≤ reach G b d
    · exact (all hp d _ ht).pad (by omega)
    · have h1 := (he (s-g) (by omega)).mpr (all hp d _ (by omega))
      rwa [Nat.sub_add_cancel (show g ≤ s by omega)] at h1

theorem shift (hg : 0 < g) (h : Shifts (foldPrice G) T g v) :
    ∃ u : ℕ, 0 < u ∧ (u : ℝ) = (fracChromaticNumber G - b) * g ∧
      Shifts (reach G b) ((foldPrice G 1 - b) * (T+g)) u g := by
  have hw := (foldPrice.necessary h).1
  have he : b*g < v := by
    have hi := mul_lt_mul_of_pos_right hp (show (0:ℝ) < g by positivity)
    rw [← hw] at hi
    exact_mod_cast hi
  refine ⟨v-b*g,by omega,?_,fun d hd => shift_at hp ?_ (start hp hd)⟩
  · rw [Nat.cast_sub he.le,hw,Nat.cast_mul,sub_mul]
  · rwa [Nat.add_sub_of_le he.le]

theorem period (hq : 0 < q) (ht : TightFold G q) (hM : 0 < M)
    (hb : PriceSeries.Pieces (foldPrice G) M) :
    ∃ u : ℕ, 0 < u ∧ (u : ℝ) = (fracChromaticNumber G - b) * tightGcd G ∧
      Shifts (reach G b) ((foldPrice G 1 - b) * ((q-1)*(M-1)+tightGcd G)) u (tightGcd G) := by
  obtain ⟨v,h⟩ := (foldPrice.least_period hq ht hM hb _).mpr (dvd_refl _)
  exact shift hp (tightGcd_pos G) h

end reach
end FracDenom
