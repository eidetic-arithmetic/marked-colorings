/-
At one prescribed length, clear the base price. At a selected
length of two, recover both logarithmic lower bounds.
-/
import FracDenom.SpokeSize

open SimpleGraph
namespace FracDenom.Spokes

variable {h j N : ℕ} {G : SimpleGraph (Fin N)} {o x y : Fin N} {R : ℝ}

theorem Output.denom (z : Output h G o x y R) (hh : 0 < h)
    (p : ℤ) (q : ℕ) (hq : 0 < q) (he : fracChromaticNumber (G ⊔ edge x y) = p/q) :
    R ≤ Real.log q := by
  let a := fracChromaticNumber (G ⊔ edge x y)
  have hx : 0 < a-base h h := z.rises
  have hr : 9*h*(a-base h h) ≤ 2*Real.exp (-R) := z.small
  have hb : 3*h*base h h = 6*(h:ℝ)+1 := by rw [six]; field_simp; ring
  have ha : 3*h*a = (((3*h*p:ℤ):ℝ)/q) := by unfold a;rw [he]; push_cast; ring
  have hp : (0:ℝ) < 3*h := by positivity
  have hu := denom_ge (b := 6*h+1) (ε := Real.exp (-R)) (x := 3*h*a)
    (by push_cast; linarith [mul_pos hp hx]) (by push_cast; linarith [Real.exp_pos (-R)]) hq ha
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),one_mul] at hu
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hu

def High (G : SimpleGraph (Fin N)) (j : ℕ) (R : ℝ) :=
  ∀ p q : ℕ, 0 < q → fracChromaticNumber G = p/(q:ℝ) →
    2*q < p ∧ j*(p-2*q) ≤ q ∧ (R-Real.log 2)/2 ≤ Real.log (p-2*q:ℕ) ∧
      Real.log j + (R-Real.log 2)/2 ≤ Real.log q

theorem Output.high (z : Output j G o x y R) (hj : 0 < j) (h : Large (G ⊔ edge x y) R)
    (hl : (j:ℝ) ≤ 1/(fracChromaticNumber (G ⊔ edge x y)-2)) :
    High (G ⊔ edge x y) j R := by
  have hx := z.rises
  rw [six] at hx
  have hp : 2 < fracChromaticNumber (G ⊔ edge x y) :=
    (lt_add_of_pos_right _ (by positivity)).trans (sub_pos.mp hx)
  intro p q hq he
  obtain ⟨hd,hD⟩ := price_inverse hp hq he
  have hk := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (p-2*q))).trans_eq hD
  have hu := Real.log_le_log (by positivity) hk
  rw [Real.log_mul (by positivity) (by positivity)] at hu
  have ha := h p q hq he
  exact ⟨by omega,by exact_mod_cast hk,by linarith,by linarith⟩

theorem prescribed (hh : 0 < h) (hN : Theta.onset ≤ N/h) :
    ∃ (G : SimpleGraph (Fin N)) (o x y : Fin N), Output h G o x y (Theta.rate (N/h)) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge x y) = p/q →
        Theta.rate (N/h) ≤ Real.log q := by
  classical
  obtain ⟨U,u,d,K,a,b,t,hk,hn⟩ := start hN hh
  obtain ⟨G,o,x,y,z,_⟩ := budget hh t hk hn
  exact ⟨G,o,x,y,z,z.denom hh⟩

theorem optimal (hh : 0 < h) (hN : Theta.onset ≤ N/(h+1)) :
    ∃ (j : ℕ) (G : SimpleGraph (Fin N)) (o x y : Fin N),
      (j = h ∨ j = h+1) ∧ Output j G o x y (Theta.rate (N/(h+1))) ∧
      High (G ⊔ edge x y) j (Theta.rate (N/(h+1))) := by
  classical
  obtain ⟨U,u,d,K,a,b,t,hk,hn⟩ := start hN (by omega)
  obtain ⟨j,G,o,x,y,hj,z,hg,he⟩ := choose_length hh t hk hn
  exact ⟨j,G,o,x,y,hj,z,z.high (by omega) hg he⟩

end FracDenom.Spokes
