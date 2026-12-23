/-
Taking a difference before clearing denominators forces a
large reduced excess at one of any two nearby lengths.
-/
import FracDenom.SpokeDifference

open SimpleGraph
namespace FracDenom.Spokes

variable {x y a R : ℝ} {t p q u v D E h : ℕ}

theorem integer_gap (hx : x*D = u) (hy : y*E = v) (hd : 0 < D) (he : 0 < E)
    (hl : 0 < 3*t-y+x) (hu : 3*t-y+x ≤ a) : 1 ≤ a*D*E := by
  have h := mul_pos (mul_pos hl (by positivity : (0:ℝ)<D)) (by positivity : (0:ℝ)<E)
  have hf := congrArg (fun z : ℝ => z*E) hx
  have hg := congrArg (fun z : ℝ => z*D) hy
  have hi : v*D < 3*t*D*E+u*E := by
    exact_mod_cast (show (v:ℝ)*D < 3*t*D*E+u*E by linarith)
  have hj : (v:ℝ)*D+1 ≤ 3*t*D*E+u*E := by exact_mod_cast Nat.succ_le_of_lt hi
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
    (by positivity : (0:ℝ) ≤ D)) (by positivity : (0:ℝ) ≤ E))
  linarith

theorem price_inverse (hx : 2 < x) (hq : 0 < q) (he : x = p/(q:ℝ)) :
    0 < p-2*q ∧ 1/(x-2)*(p-2*q:ℕ) = q := by
  have hm := (eq_div_iff (by positivity : (q:ℝ) ≠ 0)).mp he
  have hr : 2*q < p := by
    exact_mod_cast (show 2*(q:ℝ) < p from (mul_lt_mul_of_pos_right hx (by positivity)).trans_eq hm)
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub hr.le,Nat.cast_mul,Nat.cast_ofNat,one_div,inv_mul_eq_div,
    div_eq_iff (sub_pos.mpr hx).ne'];linarith

theorem logs (hd : 0 < D) (he : 0 < E) (ht : 0 < t)
    (h : 1 ≤ 2*t*Real.exp (-R)*D*E) :
    R ≤ Real.log (2*t)+Real.log D+Real.log E := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1) h
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp] at hh
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {i j : V}

theorem product (e : G.Adj i j) (hh : 0 < h) (ht : 0 < t)
    (hc : 3 < fracChromaticNumber G) (hr : fracChromaticNumber G-3 ≤ Real.exp (-R))
    (hq : 0 < q) (hp : fracChromaticNumber (graph G h h) = p/(q:ℝ))
    (hv : 0 < v) (hu : fracChromaticNumber (graph G (h+t) (h+t)) = u/(v:ℝ)) :
    R ≤ Real.log (2*t)+Real.log (p-2*q:ℕ)+Real.log (u-2*v:ℕ) := by
  obtain ⟨hd,hx⟩ := price_inverse (positive e hh) hq hp
  obtain ⟨he,hy⟩ := price_inverse (positive e (by omega : 0 < h+t)) hv hu
  obtain ⟨hl,ha⟩ := difference e hh ht hc
  apply logs hd he ht
  refine integer_gap (x := inverse G h) (y := inverse G (h+t)) hx hy hd he hl (ha.trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
  exact div_le_self (mul_nonneg (by positivity) (by linarith)) (by linarith)

def Large (G : SimpleGraph V) (R : ℝ) :=
  ∀ p q : ℕ, 0 < q → fracChromaticNumber G = p/(q:ℝ) →
    R ≤ Real.log 2 + 2*Real.log (p-2*q:ℕ)

theorem consecutive (e : G.Adj i j) (hh : 0 < h)
    (hc : 3 < fracChromaticNumber G) (hr : fracChromaticNumber G-3 ≤ Real.exp (-R)) :
    Large (graph G h h) R ∨ Large (graph G (h+1) (h+1)) R := by
  by_cases ha : Large (graph G h h) R
  · exact Or.inl ha
  unfold Large at ha
  push Not at ha
  obtain ⟨p,q,hq,hp,hl⟩ := ha
  right
  intro u v hv hu
  have hm := product e hh (by decide : 0 < 1) hc hr hq hp hv hu
  rw [Nat.cast_one,mul_one] at hm
  linarith

end FracDenom.Spokes
