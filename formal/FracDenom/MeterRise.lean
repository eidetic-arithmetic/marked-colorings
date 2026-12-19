/-
The zero-overlap intercept can be much later than the last fold
with a complete interval. The bound retains the factor u/v.
-/
import FracDenom.MeterPrice
import FracDenom.TreewidthSharp

open SimpleGraph

namespace FracDenom.Meter.Response

variable {A : Type} [Fintype A] [DecidableEq A] {G : SimpleGraph A}
    {x y : A} {h u v s d : ℕ} (e : Response h u v G x y)

lemma intercept (hv : 0 < v) (he : u*s ≤ v*2^h*d) :
    |(↑(0:ℕ):ℝ) - u*((s:ℝ)/v)| ≤ 2^h * (d:ℝ) := by
  rw [Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ u*((s:ℝ)/v)),
    ← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (v:ℝ),← mul_assoc]
  exact_mod_cast he

include e

theorem joined (hv : 0 < v) (hd : 0 < d) (he : u*s ≤ v*2^h*d) :
    HasFold (G ⊔ edge x y) s (3*s+d) := by
  obtain ⟨Ω,i,j,f,hn,hf⟩ := e.spare (Nat.zero_le s) hd (intercept hv he)
  exact ⟨Ω,i,hn,⟨f.join (show f.joint x y = 0 from hf ())⟩⟩

theorem rise (hx : x ≠ y) (hu : 0 < u) (hv : 0 < v) :
    3 < fracChromaticNumber (G ⊔ edge x y) ∧
    fracChromaticNumber (G ⊔ edge x y) ≤ 3 + (u:ℝ)/(v*2^h) := by
  have hd : Disjoint ({x} : Finset A) {y} := by simpa using hx
  have hl := lt_fracChromaticNumber_joinAB hd (G := G)
    (fun f hf => by rw [e.read f (hf.trans (e.chi hv))]; positivity)
  rw [PortChain.singleton_join_eq,e.chi hv] at hl
  have ha := e.joined hv hu (s := v*2^h) (by rw [mul_comm])
  refine ⟨hl,(ha.ratio (by positivity)).trans_eq ?_⟩
  push_cast
  field_simp

theorem first_range (hx : x ≠ y) (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (he : u*s ≤ v*2^h) : foldPrice (G ⊔ edge x y) s = 3*s+1 := by
  have hl := (mul_lt_mul_of_pos_right (e.rise hx hu hv).1
    (by positivity : (0 : ℝ) < s)).trans_le (foldPrice.lower _ _)
  exact (e.joined hv one_pos (by simpa using he)).bound.antisymm
    (show 3*s < foldPrice (G ⊔ edge x y) s by exact_mod_cast hl)

theorem denominator (hx : x ≠ y) (hu : 0 < u) (hv : 0 < v)
    {c : ℤ} (hd : 0 < d) (he : fracChromaticNumber (G ⊔ edge x y) = c/d) :
    v*2^h ≤ u*d := by
  obtain ⟨hl,hh⟩ := e.rise hx hu hv
  have hf := denom_ge (b := 3) (ε := (u:ℝ)/(v*2^h))
    (by exact_mod_cast hl) (by exact_mod_cast hh) hd he
  rw [div_mul_eq_mul_div,one_le_div (by positivity)] at hf
  exact_mod_cast hf

theorem width_bound {t : ℕ} (hx : x ≠ y) (hu : 0 < u) (hv : 0 < v)
    (ht : TreewidthLE (G ⊔ edge x y) t) :
    (v:ℝ)*2^h ≤ u*Real.exp (treewidthConstantSharp t * Fintype.card A) := by
  obtain ⟨c,d,hd,hb,he⟩ := treewidth_denominator_sharp ht
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_exp_of_sq_sharp hb) (Nat.cast_nonneg u))
  exact_mod_cast e.denominator hx hu hv hd he

end FracDenom.Meter.Response
