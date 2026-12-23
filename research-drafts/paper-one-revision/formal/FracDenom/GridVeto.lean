/-
An edge added at the two marks changes the slope by a positive
amount as small as a reciprocal of the prescribed interval length.
-/
import FracDenom.GridBand

open SimpleGraph Finset
namespace FracDenom.Rings

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {p k u v L : ℕ}

def Rise (p k L : ℕ) (r : ℝ) : Prop :=
  (p:ℝ)/k < r ∧ r ≤ (p:ℝ)/k + 1 / (k*(L:ℝ))

theorem Rise.denominator {r : ℝ} (h : Rise p k L r) (hk : 0 < k) (hl : 0 < L)
    {c : ℤ} {d : ℕ} (hd : 0 < d) (he : r = c / d) : L ≤ d := by
  have hr : ((p:ℤ):ℝ) < r*k := by
    push_cast
    exact (div_lt_iff₀ (by positivity)).mp h.1
  have hu : r*k ≤ ((p:ℤ):ℝ) + 1/(L:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg k)).trans_eq
    push_cast
    field_simp
  have hf : r*k = ((c*k:ℤ):ℝ)/d := by rw [he,div_mul_eq_mul_div]; push_cast; rfl
  have hb := denom_ge hr hu hd hf
  rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)] at hb
  exact_mod_cast hb

theorem Rise.bound (h : Rise p k L (fracChromaticNumber G)) (hk : 0 < k) (hl : 0 < L) :
    L^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨c,d,hd,-,hb,he⟩ := fracChromaticNumber_eq_div' G
  exact (Nat.pow_le_pow_left (h.denominator hk hl hd he) 2).trans hb

theorem upper (hk : 0 < k) (hl : 0 < L) (h : HasFold G (k*L) (p*L+1)) :
    fracChromaticNumber G ≤ (p:ℝ)/k + 1/(k*(L:ℝ)) := by
  refine (h.ratio (Nat.mul_pos hk hl)).trans_eq ?_
  push_cast
  field_simp

theorem Band.joined_fold (e : Band p k u v L G x y) (hk : 0 < k) (hl : 0 < L) :
    HasFold (G ⊔ edge x y) (k*L) (p*L+1) := by
  obtain ⟨Ω,i,j,f,hn,hf⟩ := e.free _ (Nat.mul_pos hk hl) le_rfl 0 (Nat.zero_le _)
  exact ⟨Ω,i,by simpa [extra,rounded_mul hk] using hn,⟨f.join (hf ())⟩⟩

theorem Band.veto (e : Band p k u v L G x y) (hk : 0 < k) (hv : 0 < v)
    (hu : 0 < u) (hl : 0 < L) (hx : x ≠ y) :
    Rise p k L (fracChromaticNumber (G ⊔ edge x y)) := by
  have hd : Disjoint ({x} : Finset V) {y} := by simpa using hx
  have he := e.chi hk hv
  have ht := lt_fracChromaticNumber_joinAB hd (G := G) (fun f hf => by
    rw [e.mass hk hv f (hf.trans he)]; positivity)
  rw [he,PortChain.singleton_join_eq] at ht
  exact ⟨ht,upper hk hl (e.joined_fold hk hl)⟩

end FracDenom.Rings
