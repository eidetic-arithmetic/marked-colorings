/-
Two bounds for testing a convex property of a fractional coloring.
The first is uniform in the numerator and denominator of the weight.
At the optimum a row can be saved, even at nonintegral weights.
-/
import FracDenom.CoverMatrix

open Finset SimpleGraph
namespace FracDenom
open LPBasis
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p k q n : ℕ} {P : (Finset V → ℝ) → Prop}

structure FracColoring.Subface (g f : FracColoring G) : Prop where
  same : g.weight = f.weight
  support : ∀ I, f.w I = 0 → g.w I = 0
  tight : ∀ v, f.TightAt v → g.TightAt v

namespace CoverMatrix

def extract (k : ℕ) (y : Slot V → ℝ) (I : Finset V) := y (.inl I) / k

lemma extract_encode (f : FracColoring G) (hk : 0 < k) : extract k (encode k f) = f.w := by
  funext I
  exact mul_div_cancel_left₀ _ (show (k:ℝ) ≠ 0 by positivity)

omit [Fintype V] [DecidableEq V] in
lemma mixtures (hp : Mixtures P) (k : ℕ) : Mixtures (fun z => P (extract k z)) := by
  intro x y hx hy u v hu hv he
  have h := hp _ _ hx hy _ _ hu hv he
  convert h using 1
  funext I
  simp only [extract,add_div,← mul_div_assoc]

lemma recover {y : Slot V → ℝ} (f : FracColoring G) (hk : 0 < k)
    (hy : Feas (row G) (fun _ => (k:ℤ)) y) (hw : obj cost y = k*f.weight)
    (hs : ∀ j, encode k f j = 0 → y j = 0) (hb : (supp y).card ≤ n) (hq : Clears q y) :
    ∃ g : FracColoring G, g.w = extract k y ∧ g.Subface f ∧
      (supp g.w).card ≤ n ∧ Clears (k*q) g.w := by
  have hp : (0:ℝ) < k := by positivity
  have sub (I) (hi : f.w I = 0) : y (.inl I) = 0 := hs _ (by simp [encode,hi])
  have he (I : Finset V) : accept G y I = y (.inl I) := by
    by_cases a : G.IsIndepSet (I : Set V)
    · exact ite_eq_left a
    · simp [accept,a,sub I (f.indep I a)]
  have hc (v : V) :
      ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), extract k y I = y (.inr v)/k + 1 := by
    have h := (feasible.mp hy).2 v
    simp only [he] at h
    simp only [extract,← Finset.sum_div,h,add_div,div_self hp.ne']
  let g : FracColoring G := {
    w := extract k y
    nonneg := fun I => div_nonneg (hy.1 _) hp.le
    indep := fun I h => by simp [extract,sub _ (f.indep I h)]
    cover := fun v => by rw [hc]; exact le_add_of_nonneg_left (div_nonneg (hy.1 _) hp.le) }
  refine ⟨g,rfl,⟨?_,fun I hi => by simp [g,extract,sub I hi],?_⟩,?_,?_⟩
  · rw [total] at hw
    simp only [FracColoring.weight,g,extract,← Finset.sum_div,hw,mul_div_cancel_left₀ _ hp.ne']
  · intro v hv
    have he' : y (.inr v) = 0 := hs _ (by rw [encode,show _ = (1:ℝ) from hv,sub_self,mul_zero])
    exact (hc v).trans (by rw [he',zero_div,zero_add])
  · refine le_trans (card_le_card_of_injOn (Sum.inl : Finset V → Slot V) ?_
      Sum.inl_injective.injOn) hb
    intro I hi
    simp only [supp,mem_coe,mem_filter,mem_univ,true_and] at hi ⊢
    exact fun hz => hi (by simp [g,extract,hz])
  · intro I
    obtain ⟨a,ha⟩ := hq (.inl I)
    refine ⟨a,?_⟩
    change ((k*q : ℕ):ℝ) * (y (.inl I)/k) = _
    rw [Nat.cast_mul,mul_comm (k:ℝ),mul_assoc,mul_div_cancel₀ _ hp.ne',ha]

end CoverMatrix
open CoverMatrix

theorem FracColoring.induction_at_weight (f : FracColoring G) (hk : 0 < k)
    (hf : f.weight = (p:ℝ)/k) (hp : Mixtures P)
    (base : ∀ g : FracColoring G, g.Subface f → (supp g.w).card ≤ Fintype.card V + 1 →
      ∀ q, 0 < q → q ≤ rayBound (Fintype.card V + 1) → Clears (k*q) g.w → P g.w) :
    P f.w := by
  rw [← extract_encode f hk]
  refine (encode_fixed f hk hf).induction_on_face (small G) (Nat.succ_pos (Fintype.card V))
    (by simp) (fixed_bounded G _ _) _ (mixtures hp k) ?_
  intro y hy hs hb q hq hq' hw
  obtain ⟨he,ht⟩ := prescribed.mp hy.1
  rw [show (p:ℝ) = k*f.weight by rw [hf,mul_div_cancel₀ _ (by positivity)]] at ht
  obtain ⟨g,hg,hf',hn,hm⟩ := recover f hk he ht hs hb hw
  rw [← hg]
  exact base g hf' hn q hq hq' hm

theorem FracColoring.induction_at_optimum (f : FracColoring G) (hv : Nonempty V)
    (hf : f.weight = fracChromaticNumber G) (hp : Mixtures P)
    (base : ∀ g : FracColoring G, g.Subface f → (supp g.w).card ≤ Fintype.card V →
      ∀ q, 0 < q → q ≤ rayBound (Fintype.card V) → Clears q g.w → P g.w) :
    P f.w := by
  rw [← extract_encode f one_pos]
  have hx := encode_optimal f hf
  refine hx.induction_on_face (fun i => small G (some i)) (Fintype.card_pos_iff.mpr hv)
    le_rfl (optimal_bounded G) _ (mixtures hp 1) ?_
  intro y hy hs hb q hq hq' hw
  have he := le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
  rw [encode_cost] at he
  obtain ⟨g,hg,hf',hn,hm⟩ := recover f one_pos hy.1 he hs hb hw
  rw [← hg]
  rw [one_mul] at hm
  exact base g hf' hn q hq hq' hm

end
end FracDenom
