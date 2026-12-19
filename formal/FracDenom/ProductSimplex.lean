/-
The entire fractional face is a simplex. A coefficient measures
mass per letter. Multiplication by the factor fold converts it to
the usual barycentric coordinate.
-/
import FracDenom.ProductForm

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings LPBasis

variable {I : Type} [Fintype I] [DecidableEq I] {p k t : ℕ} {P : I → Layer p k}

structure Weights (P : I → Layer p k) (c : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  exact : ∀ i, c i ≠ 0 → Exact (P i)
  norm : ∑ i, c i*(P i).s = 1

def Face (P : I → Layer p k) (w : Finset (Point P) → ℝ) :=
  ∃ c, Weights P c ∧ Form P w c

theorem mixtures (P : I → Layer p k) : Mixtures (Face P) := by
  rintro u v ⟨c,hc,ec⟩ ⟨d,hd,ed⟩ a b ha hb he
  refine ⟨fun i => a*c i+b*d i,⟨fun i =>
    add_nonneg (mul_nonneg ha (hc.nonneg i)) (mul_nonneg hb (hd.nonneg i)),?_,?_⟩,?_⟩
  · intro i hn
    by_cases e : c i = 0
    · exact hd.exact i (fun h => hn (by rw [e,h]; ring))
    exact hc.exact i e
  · simp only [add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,hc.norm,hd.norm,mul_one,he]
  · intro f
    simp only [add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,ec f,ed f]

variable [Nonempty I] (h : Ratio p k) {c : I → ℝ}

omit [Nonempty I] [DecidableEq I] in
theorem Weights.total (q : Weights P c) (hk : 0 < k) :
    ∑ z : Name P, c z.1 = (p:ℝ)/k := by
  rw [eq_div_iff (by positivity),Fintype.sum_sigma]
  simp only [sum_const,card_univ,Letter,Fintype.card_fin,nsmul_eq_mul]
  conv_rhs => rw [← one_mul (p:ℝ),← q.norm]
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : c i = 0
  · rw [e]; ring
  have hr : (p:ℝ)*(P i).s = (k:ℝ)*(P i).n := by
    exact_mod_cast (show p*(P i).s = k*(P i).n from q.exact i e)
  linear_combination -(c i)*hr

omit [Nonempty I] in
theorem Weights.cover (q : Weights P c) (v : Point P) :
    ∑ z ∈ univ.filter (fun z : Name P => v ∈ column z), c z.1 = 1 := by
  rw [sum_filter,Fintype.sum_sigma,← q.norm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mem_column,shows,← sum_filter]
  rw [show (univ.filter fun a => a ∈ (v i).val) = (v i).val by ext; simp]
  simp [(v i).property,mul_comm]

theorem Weights.realize (q : Weights P c) (hk : 0 < k) :
    ∃ f : FracColoring (graph P), f.weight = (p:ℝ)/k ∧ Form P f.w c := by
  obtain ⟨f,hf,he⟩ := frac_of_family (column (P := P)) (fun z => c z.1)
    (fun z => q.nonneg _) (fun z _ => column_indep z) (fun v => (q.cover v).ge)
  exact ⟨f,hf.trans (q.total hk),he⟩

include h

theorem fold_face (ht : 0 < k*t) (f : Fold (graph P) (Fin (p*t)) (k*t)) :
    Face P (f.fractional ht).w := by
  obtain ⟨m,e,hm,hs,_,he⟩ := decompose h f (Fintype.card_fin _)
  have hr (u v) : e u ∈ f.colors v ↔ shows u.1 v := by
    rw [← he]
    exact (mem_map' e.toEmbedding).trans (by simp [block])
  refine ⟨fun i => (m i:ℝ)/(k*t:ℕ),⟨fun _ => by positivity,
    fun i he => hm _ (fun e => he (by simp [e])),?_⟩,?_⟩
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,← Nat.cast_mul,← Nat.cast_sum]
    rw [div_eq_iff (by positivity),one_mul]
    exact_mod_cast hs
  · intro q
    apply mul_left_cancel₀ (show ((k*t:ℕ):ℝ) ≠ 0 by positivity)
    rw [f.readout ht,sum_names e hr q,Finset.mul_sum]
    exact sum_congr rfl fun z _ => by rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem face (f : FracColoring (graph P)) (hf : f.weight = (p:ℝ)/k) : Face P f.w := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  refine f.induction_at_weight h.den hf (mixtures P) ?_
  intro g hg _ q hq _ hc
  have hd := h.den
  have he : ((k*q:ℕ):ℝ) * g.weight = (p*q:ℕ) := by
    rw [hg.same,hf,Nat.cast_mul,Nat.cast_mul]; field_simp
  obtain ⟨u,hu⟩ := cleared_fold (Nat.mul_pos hd hq) hc he
    (fun v => hg.tight v (tight h P f hf v))
  rw [← hu]
  exact fold_face h _ u

theorem simplex (w : Finset (Point P) → ℝ) :
    (∃ f : FracColoring (graph P), f.weight = (p:ℝ)/k ∧ f.w = w) ↔
    ∃! c, Weights P c ∧ Form P w c := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨c,hc,he⟩ := face h f hf
    exact ⟨c,⟨hc,he⟩,fun _ hd => hd.2.unique h he⟩
  · rintro ⟨c,⟨hc,he⟩,_⟩
    obtain ⟨f,hf,ef⟩ := hc.realize h.den
    exact ⟨f,hf,ef.ext he⟩

end FracDenom.Palettes
