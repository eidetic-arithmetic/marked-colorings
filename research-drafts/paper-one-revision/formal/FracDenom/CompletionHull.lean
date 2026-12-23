/-
For every graph at any rational price, exact fractional coverages
give the convex hull of the normalized whole records. Testing only
the bounded scales suffices, even if the price is above optimum.
-/
import FracDenom.ReleaseCutoff

open Finset SimpleGraph
namespace FracDenom.Tables
open LPBasis

variable {M V J I : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : M → V} {p k t : ℕ} {z : Record M}
    {y : Word M → ℝ}

noncomputable def normalized (k : ℕ) (z : Record M) (b : Word M) := (z.2 b:ℝ)/(k*z.1:ℕ)
def directions (k : ℕ) (H : AddSubmonoid (Record M)) : Set (Word M → ℝ) :=
  {y | ∃ z ∈ H, 0 < z.1 ∧ normalized k z = y}

def exactSet (G : SimpleGraph V) (a : M → V) (p k : ℕ) : Set (Word M → ℝ) :=
  {y | ∃ f : FracColoring G, f.weight = (p:ℝ)/k ∧
    (∀ v, f.TightAt v) ∧ observe a f.w = y}

omit [DecidableEq M] in
theorem observe_sum (a : M → V) (x w : Finset V → ℝ) (c d : ℝ) :
    observe a (fun I => c*x I+d*w I) = c • observe a x + d • observe a w := by
  funext b; simp [observe,sum_add_distrib,← mul_sum]

omit [DecidableEq M] in
theorem exact_convex : Convex ℝ (exactSet G a p k) := by
  rintro x ⟨f,hf,ht,rfl⟩ y ⟨g,hg,hu,rfl⟩ c d hc hd e
  let w (I) := c*f.w I + d*g.w I
  have he (v) : load w v = 1 := by
    have h : load f.w v = 1 := ht v
    have h' : load g.w v = 1 := hu v
    unfold load at *
    simp only [w,sum_add_distrib,← mul_sum,h,h',mul_one,e]
  let r : FracColoring G :=
    ⟨w,fun I => add_nonneg (mul_nonneg hc (f.nonneg I)) (mul_nonneg hd (g.nonneg I)),
     fun I hi => by simp [w,f.indep I hi,g.indep I hi],fun v => (he v).ge⟩
  refine ⟨r,?_,he,observe_sum a _ _ _ _⟩
  change ∑ I, w I = _
  simp only [w,sum_add_distrib,← mul_sum]
  change c*f.weight+d*g.weight = _
  rw [hf,hg,← add_mul,e,one_mul]

omit [DecidableEq M] in
theorem normalize_seen (hk : 0 < k) (hz : z ∈ spectrum p k G a) (ht : 0 < z.1) :
    normalized k z ∈ exactSet G a p k := by
  obtain ⟨Ω,i,j,f,hn,he⟩ := (spectrum_iff G a _).mp hz
  have hs := Nat.mul_pos hk ht
  refine ⟨f.fractional hs,?_,f.fractional_tight hs,?_⟩
  · rw [f.fractional_weight,hn]; push_cast; field_simp
  · funext b
    rw [normalized,← he]
    simp [Fold.fractional,observe,← sum_div]

omit [DecidableEq M] in
theorem convex_test (hk : 0 < k) {C : Set (Word M → ℝ)} (hc : Convex ℝ C)
    (ht : ∀ z ∈ spectrum p k G a, 0 < z.1 → z.1 ≤ height (Fintype.card V) → normalized k z ∈ C) :
    exactSet G a p k ⊆ C := by
  rintro y ⟨f,hf,hf',rfl⟩
  have hm : Mixtures (fun w => observe a w ∈ C) := by
    intro x w hx hw c d hp hq e
    rw [observe_sum]
    exact hc hx hw hp hq e
  refine f.induction_at_weight hk hf hm ?_
  intro g hg _ q hq hb hh
  have he : ((k*q:ℕ):ℝ)*g.weight = (p*q:ℕ) := by
    rw [hg.same,hf,Nat.cast_mul,Nat.cast_mul]; field_simp
  obtain ⟨u,hu⟩ := cleared_fold (Nat.mul_pos hk hq) hh he (fun v => hg.tight v (hf' v))
  have hz : (q,observe a u.mult) ∈ spectrum p k G a :=
    (spectrum_iff G a _).mpr ⟨_,inferInstance,inferInstance,u,Fintype.card_fin _,rfl⟩
  have hw : normalized k (q,observe a u.mult) = observe a g.w := by
    rw [← hu]; funext b; simp [normalized,observe,Fold.fractional,← sum_div]
  rw [← hw]
  exact ht _ hz hq hb

omit [DecidableEq M] in
theorem exact_hull (hk : 0 < k) :
    exactSet G a p k = convexHull ℝ (directions k (spectrum p k G a)) := by
  refine Set.Subset.antisymm (convex_test hk (convex_convexHull ℝ _) ?_)
    (convexHull_min ?_ exact_convex)
  · exact fun z hz ht _ => subset_convexHull ℝ _ ⟨z,hz,ht,rfl⟩
  rintro y ⟨z,hz,ht,rfl⟩
  exact normalize_seen hk hz ht

variable [Fintype I] {D : Family J M} {A : ListOf p k D I} {T : Finset J} {L : ℕ}

theorem Setting.convex (e : Setting A T L G a) (hk : 0 < k) :
    AtWeight G a ((p:ℝ)/k) y ↔ y ∈ convexHull ℝ (directions k (D T)) := by
  have hx : D T = spectrum p k G a := by ext z; rw [spectrum_iff,e.exact]
  rw [hx,← exact_hull hk]
  exact ⟨fun ⟨f,hf,he⟩ => ⟨f,hf,e.tight f hf,he⟩,
    fun ⟨f,hf,_,he⟩ => ⟨f,hf,he⟩⟩

end FracDenom.Tables
