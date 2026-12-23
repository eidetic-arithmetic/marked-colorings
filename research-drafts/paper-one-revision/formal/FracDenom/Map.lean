/-
Adding isolated vertices does not change the fractional chromatic number
(once it is at least one).  Used to pass from the construction's vertex count
to an arbitrary `N`.
-/
import FracDenom.Basic

open Finset

namespace FracDenom

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Push a weight function forward along a map of vertex sets. -/
def pushW (F : Finset V → Finset W) (w : Finset V → ℝ) (J : Finset W) : ℝ :=
  ∑ I ∈ univ.filter (fun I => F I = J), w I

omit [DecidableEq V] in
lemma sum_pushW (F : Finset V → Finset W) (w : Finset V → ℝ) (g : Finset W → ℝ) :
    ∑ J, pushW F w J * g J = ∑ I, w I * g (F I) := by
  simp only [pushW, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := univ) (g := F) (f := fun I => w I * g (F I))]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I hI => ?_
  rw [(Finset.mem_filter.1 hI).2]

omit [DecidableEq V] in
lemma cov_pushW (F : Finset V → Finset W) (w : Finset V → ℝ) (x : W) :
    cov (pushW F w) x = ∑ I, w I * (if x ∈ F I then 1 else 0) := by
  rw [cov_eq_mul, sum_pushW]

omit [DecidableEq V] [Fintype W] in
lemma pushW_eq_zero (F : Finset V → Finset W) (w : Finset V → ℝ) (J : Finset W)
    (h : ∀ I, F I = J → w I = 0) : pushW F w J = 0 :=
  Finset.sum_eq_zero fun I hI => h I (Finset.mem_filter.1 hI).2

omit [DecidableEq V] [Fintype W] in
lemma pushW_nonneg (F : Finset V → Finset W) {w : Finset V → ℝ} (hw : ∀ I, 0 ≤ w I)
    (J : Finset W) : 0 ≤ pushW F w J :=
  Finset.sum_nonneg fun I _ => hw I

variable (G : SimpleGraph V) (e : V ↪ W)

/-- Pull a coloring of the mapped graph back to `G`. -/
def pullColoring (g : FracColoring (G.map e)) : FracColoring G where
  w := pushW (fun J => univ.filter fun v => e v ∈ J) g.w
  nonneg := pushW_nonneg _ g.nonneg
  indep I hI := by
    apply pushW_eq_zero
    intro J hJ
    by_contra hne
    have hind : (G.map e).IsIndepSet (J : Set W) := by
      by_contra h; exact hne (g.indep J h)
    apply hI
    intro u hu v hv huv hadj
    rw [← hJ] at hu hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact hind hu hv (fun h => huv (e.injective h))
      ((SimpleGraph.map_adj e G _ _).2 ⟨u, v, hadj, rfl, rfl⟩)
  cover v := by
    show 1 ≤ cov (pushW _ g.w) v
    rw [cov_pushW]
    have := g.cover (e v)
    change 1 ≤ cov g.w (e v) at this
    rw [cov_eq_mul] at this
    simpa using this

lemma pullColoring_weight (g : FracColoring (G.map e)) :
    (pullColoring G e g).weight = g.weight := by
  have := sum_pushW (fun J => univ.filter fun v => e v ∈ J) g.w (fun _ => 1)
  simpa [FracColoring.weight, pullColoring] using this

/-- The image of `I` together with every vertex outside the range of `e`. -/
def padSet (I : Finset V) : Finset W := I.map e ∪ univ.filter (fun x => ∀ v, e v ≠ x)

omit [DecidableEq V] in
lemma mem_padSet_self (I : Finset V) (v : V) : e v ∈ padSet e I ↔ v ∈ I := by
  simp [padSet]

/-- Push a coloring of `G` forward, adding all the new isolated vertices to every set.
This needs total weight at least one to cover the new vertices. -/
def padColoring (f : FracColoring G) (hf : 1 ≤ f.weight) : FracColoring (G.map e) where
  w := pushW (padSet e) f.w
  nonneg := pushW_nonneg _ f.nonneg
  indep J hJ := by
    apply pushW_eq_zero
    intro I hI
    by_contra hne
    have hind : G.IsIndepSet (I : Set V) := by by_contra h; exact hne (f.indep I h)
    apply hJ
    rw [← hI]
    intro x hx y hy hxy hadj
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj e G _ _).1 hadj
    simp only [Finset.mem_coe, mem_padSet_self] at hx hy
    exact hind hx hy (fun h => hxy (h ▸ rfl)) huv
  cover x := by
    show 1 ≤ cov (pushW (padSet e) f.w) x
    rw [cov_pushW]
    by_cases hx : ∃ v, e v = x
    · obtain ⟨v, rfl⟩ := hx
      have := f.cover v
      change 1 ≤ cov f.w v at this
      rw [cov_eq_mul] at this
      simpa [mem_padSet_self] using this
    · push Not at hx
      have : ∀ I, x ∈ padSet e I := fun I => by simp [padSet, hx]
      simpa [this, FracColoring.weight] using hf

lemma padColoring_weight (f : FracColoring G) (hf : 1 ≤ f.weight) :
    (padColoring G e f hf).weight = f.weight := by
  have := sum_pushW (padSet e) f.w (fun _ => 1)
  simpa [FracColoring.weight, padColoring] using this

/-- Adding isolated vertices preserves the fractional chromatic number once it is
at least one. -/
theorem fracChromaticNumber_map (hG : 1 ≤ fracChromaticNumber G) :
    fracChromaticNumber (G.map e) = fracChromaticNumber G := by
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_optimal G
    have h1 : 1 ≤ f.weight := hf ▸ hG
    rw [← hf, ← padColoring_weight G e f h1]
    exact fracChromaticNumber_le _
  · apply le_fracChromaticNumber
    intro g
    rw [← pullColoring_weight G e g]
    exact fracChromaticNumber_le _

end FracDenom
