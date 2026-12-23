/-
Why three colors and degree four cannot be improved (lower bounds for the sharp budgets).

If `χ_f(G) = b` and either `b ≤ 2` or every degree is at most `b`, then `G` has an integral
optimal coloring already at scale one.  Its event counts are integers, so no such graph can
force an event of mass `1/2`.
-/
import FracDenom.Integral
import FracDenom.Brooks

open Finset

namespace FracDenom.Sharp

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A proper coloring with `b` colors is an integral coloring at scale one. -/
theorem intColoring_of_proper {b : ℕ} (c : V → Fin b) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    Nonempty (IntColoring G b 1) := by
  classical
  let S : Fin b → Finset V := fun k => univ.filter fun v => c v = k
  refine ⟨⟨fun I => (univ.filter fun k => S k = I).card, fun I hI => ?_, ?_, fun v => ?_⟩⟩
  · obtain ⟨k, hk⟩ := Finset.card_ne_zero.1 hI
    rw [← (Finset.mem_filter.1 hk).2]
    intro u hu v hv _ huv
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact hc u v huv (hu.trans hv.symm)
  · have := Finset.card_eq_sum_card_fiberwise (f := S) (s := univ) (t := univ)
      (fun _ _ => Finset.mem_univ _)
    rw [← this]; simp
  · have hm : S (c v) ∈ univ.filter (fun I : Finset V => v ∈ I) := by simp [S]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun I => (univ.filter fun k => S k = I).card) (fun _ _ => Nat.zero_le _) hm)
    exact Finset.card_pos.2 ⟨c v, by simp⟩

/-- At weight two, a supported set contains an end of every edge. -/
lemma edge_hit (f : FracColoring G) (hf : f.weight = 2) {I : Finset V} (hI : f.w I ≠ 0)
    {u v : V} (huv : G.Adj u v) : u ∈ I ∨ v ∈ I := by
  by_contra! h
  have hpos : 0 < f.w I := lt_of_le_of_ne (f.nonneg I) (Ne.symm hI)
  have hle : ∀ J, (if u ∈ J then f.w J else 0) + (if v ∈ J then f.w J else 0)
      + (if J = I then f.w J else 0) ≤ f.w J := by
    intro J
    have h0 := f.nonneg J
    by_cases hJ : J = I
    · subst hJ; simp [h.1, h.2]
    · by_cases hu : u ∈ J
      · by_cases hv : v ∈ J
        · have : f.w J = 0 := f.indep J fun hi => hi hu hv huv.ne huv
          simp [this]
        · simp [hu, hv, hJ]
      · by_cases hv : v ∈ J <;> simp [hu, hv, hJ, h0]
  have hs := Finset.sum_le_sum fun J (_ : J ∈ (univ : Finset (Finset V))) => hle J
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_ite_eq' univ I] at hs
  have h1 := f.cover u
  have h2 := f.cover v
  simp only [Finset.mem_univ, ite_true] at hs
  unfold FracColoring.weight at hf
  linarith

/-- A graph with `χ_f = b ≤ 2` is properly `b`-colorable. -/
theorem proper_of_le_two {b : ℕ} (hb : b ≤ 2) (hχ : fracChromaticNumber G = b) :
    ∃ c : V → Fin b, ∀ u v, G.Adj u v → c u ≠ c v := by
  obtain ⟨f, hf⟩ := exists_optimal G
  rw [hχ] at hf
  have edge : ∀ u v, G.Adj u v → 2 ≤ b := fun u v huv => by
    have hK : G.IsClique (({u, v} : Finset V) : Set V) := by
      simp [SimpleGraph.isClique_insert, huv]
    have := card_le_fracChromaticNumber_of_isClique hK
    rw [hχ, Finset.card_pair huv.ne] at this
    exact_mod_cast this
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · exact ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  have hpos : 0 < b := by
    have hK : G.IsClique (({v0} : Finset V) : Set V) := by simp
    have := card_le_fracChromaticNumber_of_isClique hK
    rw [hχ, Finset.card_singleton] at this
    exact_mod_cast this
  by_cases h2 : 2 ≤ b
  · obtain rfl : b = 2 := le_antisymm hb h2
    obtain ⟨I, hI⟩ : ∃ I, f.w I ≠ 0 := by
      by_contra! h
      have : f.weight = 0 := Finset.sum_eq_zero fun I _ => h I
      rw [hf] at this; norm_num at this
    refine ⟨fun v => if v ∈ I then 0 else 1, fun u v huv => ?_⟩
    have hi : G.IsIndepSet (I : Set V) := by
      by_contra h; exact hI (f.indep I h)
    rcases edge_hit f (by exact_mod_cast hf) hI huv with h | h
    · have : v ∉ I := fun hv => hi h hv huv.ne huv
      simp [h, this]
    · have : u ∉ I := fun hu => hi hu h huv.ne huv
      simp [h, this]
  · exact ⟨fun _ => ⟨0, hpos⟩, fun u v huv => absurd (edge u v huv) h2⟩

/-- **The obstruction.**  With at most two colors, or with degrees at most the palette, an
optimal coloring exists at scale one. -/
theorem scale_one {b : ℕ} (hχ : fracChromaticNumber G = b) (h : b ≤ 2 ∨ DegLE G b) :
    Nonempty (IntColoring G b 1) := by
  classical
  by_cases hb : b ≤ 2
  · obtain ⟨c, hc⟩ := proper_of_le_two hb hχ
    exact intColoring_of_proper c hc
  · have hd : DegLE G b := h.resolve_left hb
    have hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ b := fun v => by
      have := hd v
      rwa [show G.neighborSet v = ↑(univ.filter (G.Adj v)) by ext; simp,
        Set.ncard_coe_finset] at this
    have hcf : G.CliqueFree (b + 1) := fun t ht => by
      have := card_le_fracChromaticNumber_of_isClique ht.isClique
      rw [ht.card_eq, hχ] at this
      have : b + 1 ≤ b := by exact_mod_cast this
      omega
    obtain ⟨c, hc⟩ := Brooks.brooks (by omega) hdeg hcf univ
    exact intColoring_of_proper c fun u v huv =>
      hc u (Finset.mem_univ _) v (Finset.mem_univ _) huv

/-- An integral coloring at scale one, read with real weights. -/
def toFrac {b : ℕ} (l : IntColoring G b 1) : FracColoring G where
  w I := l.w I
  nonneg _ := Nat.cast_nonneg _
  indep I hI := by
    by_contra h; exact hI (l.indep I fun h0 => h (by simp [h0]))
  cover v := by exact_mod_cast l.cover v

lemma toFrac_weight {b : ℕ} (l : IntColoring G b 1) : (toFrac l).weight = b := by
  have := l.total
  rw [mul_one] at this
  simp only [FracColoring.weight, toFrac]; exact_mod_cast this

lemma toFrac_event {b : ℕ} (l : IntColoring G b 1) (A B : Finset V) :
    eventMass (toFrac l).w A B = intEvent l.w A B := by
  simp [eventMass, intEvent, toFrac]

/-- **Sharpness.**  A graph with `χ_f = b` that forces an event of mass `1/2` has `b ≥ 3` and a
vertex of degree greater than `b`; in particular its maximum degree is at least four. -/
theorem half_needs {b : ℕ} (hχ : fracChromaticNumber G = b) (A B : Finset V)
    (hforce : ∀ f : FracColoring G, f.weight = b → eventMass f.w A B = 1 / 2) :
    3 ≤ b ∧ ¬ DegLE G b ∧ ¬ DegLE G 3 := by
  have key : ¬ (b ≤ 2 ∨ DegLE G b) := fun h => by
    obtain ⟨l⟩ := scale_one hχ h
    have := hforce (toFrac l) (toFrac_weight l)
    rw [toFrac_event] at this
    have h2 : (2 * intEvent l.w A B : ℝ) = 1 := by rw [this]; norm_num
    have : 2 * intEvent l.w A B = 1 := by exact_mod_cast h2
    omega
  push Not at key
  exact ⟨by omega, key.2, fun h => key.2 (h.of_le (by omega))⟩

/-- At base three, a rise into `(3, 4)` needs a vertex of degree at least four. -/
theorem rise3_needs_degree (H : SimpleGraph V) (hΔ : DegLE H 3)
    (h3 : 3 < fracChromaticNumber H) : 4 ≤ fracChromaticNumber H := by
  rcases chi_gap H (by norm_num) hΔ with h | h
  · push_cast at h; linarith
  · push_cast at h; linarith

end FracDenom.Sharp
