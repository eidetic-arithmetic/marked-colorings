/-
Basic analytic facts about fractional colorings:
existence, attainment of the infimum, the clique lower bound, and the
"veto" lemma (forbidding one joint event raises the optimum by at most its mass,
and strictly if every optimal coloring gives it positive mass).
-/
import FracDenom.Defs

open Finset

namespace FracDenom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Coverage of a vertex. -/
def cov (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I

lemma cov_eq_mul (w : Finset V → ℝ) (v : V) :
    cov w v = ∑ I, w I * (if v ∈ I then 1 else 0) := by
  simp [cov, Finset.sum_filter, mul_ite]

lemma cov_eq (w : Finset V → ℝ) (v : V) :
    cov w v = ∑ I, if v ∈ I then w I else 0 := by
  simp [cov, Finset.sum_filter]

/-! ### Existence -/

/-- The coloring by singletons. -/
def singletonColoring (G : SimpleGraph V) : FracColoring G where
  w I := if I.card = 1 then 1 else 0
  nonneg I := by split_ifs <;> norm_num
  indep I hI := by
    split_ifs with h
    · exfalso; apply hI
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      simp [SimpleGraph.IsIndepSet]
    · rfl
  cover v := by
    rw [Finset.sum_eq_single {v}]
    · simp
    · intro I hI hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      split_ifs with h
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
        simp at hI; subst hI; exact absurd rfl hne
      · rfl
    · simp

lemma FracColoring.weight_nonneg (f : FracColoring G) : 0 ≤ f.weight :=
  Finset.sum_nonneg fun I _ => f.nonneg I

lemma range_nonempty : (Set.range (FracColoring.weight (G := G))).Nonempty :=
  ⟨_, singletonColoring G, rfl⟩

lemma range_bddBelow : BddBelow (Set.range (FracColoring.weight (G := G))) :=
  ⟨0, by rintro _ ⟨f, rfl⟩; exact f.weight_nonneg⟩

lemma fracChromaticNumber_le (f : FracColoring G) : fracChromaticNumber G ≤ f.weight :=
  csInf_le range_bddBelow ⟨f, rfl⟩

lemma le_fracChromaticNumber {x : ℝ} (h : ∀ f : FracColoring G, x ≤ f.weight) :
    x ≤ fracChromaticNumber G :=
  le_csInf range_nonempty (by rintro _ ⟨f, rfl⟩; exact h f)

/-! ### Attainment -/

lemma w_le_weight (f : FracColoring G) (I : Finset V) : f.w I ≤ f.weight :=
  Finset.single_le_sum (fun J _ => f.nonneg J) (Finset.mem_univ I)

/-- The infimum is attained. -/
theorem exists_optimal (G : SimpleGraph V) :
    ∃ f : FracColoring G, f.weight = fracChromaticNumber G := by
  classical
  set C : ℝ := (singletonColoring G).weight
  let S : Set (Finset V → ℝ) :=
    (⋂ I : Finset V, {w | 0 ≤ w I}) ∩
      (⋂ I : Finset V, ⋂ (_ : ¬ G.IsIndepSet (I : Set V)), {w | w I = 0}) ∩
      (⋂ v, {w | 1 ≤ cov w v}) ∩ {w | ∑ I, w I ≤ C}
  have memS : ∀ w, w ∈ S ↔ (∀ I, 0 ≤ w I) ∧ (∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → w I = 0) ∧
      (∀ v, 1 ≤ cov w v) ∧ ∑ I, w I ≤ C := by
    intro w; simp [S, and_assoc]
  have hclosed : IsClosed S := by
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact isClosed_iInter fun I => isClosed_le continuous_const (continuous_apply I)
    · exact isClosed_iInter fun I => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply I) continuous_const
    · exact isClosed_iInter fun v => isClosed_le continuous_const
        (continuous_finsetSum _ fun I _ => continuous_apply I)
    · exact isClosed_le (continuous_finsetSum _ fun I _ => continuous_apply I) continuous_const
  have hsub : S ⊆ Set.pi Set.univ (fun _ => Set.Icc 0 C) := by
    intro w hw
    rw [memS] at hw
    obtain ⟨h0, -, -, hC⟩ := hw
    intro I _
    exact ⟨h0 I, (Finset.single_le_sum (fun J _ => h0 J) (Finset.mem_univ I)).trans hC⟩
  have hcompact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : S.Nonempty := by
    refine ⟨(singletonColoring G).w, (memS _).2 ⟨(singletonColoring G).nonneg,
      (singletonColoring G).indep, (singletonColoring G).cover, le_rfl⟩⟩
  obtain ⟨w₀, hw₀, hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_finsetSum _ fun I _ => continuous_apply I).continuousOn
  obtain ⟨h0, hi, hc, hC⟩ := (memS w₀).1 hw₀
  let f₀ : FracColoring G := ⟨w₀, h0, hi, hc⟩
  refine ⟨f₀, le_antisymm ?_ (fracChromaticNumber_le f₀)⟩
  apply le_fracChromaticNumber
  intro f
  by_cases hf : f.weight ≤ C
  · exact hmin ((memS f.w).2 ⟨f.nonneg, f.indep, f.cover, hf⟩)
  · exact hC.trans (le_of_lt (not_le.mp hf))

/-! ### Double counting and the clique bound -/

lemma sum_cov (w : Finset V → ℝ) (K : Finset V) :
    ∑ v ∈ K, cov w v = ∑ I, w I * ((I ∩ K).card : ℝ) := by
  simp_rw [cov_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Finset.filter_mem_eq_inter, Finset.inter_comm]

omit [Fintype V] in
lemma card_inter_le_one_of_indep_clique {I K : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hK : G.IsClique (K : Set V)) : (I ∩ K).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [Finset.mem_inter] at ha hb
  exact hI ha.1 hb.1 hab (hK ha.2 hb.2 hab)

/-- Every term `w I * |I ∩ K|` is at most `w I` when `K` is a clique. -/
lemma term_le (f : FracColoring G) {K : Finset V} (hK : G.IsClique (K : Set V)) (I : Finset V) :
    f.w I * ((I ∩ K).card : ℝ) ≤ f.w I := by
  by_cases hI : G.IsIndepSet (I : Set V)
  · have := card_inter_le_one_of_indep_clique hI hK
    calc f.w I * ((I ∩ K).card : ℝ) ≤ f.w I * 1 := by
          apply mul_le_mul_of_nonneg_left _ (f.nonneg I); exact_mod_cast this
      _ = f.w I := mul_one _
  · simp [f.indep I hI]

/-- A clique of size `k` forces weight at least `k`. -/
theorem card_le_weight_of_isClique (f : FracColoring G) {K : Finset V}
    (hK : G.IsClique (K : Set V)) : (K.card : ℝ) ≤ f.weight := by
  calc (K.card : ℝ) = ∑ v ∈ K, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ K, cov f.w v := Finset.sum_le_sum fun v _ => f.cover v
    _ = ∑ I, f.w I * ((I ∩ K).card : ℝ) := sum_cov _ _
    _ ≤ ∑ I, f.w I := Finset.sum_le_sum fun I _ => term_le f hK I

theorem card_le_fracChromaticNumber_of_isClique {K : Finset V}
    (hK : G.IsClique (K : Set V)) : (K.card : ℝ) ≤ fracChromaticNumber G :=
  le_fracChromaticNumber fun f => card_le_weight_of_isClique f hK

/-! ### Monotonicity under adding edges -/

/-- A coloring of a supergraph is a coloring of the subgraph. -/
def FracColoring.ofLE {G' : SimpleGraph V} (h : G ≤ G') (f : FracColoring G') :
    FracColoring G where
  w := f.w
  nonneg := f.nonneg
  indep I hI := f.indep I fun hG' => hI fun _ ha _ hb hab hadj => hG' ha hb hab (h hadj)
  cover := f.cover

/-! ### The veto lemma -/

/-- The graph obtained by joining every vertex of `A` to every vertex of `B`. -/
def joinAB (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel (fun a b => a ∈ A ∧ b ∈ B)

omit [Fintype V] [DecidableEq V] in
lemma le_joinAB (A B : Finset V) : G ≤ joinAB G A B := le_sup_left

/-- `I` meets both `A` and `B`. -/
def MeetsBoth (A B I : Finset V) : Prop := (I ∩ A).Nonempty ∧ (I ∩ B).Nonempty

instance (A B I : Finset V) : Decidable (MeetsBoth A B I) := by
  unfold MeetsBoth; infer_instance

/-- The mass of the joint event "meets `A` and meets `B`". -/
def eventMass (w : Finset V → ℝ) (A B : Finset V) : ℝ :=
  ∑ I ∈ univ.filter (MeetsBoth A B), w I

omit [Fintype V] [DecidableEq V] in
lemma joinAB_adj {A B : Finset V} {a b : V} :
    (joinAB G A B).Adj a b ↔ G.Adj a b ∨ (a ≠ b ∧ ((a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B))) := by
  simp [joinAB, SimpleGraph.fromRel_adj]

omit [Fintype V] in
lemma indep_joinAB_of_not_meets {A B I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (h : ¬ MeetsBoth A B I) : (joinAB G A B).IsIndepSet (I : Set V) := by
  intro a ha b hb hab hadj
  rw [joinAB_adj] at hadj
  rcases hadj with hadj | ⟨-, ⟨haA, hbB⟩ | ⟨hbA, haB⟩⟩
  · exact hI ha hb hab hadj
  · exact h ⟨⟨a, Finset.mem_inter.2 ⟨ha, haA⟩⟩, ⟨b, Finset.mem_inter.2 ⟨hb, hbB⟩⟩⟩
  · exact h ⟨⟨b, Finset.mem_inter.2 ⟨hb, hbA⟩⟩, ⟨a, Finset.mem_inter.2 ⟨ha, haB⟩⟩⟩

omit [Fintype V] in
lemma indep_joinAB_sdiff {A B I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (joinAB G A B).IsIndepSet ((I \ B : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at ha hb
  rw [joinAB_adj] at hadj
  rcases hadj with hadj | ⟨-, ⟨-, hbB⟩ | ⟨-, haB⟩⟩
  · exact hI ha.1 hb.1 hab hadj
  · exact hb.2 hbB
  · exact ha.2 haB

omit [Fintype V] in
lemma indep_joinAB_inter {A B I : Finset V} (hAB : Disjoint A B)
    (hI : G.IsIndepSet (I : Set V)) :
    (joinAB G A B).IsIndepSet ((I ∩ B : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at ha hb
  rw [joinAB_adj] at hadj
  rcases hadj with hadj | ⟨-, ⟨haA, -⟩ | ⟨hbA, -⟩⟩
  · exact hI ha.1 hb.1 hab hadj
  · exact Finset.disjoint_left.1 hAB haA ha.2
  · exact Finset.disjoint_left.1 hAB hbA hb.2

/-- The split weights: every set meeting both `A` and `B` is replaced by its
part outside `B` and its part inside `B`. -/
def splitW (w : Finset V → ℝ) (A B : Finset V) (J : Finset V) : ℝ :=
  ∑ I, w I * (if MeetsBoth A B I then
      (if J = I \ B then 1 else 0) + (if J = I ∩ B then 1 else 0)
    else (if J = I then 1 else 0))

lemma sum_ind_eq (X : Finset V) (g : Finset V → ℝ) :
    ∑ J, g J * (if J = X then 1 else 0) = g X := by
  simp

/-- The split coloring of `joinAB G A B`. -/
def splitColoring (f : FracColoring G) {A B : Finset V} (hAB : Disjoint A B) :
    FracColoring (joinAB G A B) where
  w := splitW f.w A B
  nonneg J := Finset.sum_nonneg fun I _ => mul_nonneg (f.nonneg I) (by split_ifs <;> norm_num)
  indep J hJ := by
    apply Finset.sum_eq_zero
    intro I _
    by_cases hI : G.IsIndepSet (I : Set V)
    · have h1 : J ≠ I \ B := fun h => hJ (h ▸ indep_joinAB_sdiff hI)
      have h2 : J ≠ I ∩ B := fun h => hJ (h ▸ indep_joinAB_inter hAB hI)
      by_cases h : MeetsBoth A B I
      · simp [h, h1, h2]
      · have h3 : J ≠ I := fun h' => hJ (h' ▸ indep_joinAB_of_not_meets hI h)
        simp [h, h3]
    · simp [f.indep I hI]
  cover v := by
    have key : cov (splitW f.w A B) v = cov f.w v := by
      rw [cov_eq_mul, cov_eq_mul]
      simp only [splitW, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      by_cases hm : MeetsBoth A B I
      · simp only [hm, ite_true, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases hvB : v ∈ B <;> by_cases hvI : v ∈ I <;> simp [hvB, hvI]
      · simp only [hm, ite_false]
        rw [Finset.sum_eq_single I (fun J _ hJ => by simp [hJ]) (by simp)]
        simp
    have := f.cover v
    unfold cov at key
    rw [key]; exact this

lemma splitColoring_weight (f : FracColoring G) {A B : Finset V} (hAB : Disjoint A B) :
    (splitColoring f hAB).weight = f.weight + eventMass f.w A B := by
  simp only [FracColoring.weight, splitColoring, splitW, eventMass]
  rw [Finset.sum_comm, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_sum]
  split_ifs with hm
  · simp [Finset.sum_add_distrib]; ring
  · simp

/-- **Veto lemma, upper half.** -/
theorem fracChromaticNumber_joinAB_le (f : FracColoring G) {A B : Finset V}
    (hAB : Disjoint A B) :
    fracChromaticNumber (joinAB G A B) ≤ f.weight + eventMass f.w A B := by
  rw [← splitColoring_weight f hAB]; exact fracChromaticNumber_le _

/-- **Veto lemma, lower half.** If every optimal coloring gives the joint event
positive mass, joining `A` to `B` strictly raises the fractional chromatic number. -/
theorem lt_fracChromaticNumber_joinAB {A B : Finset V} (hAB : Disjoint A B)
    (hpos : ∀ f : FracColoring G, f.weight = fracChromaticNumber G → 0 < eventMass f.w A B) :
    fracChromaticNumber G < fracChromaticNumber (joinAB G A B) := by
  obtain ⟨f', hf'⟩ := exists_optimal (joinAB G A B)
  let g : FracColoring G := f'.ofLE (le_joinAB A B)
  have hle : fracChromaticNumber G ≤ fracChromaticNumber (joinAB G A B) := by
    rw [← hf']; exact fracChromaticNumber_le g
  refine lt_of_le_of_ne hle fun heq => ?_
  have hopt : g.weight = fracChromaticNumber G := by rw [heq, ← hf']; rfl
  have hE := hpos g hopt
  -- some set of positive weight meets both, but it is independent in the join
  obtain ⟨I, hI, hwI⟩ : ∃ I ∈ univ.filter (MeetsBoth A B), g.w I ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : eventMass g.w A B = 0 := Finset.sum_eq_zero hcon
    linarith
  have hind : (joinAB G A B).IsIndepSet (I : Set V) := by
    by_contra hni; exact hwI (f'.indep I hni)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.1 hI).2
  rw [Finset.mem_inter] at ha hb
  have hab : a ≠ b := fun h => Finset.disjoint_left.1 hAB ha.2 (h ▸ hb.2)
  exact hind ha.1 hb.1 hab ((joinAB_adj).2 (Or.inr ⟨hab, Or.inl ⟨ha.2, hb.2⟩⟩))

/-! ### Denominators -/

/-- A rational number in `(b, b + ε]` has denominator at least `1/ε`. -/
lemma denom_ge {b : ℤ} {x ε : ℝ} (h1 : (b : ℝ) < x) (h2 : x ≤ b + ε) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hx : x = p / q) : 1 ≤ ε * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlt : (b : ℝ) * q < p := by
    rw [hx, lt_div_iff₀ hq'] at h1; exact h1
  have hlt' : b * (q : ℤ) < p := by exact_mod_cast hlt
  have hle : (b : ℝ) * q + 1 ≤ p := by exact_mod_cast hlt'
  have : (p : ℝ) ≤ (b + ε) * q := by rw [hx, div_le_iff₀ hq'] at h2; exact h2
  nlinarith

end FracDenom
