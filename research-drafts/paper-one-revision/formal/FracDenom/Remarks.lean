/-
The remarks and examples of the paper that are not numbered results.

* `rise_from_one`, `rise_from_two`: from `χ_f = 1` or `2` one edge cannot cause a small rise.
* `path_example`: the bound of the veto lemma can be strict.
* `three_iff_cliqueFree`: at maximum degree three, `χ_f > 3` exactly when there is a `K₄`.
* `half_example`: the graph on 33 vertices which forces an event of mass `1/2`.
* `monoid_example`: a finitely generated monoid of frequencies that is not saturated.
-/
import FracDenom.SharpPalette
import FracDenom.Semifreq3
import FracDenom.OneInThree

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace FracDenom.Remarks

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The weight of the sets with a property. -/
noncomputable def ms (f : FracColoring G) (P : Finset V → Prop) [DecidablePred P] : ℝ :=
  ∑ I, if P I then f.w I else 0

section Mass
variable (f : FracColoring G)

lemma ms_mono {P Q : Finset V → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ I, f.w I ≠ 0 → P I → Q I) : ms f P ≤ ms f Q := by
  refine Finset.sum_le_sum fun I _ => ?_
  have h0 := f.nonneg I
  by_cases hw : f.w I = 0
  · simp [hw]
  · by_cases hP : P I
    · simp [hP, h I hw hP]
    · rw [ite_eq_right hP]; split_ifs <;> simp [h0]

lemma ms_or {P Q : Finset V → Prop} [DecidablePred P] [DecidablePred Q] :
    ms f (fun I => P I ∨ Q I) ≤ ms f P + ms f Q := by
  unfold ms
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  have h0 := f.nonneg I
  by_cases hP : P I <;> by_cases hQ : Q I <;> simp [hP, hQ, h0]

lemma one_le_ms (v : V) : 1 ≤ ms f (fun I => v ∈ I) := by
  have := f.cover v
  rwa [Finset.sum_filter] at this

/-- Sets missing both ends of an edge have weight at most the excess over two. -/
lemma ms_miss {u v : V} (h : G.Adj u v) : ms f (fun I => u ∉ I ∧ v ∉ I) ≤ f.weight - 2 := by
  have hu := one_le_ms f u
  have hv := one_le_ms f v
  have : ms f (fun I => u ∈ I) + ms f (fun I => v ∈ I) + ms f (fun I => u ∉ I ∧ v ∉ I) ≤
      f.weight := by
    unfold ms FracColoring.weight
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h1 : u ∈ I <;> by_cases h2 : v ∈ I
    · have : f.w I = 0 := f.indep I fun hi => hi h1 h2 h.ne h
      simp [this]
    all_goals simp [h1, h2]
  linarith

/-- Along a walk of length `2 k`, membership is lost with weight at most `k` times the excess. -/
lemma ms_walk : ∀ (k : ℕ) {x y : V} (p : G.Walk x y), p.length = 2 * k →
    ms f (fun I => x ∈ I ∧ y ∉ I) ≤ k * (f.weight - 2) := by
  intro k
  induction k with
  | zero =>
    intro x y p hp
    obtain rfl := Walk.eq_of_length_eq_zero (by simpa using hp)
    have : ms f (fun I => x ∈ I ∧ x ∉ I) = 0 := Finset.sum_eq_zero fun I _ => by simp
    rw [this]; simp
  | succ k ih =>
    intro x y p hp
    match p, hp with
    | .cons h (.cons (v := z) h' q), hp =>
      have hq : q.length = 2 * k := by simp only [Walk.length_cons] at hp; omega
      have h1 : ms f (fun I => x ∈ I ∧ z ∉ I) ≤ f.weight - 2 :=
        (ms_mono f fun I hI hxz => ⟨fun hc => hI (f.indep I fun hi => hi hxz.1 hc h.ne h),
          hxz.2⟩).trans (ms_miss f h')
      have h2 : ms f (fun I => x ∈ I ∧ y ∉ I) ≤
          ms f (fun I => (x ∈ I ∧ z ∉ I) ∨ (z ∈ I ∧ y ∉ I)) := ms_mono f fun I _ hI => by tauto
      have h3 := h2.trans (ms_or f)
      have h4 := ih q hq
      push_cast; linarith

end Mass

/-- If an edge joins the ends of a walk of length `2 k`, the excess over two is at least `1/k`. -/
lemma odd_rise {x y : V} (p : G.Walk x y) {k : ℕ} (hp : p.length = 2 * k) (hxy : x ≠ y) :
    (1 : ℝ) ≤ k * (fracChromaticNumber (G ⊔ edge x y) - 2) := by
  obtain ⟨f, hf⟩ := exists_optimal (G ⊔ edge x y)
  have h1 := ms_walk f k (p.mapLe le_sup_left) (by simpa using hp)
  have hadj : (G ⊔ edge x y).Adj x y := Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩)
  have h2 : ms f (fun I => x ∈ I) ≤ ms f (fun I => x ∈ I ∧ y ∉ I) :=
    ms_mono f fun I hI hx => ⟨hx, fun hy => hI (f.indep I fun hi => hi hx hy hxy hadj)⟩
  rw [← hf]
  exact (one_le_ms f x).trans (h2.trans h1)

/-- **From `χ_f = 1` one edge raises to two.** -/
theorem rise_from_one (hG : fracChromaticNumber G = 1) (x y : V)
    (hlt : fracChromaticNumber G < fracChromaticNumber (G ⊔ edge x y)) :
    fracChromaticNumber (G ⊔ edge x y) = 2 := by
  classical
  have hno : ∀ u v, ¬ G.Adj u v := fun u v h => by
    have hc := card_le_fracChromaticNumber_of_isClique (G := G) (K := {u, v}) (by
      rw [Finset.coe_pair]; exact isClique_pair.2 fun _ => h)
    rw [Finset.card_pair h.ne, hG] at hc; norm_num at hc
  have hxy : x ≠ y := by
    rintro rfl
    simp at hlt
  refine le_antisymm ?_ ?_
  · have := fracChromaticNumber_le_of_coloring (G ⊔ edge x y) (d := 2)
      (fun v => if v = x then 0 else 1) (fun u v h => by
        rcases h with h | h
        · exact absurd h (hno u v)
        · rcases ((edge_adj ..).1 h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy.symm])
    exact_mod_cast this
  · have hc := card_le_fracChromaticNumber_of_isClique (G := G ⊔ edge x y) (K := {x, y}) (by
      rw [Finset.coe_pair]
      exact isClique_pair.2 fun _ => Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩))
    rw [Finset.card_pair hxy] at hc; exact_mod_cast hc

/-- **From `χ_f = 2` one edge causes a rise of at least `2 / N`, or none.** -/
theorem rise_from_two (hG : fracChromaticNumber G = 2) (x y : V)
    (hlt : fracChromaticNumber G < fracChromaticNumber (G ⊔ edge x y)) :
    2 / (Fintype.card V : ℝ) ≤ fracChromaticNumber (G ⊔ edge x y) - fracChromaticNumber G := by
  classical
  have hxy : x ≠ y := by rintro rfl; simp at hlt
  obtain ⟨c, hc⟩ := Sharp.proper_of_le_two (G := G) (b := 2) le_rfl (by exact_mod_cast hG)
  let c' : V → Bool := fun v => decide (c v = 0)
  have hc' : ∀ {u v}, G.Adj u v → c' u ≠ c' v := by
    intro u v h he
    have h1 := hc u v h
    have h2 : (c u = 0) ↔ (c v = 0) := by simpa [c'] using he
    apply h1; omega
  -- no proper coloring of the larger graph with two colors
  have hnot : ∀ g : V → Bool, ¬ ∀ u v, (G ⊔ edge x y).Adj u v → g u ≠ g v := by
    intro g hg
    have := fracChromaticNumber_le_of_coloring (G ⊔ edge x y) (d := 2)
      (fun v => if g v then 0 else 1) (fun u v h => by
        have := hg u v h
        cases hu : g u <;> cases hv : g v <;> simp_all)
    rw [hG] at hlt
    exact absurd hlt (not_lt.2 (by exact_mod_cast this))
  have hreach : G.Reachable x y := by
    by_contra hr
    by_cases hcol : c' x = c' y
    · refine hnot (fun v => if G.Reachable x v then !c' v else c' v) fun u v h => ?_
      rcases h with h | h
      · have : G.Reachable x u ↔ G.Reachable x v :=
          ⟨fun hu => hu.trans h.reachable, fun hv => hv.trans h.symm.reachable⟩
        have := hc' h
        by_cases hu : G.Reachable x u <;> simp_all
      · rcases ((edge_adj ..).1 h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hr, hcol]
    · refine hnot c' fun u v h => ?_
      rcases h with h | h
      · exact hc' h
      · rcases ((edge_adj ..).1 h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hcol, Ne.symm hcol]
  have hcol : c' x = c' y := by
    by_contra hcol
    refine hnot c' fun u v h => ?_
    rcases h with h | h
    · exact hc' h
    · rcases ((edge_adj ..).1 h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hcol, Ne.symm hcol]
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hlen : p.1.length < Fintype.card V := p.2.length_lt
  have heven : Even p.1.length := ((Coloring.mk c' hc').even_length_iff_congr p.1).2 (by
    show c' x = true ↔ c' y = true
    rw [hcol])
  obtain ⟨k, hk⟩ := heven
  have h := odd_rise p.1 (k := k) (by omega) hxy
  set ε := fracChromaticNumber (G ⊔ edge x y) - 2 with hε
  have hεpos : 0 < ε := by rw [hG] at hlt; linarith
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have h2k : (2 * k : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 2 * k ≤ Fintype.card V)
  rw [hG, div_le_iff₀ hN]
  nlinarith

/-- **Degree three.**  At maximum degree three, `χ_f ≤ 3` exactly when there is no `K₄`. -/
theorem three_iff_cliqueFree (hΔ : DegLE G 3) : fracChromaticNumber G ≤ 3 ↔ G.CliqueFree 4 := by
  classical
  constructor
  · intro h s hs
    have := card_le_fracChromaticNumber_of_isClique hs.1
    rw [hs.2] at this; norm_num at this; linarith
  · intro h
    obtain ⟨c, hc⟩ := Brooks.brooks (G := G) (d := 3) le_rfl (fun v => by
      have h1 := hΔ v
      have h2 : G.neighborSet v = ((univ.filter (G.Adj v) : Finset V) : Set V) := by ext u; simp
      rwa [h2, Set.ncard_coe_finset] at h1) h univ
    have := fracChromaticNumber_le_of_coloring G c fun u v huv =>
      hc u (Finset.mem_univ _) v (Finset.mem_univ _) huv
    exact_mod_cast this

/-- **The smallest forced half** has 33 vertices. -/
theorem half_example : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (a b : V), Fintype.card V = 33 ∧ fracChromaticNumber G = 3 ∧
      ∀ f : FracColoring G, f.weight = 3 → eventMass f.w {a} {b} = 1 / 2 := by
  refine ⟨_, inferInstance, inferInstance, Sectors.graph Sharp.halfSys, (Sectors.anchor, 0),
    (Sectors.row (Sum.inl 0) false, 1), ?_, Sectors.chi_eq Sharp.halfSys Sharp.half_meets,
    fun f hf => ?_⟩
  · rw [Sectors.card_vertices]; rfl
  · obtain ⟨Ω, _, p, σ, hm, hx⟩ := (Sectors.transfer_real Sharp.halfSys
      (fun w => eventMass f.w Sectors.markA (Sectors.markB w))).1 ⟨f, hf, fun _ => rfl⟩
    have h := hx 0
    rw [Sharp.half_forced hm] at h
    simpa [TableSystem.mark] using h.symm

/-! ### The six-vertex path -/

/-- The path on six vertices. -/
def path6 : SimpleGraph (Fin 6) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel path6.Adj := fun u v => by unfold path6; infer_instance

/-- Half weights on a list of sets. -/
noncomputable def halves {G : SimpleGraph (Fin 6)} (S : Finset (Finset (Fin 6)))
    (hi : ∀ I ∈ S, G.IsIndepSet (I : Set (Fin 6)))
    (hc : ∀ v, 2 ≤ (S.filter fun I => v ∈ I).card) : FracColoring G where
  w I := if I ∈ S then 1 / 2 else 0
  nonneg I := by split_ifs <;> norm_num
  indep I h := by
    have : I ∉ S := fun hS => h (hi I hS)
    simp [this]
  cover v := by
    have : ∑ I ∈ univ.filter (fun I : Finset (Fin 6) => v ∈ I), (if I ∈ S then (1 / 2 : ℝ) else 0) =
        (S.filter fun I => v ∈ I).card * (1 / 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 3; ext I; simp [and_comm]
    rw [this]
    have h2 : (2 : ℝ) ≤ (S.filter fun I => v ∈ I).card := by exact_mod_cast hc v
    linarith

/-- **The veto bound can be strict.**  On the path `0 1 2 3 4 5`, every optimal coloring gives the
event of `0` and `4` mass one, but joining them raises `χ_f` by only one half. -/
theorem path_example : fracChromaticNumber path6 = 2 ∧
    (∀ f : FracColoring path6, f.weight = 2 → eventMass f.w {0} {4} = 1) ∧
    fracChromaticNumber (path6 ⊔ edge 0 4) = 5 / 2 := by
  have hp : ∃ p : path6.Walk 0 4, p.length = 2 * 2 :=
    ⟨.cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
      (.cons (v := 4) (by decide) .nil))), rfl⟩
  obtain ⟨p, hp⟩ := hp
  refine ⟨le_antisymm ?_ ?_, fun f hf => ?_, le_antisymm ?_ ?_⟩
  · have := fracChromaticNumber_le_of_coloring path6 (d := 2)
      (fun v => ⟨v.val % 2, Nat.mod_lt _ (by norm_num)⟩) (by decide)
    exact_mod_cast this
  · have := card_le_fracChromaticNumber_of_isClique (G := path6) (K := {0, 1}) (by
      rw [Finset.coe_pair]; exact isClique_pair.2 fun _ => by decide)
    rw [Finset.card_pair (by decide)] at this
    exact_mod_cast this
  · have h1 := ms_walk f 2 p hp
    rw [hf, sub_self, mul_zero] at h1
    have h01 : path6.Adj 0 1 := by decide
    have hsplit : eventMass f.w {0} {4} + ms f (fun I => 0 ∈ I ∧ 4 ∉ I) = ms f (fun I => 0 ∈ I) := by
      unfold eventMass ms
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases h0 : (0 : Fin 6) ∈ I <;> by_cases h4 : (4 : Fin 6) ∈ I <;> simp [MeetsBoth, h0, h4]
    have hnn : 0 ≤ ms f (fun I => 0 ∈ I ∧ 4 ∉ I) :=
      Finset.sum_nonneg fun I _ => by split_ifs; exacts [f.nonneg I, le_rfl]
    have hle : ms f (fun I => 0 ∈ I) + ms f (fun I => 1 ∈ I) ≤ f.weight := by
      unfold ms FracColoring.weight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun I _ => ?_
      by_cases h0 : (0 : Fin 6) ∈ I <;> by_cases h4 : (1 : Fin 6) ∈ I
      · have : f.w I = 0 := f.indep I fun hi => hi h0 h4 h01.ne h01
        simp [this]
      all_goals simp [h0, h4, f.nonneg I]
    have ha := one_le_ms f 0
    have hb := one_le_ms f 1
    rw [hf] at hle
    linarith
  · let S : Finset (Finset (Fin 6)) := {{0, 2, 5}, {1, 3, 5}, {2, 4}, {0, 3, 5}, {1, 4}}
    have hadj : ∀ I ∈ S, ∀ u ∈ I, ∀ v ∈ I, ¬ (path6.Adj u v ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)) := by
      decide
    let g : FracColoring (path6 ⊔ edge 0 4) := halves S (fun I hI u hu v hv _ h => by
      refine hadj I hI u hu v hv ?_
      rcases h with h | h
      · exact Or.inl h
      · rcases ((edge_adj ..).1 h).1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)) (by decide)
    have hw : g.weight = 5 / 2 := by
      show ∑ I, (if I ∈ S then (1 / 2 : ℝ) else 0) = _
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        show S.card = 5 from by decide]
      norm_num
    rw [← hw]; exact fracChromaticNumber_le g
  · have := odd_rise p hp (by decide)
    push_cast at this; linarith

/-! ### A monoid that is not saturated -/

/-- The generators `(1,0,0)`, `(1,1,1)`, `(2,0,2)`, `(2,2,0)`, `(3,1,0)`. -/
def gens : Set (ℕ × (Fin 2 → ℕ)) :=
  {(1, ![0, 0]), (1, ![1, 1]), (2, ![0, 2]), (2, ![2, 0]), (3, ![1, 0])}

/-- The monoid they generate. -/
def mon : AddSubmonoid (ℕ × (Fin 2 → ℕ)) := AddSubmonoid.closure gens

lemma mon_bound : ∀ p ∈ mon, ∀ i, p.2 i ≤ p.1 := by
  intro p hp
  induction hp using AddSubmonoid.closure_induction with
  | mem p hp =>
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> simp
  | zero => intro i; simp
  | add p q _ _ hp hq => intro i; exact Nat.add_le_add (hp i) (hq i)

lemma not_mem : (1, ![1, 0]) ∉ mon := by
  have key : ∀ p ∈ mon, p = 0 ∨ 2 ≤ p.1 ∨ p = (1, ![0, 0]) ∨ p = (1, ![1, 1]) := by
    intro p hp
    induction hp using AddSubmonoid.closure_induction with
    | mem p hp => rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    | zero => simp
    | add p q _ _ hp hq =>
      rcases hp with rfl | hp | rfl | rfl
      · simpa using hq
      · right; left; simp only [Prod.fst_add]; omega
      all_goals
        rcases hq with rfl | hq | rfl | rfl
        · simp
        · right; left; simp only [Prod.fst_add]; omega
        · right; left; simp
        · right; left; simp
  intro h
  rcases key _ h with h | h | h | h
  · simp at h
  · simp at h
  · have := congrFun (congrArg Prod.snd h) 0; simp at this
  · have := congrFun (congrArg Prod.snd h) 1; simp at this

/-- **Corollary 6.1 covers monoids that are not saturated.**  Here `(1,1,0)` is missing, although
its double and its sum with `(2,0,0)` are present.  Some graph with `χ_f = 3` and degree at most
four has exactly this monoid of counts; each single mark takes every value from `0` to `s` at
every scale `s`, yet no coloring at scale one has the counts `(1,0)`. -/
theorem monoid_example :
    (1, ![1, 0]) ∉ mon ∧ 2 • ((1, ![1, 0]) : ℕ × (Fin 2 → ℕ)) ∈ mon ∧
    ((1, ![1, 0]) : ℕ × (Fin 2 → ℕ)) + 2 • (1, ![0, 0]) ∈ mon ∧ 2 • (1, ![0, 0]) ∈ mon ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin 2 → Finset V), fracChromaticNumber G = 3 ∧ DegLE G 4 ∧
      (∀ p : ℕ × (Fin 2 → ℕ), p ∈ mon ↔
        ∃ lam : IntColoring G 3 p.1, ∀ i, intEvent lam.w A₀ (B i) = p.2 i) ∧
      (∀ s j, j ≤ s → ∀ i, ∃ lam : IntColoring G 3 s, intEvent lam.w A₀ (B i) = j) ∧
      ¬ ∃ lam : IntColoring G 3 1, intEvent lam.w A₀ (B 0) = 1 ∧ intEvent lam.w A₀ (B 1) = 0 := by
  have g1 : (1, ![0, 0]) ∈ mon := AddSubmonoid.subset_closure (by simp [gens])
  have g2 : (1, ![1, 1]) ∈ mon := AddSubmonoid.subset_closure (by simp [gens])
  have g4 : (2, ![2, 0]) ∈ mon := AddSubmonoid.subset_closure (by simp [gens])
  have g5 : (3, ![1, 0]) ∈ mon := AddSubmonoid.subset_closure (by simp [gens])
  refine ⟨not_mem, ?_, ?_, mon.nsmul_mem g1 2, ?_⟩
  · convert g4 using 1; ext i <;> [rfl; (fin_cases i <;> rfl)]
  · convert g5 using 1; ext i <;> [rfl; (fin_cases i <;> rfl)]
  have hfg : mon.FG := (AddSubmonoid.fg_iff _).2 ⟨gens, rfl, by unfold gens; exact Set.toFinite _⟩
  obtain ⟨V, i1, i2, G, A₀, B, hχ, hd, -, -, hm⟩ := (Base3.semifreq3_degree4 mon mon_bound
    ⟨_, g1, fun h => by simpa using congrArg Prod.fst h⟩).1 hfg
  refine ⟨V, i1, i2, G, A₀, B, hχ, hd, hm, fun s j hj i => ?_, ?_⟩
  · have h : (s, ![j, j]) ∈ mon := by
      have := mon.add_mem (mon.nsmul_mem g2 j) (mon.nsmul_mem g1 (s - j))
      convert this using 1
      ext i
      · simp; omega
      · fin_cases i <;> simp
    obtain ⟨lam, hl⟩ := (hm _).1 h
    refine ⟨lam, (hl i).trans ?_⟩
    fin_cases i <;> rfl
  · rintro ⟨lam, h0, h1⟩
    refine not_mem ((hm (1, ![1, 0])).2 ⟨lam, fun i => ?_⟩)
    fin_cases i
    · exact h0
    · exact h1

end FracDenom.Remarks
