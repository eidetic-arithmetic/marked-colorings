/-
The realization theorem: one compiler from quota circuits to graphs.

A *quota circuit* is a circuit `C` (`Circuit.lean`) with quota outputs `out j` carrying
quotas `hq j / 2`, `hq j ≤ 2`.  A *trial* is an assignment obeying the gate equations, and a
*quota-meeting distribution* (`Meets`) is a probability distribution on trials in which every
`out j` is true with probability `hq j / 2`.

The circuit is compiled once: reduced Tseitin CNF split into three- and two-literal clauses (`Circuit.lit3`,
`Circuit.lit2`), the signal graph with its clause gadgets (`Signal.lean`), six-entry vertex and quota tables (`Palette6.system6`), and the splitting into
paths of copies (`Split.lean`).  The result `graph C out hq` has, for every observed variable
`o`, a marked pair `markA` (the colour-0 entries of the first copy of the table of `T`) and
`markB o` (those of the first copy of the table of `o⁺`), and:

* `chi_eq`: `χ_f = 6` as soon as some quota-meeting distribution exists;
* `opt_sound`: every optimal fractional colouring comes from a quota-meeting distribution
  `ν`, with `E_{A,B_o} = 2 ν(o)` for every `o` simultaneously;
* `opt_complete`: every quota-meeting distribution gives an optimal colouring with these
  event masses;
* `int_complete`: `2s` trials meeting the quotas exactly give an integral optimal colouring
  at scale `s` whose event counts are the numbers of trials with `o` true;
* `deg`, `deg_join`: maximum degree at most `17`, also after joining `markA` to one `markB o`;
* `card_Vtx`: at most `6 (5 + 8 |Var| + 27 |Cl₃| + 12 |Cl₂| + 5 |J|)` vertices, `Cl₃`, `Cl₂` the
  three- and two-literal reduced clauses.

The same statements for the unsplit system (`sound0`, `complete0`, `card_tab0`), with no
degree bound and fewer vertices, give the sharpest constant in Theorem A.
Theorems 1.2 and 1.4 are instances: the Walsh circuit (`Key6.lean`) and the circuit of the
binary polytope program (`Universal.lean`).
-/
import FracDenom.Degree6
import FracDenom.Integral
import FracDenom.Circuit

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Realize

open Palette6 Signal LabeledSystem TableSystem

variable {Var J : Type} [Fintype Var] [DecidableEq Var] [Fintype J] [DecidableEq J]
  (C : Circuit Var) (out : J → Var) (hq : J → ℕ)

/-! ### The compiled system -/

/-- Tables of the unsplit system. -/
abbrev Tab := Tab6 Var C.Cl3 C.Cl2 J

/-- The six-entry labeled system of the circuit (reduced Tseitin CNF). -/
noncomputable abbrev sys : LabeledSystem (Tab C (J := J)) 6 Λ6 :=
  system6 (Var := Var) (Cl := C.Cl3) (Cl₂ := C.Cl2) (J := J) C.lit3 C.lit2 out hq

/-- Its links. -/
noncomputable abbrev links : Finset (Tab C (J := J) × Tab C (J := J)) :=
  links6 (Var := Var) (Cl := C.Cl3) (Cl₂ := C.Cl2) (J := J) C.lit3 C.lit2 out

/-- The split system. -/
noncomputable abbrev split := (sys C out hq).split (links C out)

/-- Vertices of the graph. -/
abbrev Vtx := SplitT (links C out) × Fin 6

/-- **The graph of a quota circuit.** -/
noncomputable abbrev graph : SimpleGraph (Vtx C out) := (split C out hq).toTables.graph

/-- The table of `T`, first copy. -/
noncomputable abbrev tA' : SplitT (links C out) := base (links C out) (tA6 (Cl := C.Cl3) (Cl₂ := C.Cl2) (J := J))

/-- The table of `o⁺`, first copy. -/
noncomputable abbrev tB' (o : Var) : SplitT (links C out) :=
  base (links C out) (tB6 (Cl := C.Cl3) (Cl₂ := C.Cl2) (J := J) o)

/-- The marked pair in the table of `T`. -/
noncomputable def markA : Finset (Vtx C out) :=
  mark (tA' C out) ((split C out hq).entries (tA' C out) S0)

/-- The marked pair in the table of `o⁺`. -/
noncomputable def markB (o : Var) : Finset (Vtx C out) :=
  mark (tB' C out o) ((split C out hq).entries (tB' C out o) S0)

/-- **Quota-meeting distributions** on trials. -/
def Meets {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → Var → Bool) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ (∀ ω, p ω ≠ 0 → C.Eqns (σ ω)) ∧
    ∀ j, ∑ ω, p ω * ind (σ ω (out j)) = hq j / 2

/-- The probability of `o`. -/
noncomputable def pr {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → Var → Bool) (o : Var) : ℝ :=
  ∑ ω, p ω * ind (σ ω o)

variable {C out hq}

lemma tA'_ne_tB' (o : Var) : tA' C out ≠ tB' C out o := by
  intro h; have := congrArg Sigma.fst h; simp [tA', tB', base] at this

instance : Nonempty (SplitT (links C out)) := ⟨tA' C out⟩

instance : Nonempty (Tab C (J := J)) := ⟨tA6⟩

variable (hh : ∀ j, hq j ≤ 2)
include hh

/-! ### The unsplit system -/

/-- Balanced distributions of the unsplit system come from quota-meeting distributions. -/
theorem sound0 {μ : (Tab C (J := J) → Fin 6) → ℝ} (hμ : (sys C out hq).toTables.Balanced μ) :
    ∃ (p : (Tab C (J := J) → Λ6) → ℝ) (σ : (Tab C (J := J) → Λ6) → Var → Bool),
      Meets C out hq p σ ∧ ∀ o, eventProb μ tA6 (tB6 o) ((sys C out hq).entries tA6 S0)
        ((sys C out hq).entries (tB6 o) S0) = pr p σ o / 3 := by
  obtain ⟨p, σ, hp, htot, hsat, hq', hobs⟩ :=
    trials6_of_feasible C.lit3 C.lit2 out hq hh ((sys C out hq).feasible_of_balanced hμ)
  refine ⟨p, σ, ⟨hp, htot, fun ω h => (C.sat2_iff_eqns _).1 (hsat ω h), hq'⟩, fun o => ?_⟩
  rw [← labelProb_pushLab]
  have := hobs o
  unfold pr; linarith

/-- Quota-meeting distributions give balanced distributions of the unsplit system. -/
theorem complete0 {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → Var → Bool}
    (hm : Meets C out hq p σ) :
    ∃ μ, (sys C out hq).toTables.Balanced μ ∧ ∀ o, eventProb μ tA6 (tB6 o)
      ((sys C out hq).entries tA6 S0) ((sys C out hq).entries (tB6 o) S0) = pr p σ o / 3 := by
  obtain ⟨hp, htot, heq, hq'⟩ := hm
  obtain ⟨ρ, hρ, hobs⟩ := feasible6_of_trials C.lit3 C.lit2 out hq hh p σ hp htot
    (fun ω h => (C.sat2_iff_eqns _).2 (heq ω h)) hq'
  refine ⟨_, (sys C out hq).balanced_of_feasible hρ (by norm_num), fun o => ?_⟩
  rw [eventProb_liftLab _ hρ _ _ _ _ (by norm_num)]
  have := hobs o
  unfold pr; linarith

/-! ### The split system -/

/-- **Soundness at the level of balanced distributions.** -/
theorem sound {μ : (SplitT (links C out) → Fin 6) → ℝ}
    (hμ : (split C out hq).toTables.Balanced μ) :
    ∃ (p : (Tab C (J := J) → Λ6) → ℝ) (σ : (Tab C (J := J) → Λ6) → Var → Bool),
      Meets C out hq p σ ∧ ∀ o, eventProb μ (tA' C out) (tB' C out o)
        ((split C out hq).entries (tA' C out) S0)
        ((split C out hq).entries (tB' C out o) S0) = pr p σ o / 3 := by
  have hcov := links6_cover (Var := Var) (Cl := C.Cl3) (Cl₂ := C.Cl2) (J := J) C.lit3 C.lit2 out hq
  have hρ := LabeledSystem.feasible_unsplit hcov ((split C out hq).feasible_of_balanced hμ)
  obtain ⟨p, σ, hp, htot, hsat, hq', hobs⟩ := trials6_of_feasible C.lit3 C.lit2 out hq hh hρ
  refine ⟨p, σ, ⟨hp, htot, fun ω h => (C.sat2_iff_eqns _).1 (hsat ω h), hq'⟩, fun o => ?_⟩
  rw [← (split C out hq).labelProb_pushLab, ← LabeledSystem.labelProb_unsplit]
  have := hobs o
  unfold pr; linarith

/-- **Completeness at the level of balanced distributions.** -/
theorem complete {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → Var → Bool}
    (hm : Meets C out hq p σ) :
    ∃ μ, (split C out hq).toTables.Balanced μ ∧ ∀ o, eventProb μ (tA' C out) (tB' C out o)
      ((split C out hq).entries (tA' C out) S0)
      ((split C out hq).entries (tB' C out o) S0) = pr p σ o / 3 := by
  obtain ⟨hp, htot, heq, hq'⟩ := hm
  obtain ⟨ρ, hρ, hobs⟩ := feasible6_of_trials C.lit3 C.lit2 out hq hh p σ hp htot
    (fun ω h => (C.sat2_iff_eqns _).2 (heq ω h)) hq'
  have hρ' := LabeledSystem.feasible_split (Lk := links C out) hρ
  refine ⟨_, (split C out hq).balanced_of_feasible hρ' (by norm_num), fun o => ?_⟩
  rw [eventProb_liftLab _ hρ' _ _ _ _ (by norm_num), LabeledSystem.labelProb_split]
  have := hobs o
  unfold pr; linarith

/-- **`χ_f = 6`** once some distribution meets the quotas. -/
theorem chi_eq {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → Var → Bool}
    (hm : Meets C out hq p σ) : fracChromaticNumber (graph C out hq) = 6 := by
  obtain ⟨μ, hμ, -⟩ := complete hh hm
  have := (split C out hq).toTables.fracChromaticNumber_eq hμ (by norm_num)
  exact_mod_cast this

/-- **Optimal colourings come from quota-meeting distributions**, with `E_{A,B_o} = 2 ν(o)`. -/
theorem opt_sound (f : FracColoring (graph C out hq)) (hf : f.weight = 6) :
    ∃ (p : (Tab C (J := J) → Λ6) → ℝ) (σ : (Tab C (J := J) → Λ6) → Var → Bool),
      Meets C out hq p σ ∧ ∀ o, eventMass f.w (markA C out hq) (markB C out hq o) = 2 * pr p σ o := by
  have hf' : f.weight = ((6 : ℕ) : ℝ) := by rw [hf]; norm_num
  obtain ⟨p, σ, hm, hev⟩ := sound hh ((split C out hq).toTables.balanced_of_optimal (by norm_num) f hf')
  refine ⟨p, σ, hm, fun o => ?_⟩
  rw [markA, markB, (split C out hq).toTables.eventMass_eq_of_optimal (by norm_num) f hf', hev o]
  push_cast; ring

/-- **Quota-meeting distributions give optimal colourings** with `E_{A,B_o} = 2 ν(o)`. -/
theorem opt_complete {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → Var → Bool}
    (hm : Meets C out hq p σ) :
    ∃ f : FracColoring (graph C out hq), f.weight = 6 ∧
      ∀ o, eventMass f.w (markA C out hq) (markB C out hq o) = 2 * pr p σ o := by
  obtain ⟨μ, hμ, hev⟩ := complete hh hm
  refine ⟨(split C out hq).toTables.coloringOf hμ (by norm_num), ?_, fun o => ?_⟩
  · rw [coloringOf_weight]; norm_num
  · rw [markA, markB, coloringOf_eventMass, hev o]; push_cast; ring

/-- **Integral completeness**: `2s` trials meeting the quotas exactly give an integral optimal
colouring at scale `s` whose event counts are the numbers of trials with `o` true. -/
theorem int_complete {s : ℕ} (τ : Fin (2 * s) → Var → Bool) (heq : ∀ k, C.Eqns (τ k))
    (hquota : ∀ j, (univ.filter fun k => τ k (out j) = true).card = hq j * s) :
    ∃ lam : IntColoring (graph C out hq) 6 s, ∀ o,
      intEvent lam.w (markA C out hq) (markB C out hq o) =
        (univ.filter fun k => τ k o = true).card := by
  classical
  have hsat : ∀ k, Signal.Sat C.lit3 C.lit2 (τ k) := fun k => (C.sat2_iff_eqns _).2 (heq k)
  obtain ⟨hcons, hmarg, hev⟩ := family6 C.lit3 C.lit2 out hq hh τ hsat hquota
  obtain ⟨hcons', hmarg'⟩ := family_split (sys C out hq) (links C out) _ hcons hmarg
  obtain ⟨lam, hlam⟩ := (split C out hq).intColoring_of_labels (by norm_num) _ hcons' hmarg'
  refine ⟨lam, fun o => ?_⟩
  rw [markA, markB, hlam, ← hev o]
  rfl

omit hh in
/-- Every graph of the construction has `χ_f ≥ 6` (a table is a clique of six). -/
theorem six_le_chi : (6 : ℝ) ≤ fracChromaticNumber (graph C out hq) := by
  have hK := (split C out hq).toTables.tableSet_isClique (tA' C out)
  have := card_le_fracChromaticNumber_of_isClique (G := graph C out hq) hK
  rw [tableSet_card] at this
  exact_mod_cast this

/-! ### Degrees and marks -/

/-- **Maximum degree at most `17`.** -/
theorem deg : DegLE (graph C out hq) 17 :=
  degree_split6 C.lit3 C.lit2 out hq hh

omit hh in
lemma card_entries_vertex (x : U Var C.Cl3 C.Cl2) :
    ((split C out hq).entries (base (links C out) (Sum.inl x)) S0).card = 2 := by
  classical
  have : (split C out hq).entries (base (links C out) (Sum.inl x)) S0 =
      univ.filter fun e : Fin 6 => (vlab6 e).1 = 0 := by
    ext e; simp [LabeledSystem.entries, S0, base, system6_lab_inl]
  rw [this]; exact card_vlab6_color 0

omit hh in
lemma card_markA : (markA C out hq).card = 2 := by
  rw [markA, card_mark]; exact card_entries_vertex _

omit hh in
lemma card_markB (o : Var) : (markB C out hq o).card = 2 := by
  rw [markB, card_mark]; exact card_entries_vertex _

omit hh in
lemma disjoint_marks (o : Var) : Disjoint (markA C out hq) (markB C out hq o) :=
  mark_disjoint (tA'_ne_tB' o) _ _

/-- **Maximum degree at most `17` after joining `markA` to one `markB o`.** -/
theorem deg_join (o : Var) : DegLE (joinAB (graph C out hq) (markA C out hq) (markB C out hq o)) 17 := by
  classical
  have hbase : ∀ (x : U Var C.Cl3 C.Cl2) (e : Fin 6),
      (sys C out hq).locDeg (links C out) (Sum.inl x) 0 e ≤ 13 := by
    intro x e
    have h1 : (sys C out hq).locDeg (links C out) (Sum.inl x) 0 e ≤
        9 + 4 * eqNb (links C out) (Sum.inl x) 0 := locDeg_vertex C.lit3 C.lit2 out hq hh x 0 e
    have h2 : eqNb (links C out) (Sum.inl x) 0 ≤ 1 := LabeledSystem.eqNb_zero (links C out) (Sum.inl x)
    omega
  have hall := deg hh (C := C) (out := out)
  intro x
  refine (ncard_joinAB_le _ _ _ x).trans ?_
  rw [card_markA, card_markB]
  have hx := hall x
  by_cases hxA : x ∈ markA C out hq
  · have hxB : x ∉ markB C out hq o := Finset.disjoint_left.1 (disjoint_marks o) hxA
    have h1 := (mem_mark.1 hxA).1
    have hn := (sys C out hq).neighbor_split_le (links C out) x
    rw [h1] at hn
    have := hbase (pal 0) x.2
    rw [ite_eq_left hxA, ite_eq_right hxB]
    have : ((graph C out hq).neighborSet x).ncard ≤ 13 := le_trans hn this
    omega
  · by_cases hxB : x ∈ markB C out hq o
    · have h1 := (mem_mark.1 hxB).1
      have hn := (sys C out hq).neighbor_split_le (links C out) x
      rw [h1] at hn
      have := hbase (litV (o, true)) x.2
      rw [ite_eq_right hxA, ite_eq_left hxB]
      have : ((graph C out hq).neighborSet x).ncard ≤ 13 := le_trans hn this
      omega
    · rw [ite_eq_right hxA, ite_eq_right hxB]
      have : ((graph C out hq).neighborSet x).ncard ≤ 17 := hx
      omega

/-! ### Size -/

omit hh in
lemma card_tab0 : Fintype.card (Tab C (J := J)) =
    3 + 2 * Fintype.card Var + 5 * Fintype.card C.Cl3 + 2 * Fintype.card C.Cl2 + Fintype.card J := by
  simp only [Tab, Tab6, U, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

omit hh in
/-- **Size**: tables after splitting. -/
lemma card_splitT : Fintype.card (SplitT (links C out)) ≤
    5 + 8 * Fintype.card Var + 27 * Fintype.card C.Cl3 + 12 * Fintype.card C.Cl2 + 5 * Fintype.card J := by
  have hS : Fintype.card (SplitT (links C out)) ≤ Fintype.card (Tab C (J := J)) +
      (links C out).card := card_splitT_le (links C out)
  have hL : (links C out).card ≤ 2 * (3 * Fintype.card Var + 11 * Fintype.card C.Cl3 + 5 * Fintype.card C.Cl2 + 1 +
      2 * Fintype.card J) := card_links6 (Var := Var) (Cl := C.Cl3) (Cl₂ := C.Cl2) (J := J) C.lit3 C.lit2 out
  have hT := card_tab0 (C := C) (J := J)
  omega

omit hh in
/-- **Size**: vertices of the graph. -/
lemma card_Vtx : Fintype.card (Vtx C out) ≤
    6 * (5 + 8 * Fintype.card Var + 27 * Fintype.card C.Cl3 + 12 * Fintype.card C.Cl2 + 5 * Fintype.card J) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have := card_splitT (C := C) (out := out)
  omega

end FracDenom.Realize

namespace FracDenom

open Realize TableSystem

/-- **Universality for quota circuits** (paper Theorem B).  For a quota circuit whose
quotas can be met and observed variables `o₁, …, oₘ`, one graph with `χ_f = 6` and maximum
degree at most `17`, of size linear in the circuit, has marked pairs whose event masses over
the optimal face are exactly twice the observation frequencies of the quota-meeting
distributions.  Theorem A′ is the case of a single forced observation frequency, and
Theorem C the case of the circuit of a polytope program. -/
theorem circuit_universal {Var J : Type} [Fintype Var] [DecidableEq Var] [Fintype J]
    [DecidableEq J] (C : Circuit Var) (out : J → Var) (hq : J → ℕ) (hh : ∀ j, hq j ≤ 2)
    {m : ℕ} (obs : Fin m → Var)
    (hfeas : ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → Var → Bool), Meets C out hq p σ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin m → Finset V),
      fracChromaticNumber G = 6 ∧ DegLE G 17 ∧
      (∀ i, Disjoint A₀ (B i) ∧ DegLE (joinAB G A₀ (B i)) 17) ∧
      A₀.card = 2 ∧ (∀ i, (B i).card = 2) ∧
      (∀ x : Fin m → ℝ,
        (∃ f : FracColoring G, f.weight = 6 ∧ ∀ i, eventMass f.w A₀ (B i) = x i) ↔
          ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → Var → Bool),
            Meets C out hq p σ ∧ ∀ i, x i = 2 * pr p σ (obs i)) ∧
      Fintype.card V ≤
        6 * (5 + 8 * Fintype.card Var + 27 * Fintype.card C.Cl3 + 12 * Fintype.card C.Cl2 + 5 * Fintype.card J) := by
  classical
  obtain ⟨Ω, _, p, σ, hm⟩ := hfeas
  refine ⟨Vtx C out, inferInstance, inferInstance, graph C out hq, markA C out hq,
    fun i => markB C out hq (obs i), chi_eq hh hm, deg hh,
    fun i => ⟨disjoint_marks _, deg_join hh _⟩, card_markA, fun i => card_markB _,
    fun x => ⟨?_, ?_⟩, card_Vtx⟩
  · rintro ⟨f, hf, hx⟩
    obtain ⟨p', σ', hm', hev⟩ := opt_sound hh f hf
    exact ⟨_, inferInstance, p', σ', hm', fun i => (hx i).symm.trans (hev _)⟩
  · rintro ⟨Ω', _, p', σ', hm', hx⟩
    obtain ⟨f, hf, hev⟩ := opt_complete hh hm'
    exact ⟨f, hf, fun i => (hev _).trans (hx i).symm⟩

end FracDenom
