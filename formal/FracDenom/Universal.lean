/-
Theorem `markuniversal`: every rational polytope in the unit cube as the image of an optimal face under marked events.

For integer data `A, c` such that `P = {x : A x ≤ c}` is nonempty and lies in the unit cube,
there are a graph `G` with `χ_f(G) = 6` and maximum degree at most `17`, a marked set `A₀`
and marked sets `B_i` (two vertices each, in base copies of tables), such that

* for every scale `s ≥ 1`, the vectors of marked event counts of integral optimal colorings
  (multisets of `6s` independent sets covering every vertex at least `s` times) are exactly
  the integer points of `s P`;
* the vectors of marked event masses of real optimal colorings are exactly `P`;
* joining `A₀` to any one `B_i` keeps the maximum degree at most `17`;
* `G` has at most `800000 (|R| + 1) (L + 1) (m + 3)²` vertices, `L` the bit length of the data.

Route: the binary polytope program (`Binary.lean`) is compiled into a count circuit with
half quotas (`CountCircuit.lean`), and the circuit into a graph by the realization theorem
(`Realize.lean`), with one observation per coordinate.  The real direction is
`Realize.opt_sound` followed by the soundness of the count circuit and of the program; the
integral direction is the completeness of the program and of the circuit followed by
`Realize.int_complete`.  Integral soundness then follows from real soundness, and real
completeness from integral completeness together with `Poly.ratComb`.
-/
import FracDenom.Key6
import FracDenom.Integral
import FracDenom.Polytope
import FracDenom.CountCircuit
import FracDenom.Binary

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Universal

open _root_.FracDenom.Count Palette6 LabeledSystem TableSystem

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin m → ℤ) (c : R → ℤ)

/-- The program. -/
noncomputable abbrev Pg := binProg A c
/-- The circuit variables. -/
abbrev Vr := CV (Pg A c)

noncomputable instance : DecidableEq (Vr A c) := decCV (Pg A c)
noncomputable instance : Fintype (Vr A c) := finCV (Pg A c)
noncomputable instance : DecidableEq (QJ (Pg A c)) := decQJ (Pg A c)
noncomputable instance : Fintype (QJ (Pg A c)) := finQJ (Pg A c)

/-- The graph: the realization (`Realize.lean`) of the count circuit of the program. -/
abbrev Vtx (A : R → Fin m → ℤ) (c : R → ℤ) := Realize.Vtx (circ (Pg A c)) (qout (Pg A c))

/-- The graph. -/
noncomputable abbrev graph : SimpleGraph (Vtx A c) :=
  Realize.graph (circ (Pg A c)) (qout (Pg A c)) (qh (Pg A c))

/-- The common marked set. -/
noncomputable def markA : Finset (Vtx A c) :=
  Realize.markA (circ (Pg A c)) (qout (Pg A c)) (qh (Pg A c))

/-- The marked set of the `i`-th observation, the masked signal of `x_i`. -/
noncomputable def markB (i : Fin m) : Finset (Vtx A c) :=
  Realize.markB (circ (Pg A c)) (qout (Pg A c)) (qh (Pg A c)) (X (bxv A c i))

lemma qh_le (j : QJ (Pg A c)) : qh (Pg A c) j ≤ 2 := by
  rcases j with _ | _ | _ <;> simp [qh]

/-! ### Integral completeness -/

/-- **Integral completeness.** -/
theorem int_complete {s : ℕ} (z : Fin m → ℕ) (hz : ∀ i, z i ≤ s)
    (hA : ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) :
    ∃ lam : IntColoring (graph A c) 6 s, ∀ i, intEvent lam.w (markA A c) (markB A c i) = z i := by
  classical
  obtain ⟨u, hu, hux⟩ := binProg_complete A c z hz hA
  obtain ⟨τ, heq, hquota, hX⟩ := circ_complete hu
  obtain ⟨lam, hlam⟩ := Realize.int_complete (qh_le A c) τ heq hquota
  exact ⟨lam, fun i => by rw [markA, markB, hlam, hX, hux]⟩

/-! ### Real soundness -/

/-- **Real soundness**: the event masses of an optimal coloring satisfy `A x ≤ c`. -/
theorem real_sound (f : FracColoring (graph A c)) (hf : f.weight = 6) :
    Poly.Mem A c (fun i => eventMass f.w (markA A c) (markB A c i)) := by
  classical
  obtain ⟨p, σ, ⟨hp, -, heq, hq⟩, hev⟩ := Realize.opt_sound (qh_le A c) f hf
  have hsol := circ_sound (P := Pg A c) (fun ω => 2 * p ω) σ 1
    (fun ω => by have := hp ω; positivity)
    (fun ω h => heq ω (fun h0 => h (by rw [h0, mul_zero])))
    (fun j => by
      have := hq j
      simp only [mul_assoc, ← Finset.mul_sum, this, mul_one]; ring)
  have hmass : ∀ i, eventMass f.w (markA A c) (markB A c i) =
      ∑ ω, 2 * p ω * ind (σ ω (X (bxv A c i))) := by
    intro i
    rw [markA, markB, hev, Realize.pr, Finset.mul_sum]
    simp only [mul_assoc]
  intro r
  have := binProg_sound A c hsol r
  simp only [Poly.val, hmass]
  simpa using this

/-! ### From integral to real colorings -/

/-- An integral coloring at scale `s ≥ 1`, divided by `s`. -/
noncomputable def toFrac {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (lam : IntColoring G 6 s) : FracColoring G where
  w I := lam.w I / s
  nonneg I := by positivity
  indep I hI := by
    by_contra h
    have : lam.w I ≠ 0 := fun h0 => h (by simp [h0])
    exact hI (lam.indep I this)
  cover v := by
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    rw [← Finset.sum_div, le_div_iff₀ hsR, one_mul]
    exact_mod_cast lam.cover v

lemma toFrac_weight {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (lam : IntColoring G 6 s) : (toFrac hs lam).weight = 6 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  unfold FracColoring.weight toFrac
  rw [← Finset.sum_div, div_eq_iff hsR.ne']
  exact_mod_cast lam.total

lemma toFrac_event {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (lam : IntColoring G 6 s) (A₀ B₀ : Finset V) :
    eventMass (toFrac hs lam).w A₀ B₀ = intEvent lam.w A₀ B₀ / s := by
  unfold eventMass intEvent toFrac
  rw [← Finset.sum_div]; push_cast; rfl

/-! ### Rational points to integer points -/

lemma int_point {y : Fin m → ℝ} (hy : Poly.Mem A c y) (hr : Poly.IsRat y)
    (hbox : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ z : Fin m → ℕ, (∀ i, (z i : ℝ) = y i * s) ∧ (∀ i, z i ≤ s) ∧
      ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s := by
  classical
  obtain ⟨q, hq⟩ := hr
  let s : ℕ := ∏ i, (q i).den
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (q i).den_nz)
  have hint : ∀ i, ∃ n : ℤ, (n : ℝ) = y i * s := by
    intro i
    refine ⟨(q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ), ?_⟩
    rw [hq i]
    have : (s : ℝ) = (q i).den * ∏ j ∈ univ.erase i, ((q j).den : ℝ) := by
      simp only [s]; push_cast
      exact (Finset.mul_prod_erase _ (fun j => ((q j).den : ℝ)) (Finset.mem_univ i)).symm
    rw [this]
    have h1 : (q i : ℝ) * (q i).den = (q i).num := by exact_mod_cast Rat.mul_den_eq_num (q i)
    rw [← mul_assoc, h1]; push_cast; ring
  choose n hn using hint
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : ∀ i, 0 ≤ n i := fun i => by
    have : (0 : ℝ) ≤ n i := by rw [hn i]; exact mul_nonneg (hbox i).1 hsR.le
    exact_mod_cast this
  refine ⟨s, hs, fun i => (n i).toNat, fun i => ?_, fun i => ?_, fun r => ?_⟩
  · rw [← hn i]; exact_mod_cast Int.toNat_of_nonneg (hn0 i)
  · have : (n i : ℝ) ≤ s := by rw [hn i]; nlinarith [(hbox i).2]
    have : n i ≤ s := by exact_mod_cast this
    show (n i).toNat ≤ s
    omega
  · have h1 := hy r
    have : ((∑ i, A r i * ((n i).toNat : ℤ) : ℤ) : ℝ) ≤ ((c r * s : ℤ) : ℝ) := by
      push_cast
      have e : ∀ i, (((n i).toNat : ℕ) : ℝ) = y i * s := fun i => by
        rw [← hn i]; exact_mod_cast Int.toNat_of_nonneg (hn0 i)
      simp_rw [e]
      have : ∑ i, (A r i : ℝ) * (y i * s) = (∑ i, (A r i : ℝ) * y i) * s := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 hsR.le
    exact_mod_cast this

/-! ### Integral soundness and real completeness -/

/-- **Integral soundness**: the event counts of an integral optimal coloring at scale
`s ≥ 1` lie in `s P`. -/
theorem int_sound {s : ℕ} (hs : 1 ≤ s) (lam : IntColoring (graph A c) 6 s) (r : R) :
    ∑ i, A r i * (intEvent lam.w (markA A c) (markB A c i) : ℤ) ≤ c r * s := by
  have h := real_sound A c (toFrac hs lam) (toFrac_weight hs lam) r
  simp only [Poly.val, toFrac_event] at h
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have : ((∑ i, A r i * (intEvent lam.w (markA A c) (markB A c i) : ℤ) : ℤ) : ℝ) ≤
      ((c r * s : ℤ) : ℝ) := by
    push_cast
    have e : ∑ i, (A r i : ℝ) * ((intEvent lam.w (markA A c) (markB A c i) : ℝ) / s) =
        (∑ i, (A r i : ℝ) * (intEvent lam.w (markA A c) (markB A c i) : ℝ)) / s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [e, div_le_iff₀ hsR] at h
    exact h
  exact_mod_cast this

/-- **Real completeness**: every point of `P` is the vector of event masses of an optimal
coloring. -/
theorem real_complete (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {x : Fin m → ℝ} (hx : Poly.Mem A c x) :
    ∃ f : FracColoring (graph A c), f.weight = 6 ∧
      ∀ i, eventMass f.w (markA A c) (markB A c i) = x i := by
  classical
  obtain ⟨ι, _, θ, y, hθ, hθ1, hy, hxy⟩ := Poly.ratComb hbox x hx
  have hpt : ∀ k, ∃ s : ℕ, ∃ hs : 1 ≤ s, ∃ lam : IntColoring (graph A c) 6 s,
      ∀ i, (intEvent lam.w (markA A c) (markB A c i) : ℝ) = y k i * s := by
    intro k
    obtain ⟨s, hs, z, hz, hzs, hzA⟩ := int_point A c (hy k).1 (hy k).2 (hbox _ (hy k).1)
    obtain ⟨lam, hlam⟩ := int_complete A c z hzs hzA
    exact ⟨s, hs, lam, fun i => by rw [hlam i, hz i]⟩
  choose s hs lam hlam using hpt
  let F : ι → FracColoring (graph A c) := fun k => toFrac (hs k) (lam k)
  refine ⟨⟨fun I => ∑ k, θ k * (F k).w I,
    fun I => Finset.sum_nonneg fun k _ => mul_nonneg (hθ k) ((F k).nonneg I),
    fun I hI => Finset.sum_eq_zero fun k _ => by rw [(F k).indep I hI, mul_zero],
    fun v => ?_⟩, ?_, fun i => ?_⟩
  · rw [Finset.sum_comm]
    calc (1 : ℝ) = ∑ k, θ k * 1 := by simp [hθ1]
      _ ≤ ∑ k, ∑ I ∈ univ.filter (fun I : Finset (Vtx A c) => v ∈ I), θ k * (F k).w I := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((F k).cover v) (hθ k)
  · unfold FracColoring.weight
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ I, (F k).w I = 6 := fun k => toFrac_weight (hs k) (lam k)
    simp only [this, ← Finset.sum_mul, hθ1, one_mul]
  · unfold eventMass
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ I ∈ univ.filter (MeetsBoth (markA A c) (markB A c i)), (F k).w I = y k i := by
      intro k
      have := toFrac_event (hs k) (lam k) (markA A c) (markB A c i)
      unfold eventMass at this
      rw [this, hlam k i]
      have : (0 : ℝ) < s k := by exact_mod_cast hs k
      field_simp
    simp only [this]
    rw [hxy]
    simp [Finset.sum_apply, smul_eq_mul]

/-! ### The fractional chromatic number and degrees -/

theorem chi_eq (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hne : ∃ x, Poly.Mem A c x) : fracChromaticNumber (graph A c) = 6 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hf, -⟩ := real_complete A c hbox hx
  exact le_antisymm (hf ▸ fracChromaticNumber_le f) Realize.six_le_chi

theorem deg : DegLE (graph A c) 17 := Realize.deg (qh_le A c)

theorem deg_join (i : Fin m) : DegLE (joinAB (graph A c) (markA A c) (markB A c i)) 17 :=
  Realize.deg_join (qh_le A c) _

lemma card_marks (i : Fin m) : (markA A c).card = 2 ∧ (markB A c i).card = 2 :=
  ⟨Realize.card_markA, Realize.card_markB _⟩

lemma disjoint_marks (i : Fin m) : Disjoint (markA A c) (markB A c i) :=
  Realize.disjoint_marks _

/-! ### The theorem -/

/-! ### Size -/

lemma card_CV_eq {V : Type} [Fintype V] [DecidableEq V] (P : Prog V) :
    Fintype.card (CV P) = 1 + 2 * Fintype.card V + 6 * P.adds.length +
      7 * (P.eqs.length + 3 * P.adds.length) + P.fulls.length := by
  simp only [CV, ED, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

lemma card_QJ_eq {V : Type} [Fintype V] [DecidableEq V] (P : Prog V) :
    Fintype.card (QJ P) = 1 + 2 * (P.eqs.length + 3 * P.adds.length) + P.adds.length +
      P.fulls.length + P.zeros.length := by
  simp only [QJ, ED, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_bool]
  ring

/-- **Size**: the graph has at most `800000 (|R| + 1) (L + 1) (m + 3)²` vertices, where
`L = bitLen A c` is the bit length of `∑ r, (∑ i |A r i| + |c r|)`. -/
lemma card_Vtx : Fintype.card (Vtx A c) ≤ 800000 * bsize A c := by
  have hR : Fintype.card (Vtx A c) ≤ 6 * (5 + 8 * Fintype.card (Vr A c) +
      27 * Fintype.card (circ (Pg A c)).Cl3 + 12 * Fintype.card (circ (Pg A c)).Cl2 +
      5 * Fintype.card (QJ (Pg A c))) :=
    Realize.card_Vtx (C := circ (Pg A c)) (out := qout (Pg A c))
  have hCl : 27 * Fintype.card (circ (Pg A c)).Cl3 + 12 * Fintype.card (circ (Pg A c)).Cl2 ≤
      4 * 27 * Fintype.card (Vr A c) := (circ (Pg A c)).sum_wc_le (by norm_num)
  have hV : Fintype.card (Vr A c) = 1 + 2 * Fintype.card (BPV A c) + 6 * (Pg A c).adds.length +
      7 * ((Pg A c).eqs.length + 3 * (Pg A c).adds.length) + (Pg A c).fulls.length :=
    card_CV_eq (Pg A c)
  have hJ : Fintype.card (QJ (Pg A c)) = 1 + 2 * ((Pg A c).eqs.length + 3 * (Pg A c).adds.length) +
      (Pg A c).adds.length + (Pg A c).fulls.length + (Pg A c).zeros.length := card_QJ_eq (Pg A c)
  have hB : Fintype.card (BPV A c) ≤ 60 * bsize A c := card_BPV A c
  have he : (Pg A c).eqs.length ≤ 16 * bsize A c := binProg_eqs_len A c
  have ha : (Pg A c).adds.length ≤ 32 * bsize A c := binProg_adds_len A c
  have hf : (Pg A c).fulls.length = 1 := binProg_fulls_len A c
  have hz : (Pg A c).zeros.length ≤ 4 * bsize A c := binProg_zeros_len A c
  have hb1 : 1 ≤ bsize A c := by
    unfold bsize; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

end FracDenom.Universal

namespace FracDenom

open Universal TableSystem

/-- **Theorem `markuniversal`** (six-entry form).  Let `P = {x ∈ ℝ^m : A x ≤ c}` with integer
`A, c` be nonempty and contained in the unit cube.  There are a graph `G` with
`χ_f(G) = 6` and maximum degree at most `17`, a marked vertex set `A₀` and marked vertex
sets `B_i` (`i < m`), such that

* joining `A₀` to any one `B_i` keeps the maximum degree at most `17`;
* for every scale `s ≥ 1`, an integer vector `z` is the vector of marked event counts
  `#{I : I meets A₀ and B_i}` of some integral optimal coloring at scale `s` (a multiset of
  `6s` independent sets covering each vertex at least `s` times) if and only if
  `A z ≤ c s`, that is, `z ∈ s P`;
* a real vector `x` is the vector of marked event masses of some optimal fractional
  coloring if and only if `x ∈ P`.
 -/
theorem markuniversal {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin m → ℤ)
    (c : R → ℤ) (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin m → Finset V),
      fracChromaticNumber G = 6 ∧ DegLE G 17 ∧
      (∀ i, Disjoint A₀ (B i) ∧ DegLE (joinAB G A₀ (B i)) 17) ∧
      A₀.card = 2 ∧ (∀ i, (B i).card = 2) ∧
      (∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℤ,
        (∃ lam : IntColoring G 6 s, ∀ i, (intEvent lam.w A₀ (B i) : ℤ) = z i) ↔
          ∀ r, ∑ i, A r i * z i ≤ c r * s) ∧
      (∀ x : Fin m → ℝ,
        (∃ f : FracColoring G, f.weight = 6 ∧ ∀ i, eventMass f.w A₀ (B i) = x i) ↔
          Poly.Mem A c x) ∧
      Fintype.card V ≤
        800000 * ((Fintype.card R + 1) * (Count.bitLen A c + 1) * (m + 3) ^ 2) := by
  classical
  refine ⟨Vtx A c, inferInstance, inferInstance, graph A c, markA A c, markB A c,
    chi_eq A c hbox hne, deg A c,
    fun i => ⟨disjoint_marks A c i, deg_join A c i⟩, ?_,
    fun i => (card_marks A c i).2, ?_, ?_, Universal.card_Vtx A c⟩
  · exact Realize.card_markA
  · intro s hs z
    constructor
    · rintro ⟨lam, hlam⟩ r
      have := int_sound A c hs lam r
      simpa only [hlam] using this
    · intro hz
      -- `z / s ∈ P`, so `0 ≤ z ≤ s`
      have hsR : (0 : ℝ) < s := by exact_mod_cast hs
      have hmem : Poly.Mem A c (fun i => (z i : ℝ) / s) := by
        intro r
        have h := hz r
        have h' : ((∑ i, A r i * z i : ℤ) : ℝ) ≤ ((c r * s : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        unfold Poly.val
        have e : ∑ i, (A r i : ℝ) * ((z i : ℝ) / s) = (∑ i, (A r i : ℝ) * z i) / s := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [e, div_le_iff₀ hsR]; exact h'
      have hb := hbox _ hmem
      have hz0 : ∀ i, 0 ≤ z i := fun i => by
        have := (hb i).1
        have : (0 : ℝ) ≤ z i := by
          have := mul_nonneg this hsR.le; rwa [div_mul_cancel₀ _ hsR.ne'] at this
        exact_mod_cast this
      have hzs : ∀ i, z i ≤ s := fun i => by
        have := (hb i).2
        have : (z i : ℝ) ≤ s := by
          rw [div_le_one hsR] at this; exact this
        exact_mod_cast this
      obtain ⟨lam, hlam⟩ := int_complete A c (fun i => (z i).toNat)
        (fun i => by
          have h1 := hzs i
          have h2 : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg (hz0 i)
          show (z i).toNat ≤ s
          omega)
        (fun r => by
          have : ∀ i, ((z i).toNat : ℤ) = z i := fun i => Int.toNat_of_nonneg (hz0 i)
          simp only [this]; exact hz r)
      exact ⟨lam, fun i => by rw [hlam i]; exact Int.toNat_of_nonneg (hz0 i)⟩
  · intro x
    constructor
    · rintro ⟨f, hf, hfx⟩
      have := real_sound A c f hf
      have e : (fun i => eventMass f.w (markA A c) (markB A c i)) = x := funext hfx
      rwa [e] at this
    · exact fun hx => real_complete A c hbox hx

end FracDenom
