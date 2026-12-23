/-
Table systems.

A table system has a finite set `T` of tables, each a clique on the `b` entries
`Fin b`, together with an arbitrary "conflict" relation between entries of
different tables.  When every table is a `b`-clique, a fractional coloring of total
weight `b` is the same thing as a probability distribution on conflict-free
selections (one entry per table) in which every entry of every table is selected
with probability exactly `1/b`.  This file proves both directions of that
correspondence, keeping track of the mass of one joint event.

This is the bridge between the graph statement and the combinatorial heart of the
paper (the "bounded palette" lemma and the Walsh system).
-/
import FracDenom.Basic

open Finset

namespace FracDenom

variable {T : Type*} [Fintype T] [DecidableEq T] {b : ℕ}

/-- A table system with `b` entries per table. -/
structure TableSystem (T : Type*) (b : ℕ) where
  /-- conflicts between entries of (usually different) tables -/
  conflict : T × Fin b → T × Fin b → Prop
  [dec : DecidableRel conflict]

attribute [instance] TableSystem.dec

namespace TableSystem

variable (C : TableSystem T b)

/-- The graph of a table system: entries of one table are pairwise adjacent, and
conflicting entries are adjacent. -/
def graph : SimpleGraph (T × Fin b) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∨ C.conflict x y

instance : DecidableRel C.graph.Adj := by
  unfold graph; infer_instance

/-- A selection is consistent if no two selected entries conflict. -/
def Consistent (σ : T → Fin b) : Prop :=
  ∀ s t, s ≠ t → ¬ C.conflict (s, σ s) (t, σ t)

instance (σ : T → Fin b) : Decidable (C.Consistent σ) := by
  unfold Consistent; infer_instance

/-- The vertex set of a selection. -/
def selSet (σ : T → Fin b) : Finset (T × Fin b) :=
  univ.image fun t => (t, σ t)

lemma mem_selSet {σ : T → Fin b} {x : T × Fin b} : x ∈ selSet σ ↔ σ x.1 = x.2 := by
  constructor
  · intro h; obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h; rfl
  · intro h; exact Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, by rw [h]⟩

lemma selSet_injective : Function.Injective (selSet (T := T) (b := b)) := by
  intro σ τ h
  funext t
  have : (t, σ t) ∈ selSet τ := h ▸ mem_selSet.2 rfl
  exact (mem_selSet.1 this).symm

/-- A balanced distribution: a probability distribution on consistent selections in
which each entry of each table is chosen with probability exactly `1/b`. -/
structure Balanced (μ : (T → Fin b) → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ μ σ
  consistent : ∀ σ, ¬ C.Consistent σ → μ σ = 0
  total : ∑ σ, μ σ = 1
  marginal : ∀ t e, ∑ σ ∈ univ.filter (fun σ : T → Fin b => σ t = e), μ σ = 1 / b

/-- The probability of the joint event `σ tA ∈ EA ∧ σ tB ∈ EB`. -/
def eventProb (μ : (T → Fin b) → ℝ) (tA tB : T) (EA EB : Finset (Fin b)) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : T → Fin b => σ tA ∈ EA ∧ σ tB ∈ EB), μ σ

/-- The marked vertex set in table `t`. -/
def mark (t : T) (E : Finset (Fin b)) : Finset (T × Fin b) := E.image fun e => (t, e)

omit [Fintype T] in
lemma mem_mark {t : T} {E : Finset (Fin b)} {x : T × Fin b} :
    x ∈ mark t E ↔ x.1 = t ∧ x.2 ∈ E := by
  constructor
  · intro h; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h; exact ⟨rfl, he⟩
  · rintro ⟨h1, h2⟩; exact Finset.mem_image.2 ⟨x.2, h2, by rw [← h1]⟩

omit [Fintype T] in
lemma mark_disjoint {tA tB : T} (h : tA ≠ tB) (EA EB : Finset (Fin b)) :
    Disjoint (mark tA EA) (mark tB EB) := by
  rw [Finset.disjoint_left]
  intro x hA hB
  exact h ((mem_mark.1 hA).1.symm.trans (mem_mark.1 hB).1)

lemma meetsBoth_selSet {σ : T → Fin b} {tA tB : T} {EA EB : Finset (Fin b)} :
    MeetsBoth (mark tA EA) (mark tB EB) (selSet σ) ↔ σ tA ∈ EA ∧ σ tB ∈ EB := by
  unfold MeetsBoth
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rw [Finset.mem_inter, mem_selSet, mem_mark] at hx hy
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    subst hx2; subst hy2
    exact ⟨by rw [hx1]; exact hx3, by rw [hy1]; exact hy3⟩
  · rintro ⟨hA, hB⟩
    exact ⟨⟨(tA, σ tA), Finset.mem_inter.2 ⟨mem_selSet.2 rfl, mem_mark.2 ⟨rfl, hA⟩⟩⟩,
      ⟨(tB, σ tB), Finset.mem_inter.2 ⟨mem_selSet.2 rfl, mem_mark.2 ⟨rfl, hB⟩⟩⟩⟩

/-- Each table is a clique. -/
def tableSet (t : T) : Finset (T × Fin b) := mark t univ

omit [Fintype T] in
lemma tableSet_card (t : T) : (tableSet (b := b) t).card = b := by
  unfold tableSet mark
  rw [Finset.card_image_of_injective _ (fun e e' h => by simpa using h)]
  simp

omit [Fintype T] in
lemma tableSet_isClique (t : T) : C.graph.IsClique (tableSet (b := b) t : Set (T × Fin b)) := by
  intro x hx y hy hxy
  simp only [tableSet, Finset.mem_coe, mem_mark] at hx hy
  simp only [graph, SimpleGraph.fromRel_adj]
  exact ⟨hxy, Or.inl (Or.inl (hx.1.trans hy.1.symm))⟩

lemma selSet_indep {σ : T → Fin b} (hσ : C.Consistent σ) :
    C.graph.IsIndepSet (selSet σ : Set (T × Fin b)) := by
  intro x hx y hy hxy hadj
  simp only [Finset.mem_coe, mem_selSet] at hx hy
  have hne : x.1 ≠ y.1 := by
    intro h; apply hxy; ext
    · exact h
    · rw [← hx, ← hy, h]
  simp only [graph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨-, h | h⟩ := hadj
  · rcases h with h | h
    · exact hne h
    · have := hσ x.1 y.1 hne; rw [hx, hy] at this; exact this h
  · rcases h with h | h
    · exact hne h.symm
    · have := hσ y.1 x.1 (Ne.symm hne); rw [hx, hy] at this; exact this h

/-! ### From balanced distributions to colorings -/

/-- The coloring attached to a balanced distribution. -/
def coloringOf {μ : (T → Fin b) → ℝ} (hμ : C.Balanced μ) (hb : 0 < b) :
    FracColoring C.graph where
  w I := b * ∑ σ ∈ univ.filter (fun σ : T → Fin b => selSet σ = I), μ σ
  nonneg I := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun σ _ => hμ.nonneg σ)
  indep I hI := by
    rw [Finset.sum_eq_zero, mul_zero]
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    by_contra hne
    have hc : C.Consistent σ := by
      by_contra hc; exact hne (hμ.consistent σ hc)
    exact hI (hσ.2 ▸ C.selSet_indep hc)
  cover v := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [← Finset.mul_sum, Finset.sum_comm' (t' := univ)
      (s' := fun σ => univ.filter (fun I : Finset (T × Fin b) => v ∈ I ∧ selSet σ = I))]
    · have : ∀ σ : T → Fin b,
          ∑ I ∈ univ.filter (fun I : Finset (T × Fin b) => v ∈ I ∧ selSet σ = I), μ σ
            = if σ v.1 = v.2 then μ σ else 0 := by
        intro σ
        by_cases h : σ v.1 = v.2
        · rw [ite_eq_left h, Finset.sum_eq_single (selSet σ)]
          · intro I hI hne; simp only [Finset.mem_filter] at hI; exact absurd hI.2.2.symm hne
          · intro hn; exfalso; apply hn; simp [mem_selSet.2 h]
        · rw [ite_eq_right h, Finset.sum_eq_zero]
          intro I hI; simp only [Finset.mem_filter] at hI
          exact absurd (mem_selSet.1 (hI.2.2 ▸ hI.2.1)) h
      simp_rw [this, ← Finset.sum_filter, hμ.marginal]
      rw [mul_one_div_cancel hb'.ne']
    · intro I σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

lemma coloringOf_weight {μ : (T → Fin b) → ℝ} (hμ : C.Balanced μ) (hb : 0 < b) :
    (C.coloringOf hμ hb).weight = b := by
  simp only [FracColoring.weight, coloringOf, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise (s := univ) (g := selSet) (f := μ), hμ.total, mul_one]

lemma sum_sel_fiber (μ : (T → Fin b) → ℝ) (g : Finset (T × Fin b) → ℝ) :
    ∑ I, g I * ∑ σ ∈ univ.filter (fun σ : T → Fin b => selSet σ = I), μ σ =
      ∑ σ, μ σ * g (selSet σ) := by
  calc ∑ I, g I * ∑ σ ∈ univ.filter (fun σ : T → Fin b => selSet σ = I), μ σ
      = ∑ I, ∑ σ ∈ univ.filter (fun σ : T → Fin b => selSet σ = I), μ σ * g (selSet σ) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [(Finset.mem_filter.1 hσ).2]; ring
    _ = ∑ σ, μ σ * g (selSet σ) := Finset.sum_fiberwise _ _ _

lemma coloringOf_eventMass {μ : (T → Fin b) → ℝ} (hμ : C.Balanced μ) (hb : 0 < b)
    (tA tB : T) (EA EB : Finset (Fin b)) :
    eventMass (C.coloringOf hμ hb).w (mark tA EA) (mark tB EB) = b * eventProb μ tA tB EA EB := by
  have h := sum_sel_fiber μ (fun I => if MeetsBoth (mark tA EA) (mark tB EB) I then (b : ℝ) else 0)
  unfold eventMass eventProb
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  calc ∑ I, (if MeetsBoth (mark tA EA) (mark tB EB) I then (C.coloringOf hμ hb).w I else 0)
      = ∑ I, (if MeetsBoth (mark tA EA) (mark tB EB) I then (b : ℝ) else 0) *
          ∑ σ ∈ univ.filter (fun σ : T → Fin b => selSet σ = I), μ σ := by
        refine Finset.sum_congr rfl fun I _ => ?_
        split_ifs <;> simp [coloringOf]
    _ = _ := h
    _ = _ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hm : σ tA ∈ EA ∧ σ tB ∈ EB
        · rw [ite_eq_left (meetsBoth_selSet.2 hm), ite_eq_left hm]; ring
        · rw [ite_eq_right (fun h => hm (meetsBoth_selSet.1 h)), ite_eq_right hm]; ring

/-- If the system has a balanced distribution, its fractional chromatic number is `b`. -/
theorem fracChromaticNumber_eq {μ : (T → Fin b) → ℝ} (hμ : C.Balanced μ) (hb : 0 < b)
    [Nonempty T] : fracChromaticNumber C.graph = b := by
  apply le_antisymm
  · rw [← C.coloringOf_weight hμ hb]; exact fracChromaticNumber_le _
  · have t : T := Classical.arbitrary T
    have := card_le_fracChromaticNumber_of_isClique (C.tableSet_isClique t)
    rwa [tableSet_card] at this

/-! ### From optimal colorings to balanced distributions -/

section Optimal

variable [Nonempty T] (hb : 0 < b) (f : FracColoring C.graph) (hf : f.weight = b)
include hb hf

omit [Nonempty T] hb in
/-- In a coloring of weight `b`, every set of positive weight meets every table
exactly once. -/
lemma card_inter_table_eq_one {I : Finset (T × Fin b)} (hI : f.w I ≠ 0) (t : T) :
    (I ∩ tableSet t).card = 1 := by
  have hK := C.tableSet_isClique t
  -- sum over the table of the coverages is at least b
  have h1 : (b : ℝ) ≤ ∑ J, f.w J * ((J ∩ tableSet t).card : ℝ) := by
    rw [← sum_cov]
    calc (b : ℝ) = ∑ v ∈ tableSet (b := b) t, (1 : ℝ) := by simp [tableSet_card]
      _ ≤ _ := Finset.sum_le_sum fun v _ => f.cover v
  have h2 : ∀ J, 0 ≤ f.w J - f.w J * ((J ∩ tableSet t).card : ℝ) := fun J =>
    sub_nonneg.2 (term_le f hK J)
  have h3 : ∑ J, (f.w J - f.w J * ((J ∩ tableSet t).card : ℝ)) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]; unfold FracColoring.weight at hf; linarith
    · exact Finset.sum_nonneg fun J _ => h2 J
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun J _ => h2 J).1 h3 I (Finset.mem_univ _)
  have hind : C.graph.IsIndepSet (I : Set (T × Fin b)) := by
    by_contra h; exact hI (f.indep I h)
  have hle := card_inter_le_one_of_indep_clique hind hK
  have : f.w I * (1 - ((I ∩ tableSet t).card : ℝ)) = 0 := by rw [mul_sub, mul_one]; exact h4
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hI
  · have : ((I ∩ tableSet t).card : ℝ) = 1 := by linarith
    exact_mod_cast this

omit [Nonempty T] hb in
/-- Every set of positive weight is the vertex set of a consistent selection. -/
lemma exists_sel {I : Finset (T × Fin b)} (hI : f.w I ≠ 0) :
    ∃ σ, C.Consistent σ ∧ selSet σ = I := by
  have hone := fun t => C.card_inter_table_eq_one f hf hI t
  choose x hx using fun t => Finset.card_eq_one.1 (hone t)
  have hxt : ∀ t, (x t).1 = t := fun t => by
    have : x t ∈ I ∩ tableSet t := by rw [hx t]; exact Finset.mem_singleton_self _
    exact (mem_mark.1 (Finset.mem_inter.1 this).2).1
  have hxI : ∀ t, x t ∈ I := fun t => by
    have : x t ∈ I ∩ tableSet t := by rw [hx t]; exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.1 this).1
  let σ : T → Fin b := fun t => (x t).2
  have hsel : selSet σ = I := by
    ext y
    rw [mem_selSet]
    constructor
    · intro h
      have : x y.1 = y := Prod.ext (hxt y.1) h
      rw [← this]; exact hxI y.1
    · intro hy
      have : y ∈ I ∩ tableSet y.1 := Finset.mem_inter.2 ⟨hy, mem_mark.2 ⟨rfl, Finset.mem_univ _⟩⟩
      rw [hx y.1, Finset.mem_singleton] at this
      exact (congrArg Prod.snd this).symm
  refine ⟨σ, ?_, hsel⟩
  have hind : C.graph.IsIndepSet (I : Set (T × Fin b)) := by
    by_contra h; exact hI (f.indep I h)
  intro s t hst hconf
  have hs : (s, σ s) ∈ I := hsel ▸ mem_selSet.2 rfl
  have ht : (t, σ t) ∈ I := hsel ▸ mem_selSet.2 rfl
  have heq : (s, σ s) ≠ (t, σ t) := fun h => hst (congrArg Prod.fst h)
  exact hind hs ht heq (by
    simp only [graph, SimpleGraph.fromRel_adj]; exact ⟨heq, Or.inl (Or.inr hconf)⟩)

omit [Nonempty T] hb in
/-- Sums against `f.w` can be computed over selections. -/
lemma sum_w_eq_sum_sel (g : Finset (T × Fin b) → ℝ) :
    ∑ I, f.w I * g I = ∑ σ, f.w (selSet σ) * g (selSet σ) := by
  rw [← Finset.sum_image (f := fun I => f.w I * g I) (s := univ)
    (fun σ _ τ _ h => selSet_injective h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro I _ hI
  by_cases h : f.w I = 0
  · simp [h]
  · obtain ⟨σ, -, rfl⟩ := C.exists_sel f hf h
    exact absurd (Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩) hI

omit [Nonempty T] hb in
/-- In a coloring of weight `b` every vertex is covered exactly once. -/
lemma cov_eq_one (v : T × Fin b) : cov f.w v = 1 := by
  set t := v.1
  have hsum : ∑ u ∈ tableSet (b := b) t, cov f.w u = b := by
    rw [sum_cov]
    have : ∀ I, f.w I * ((I ∩ tableSet t).card : ℝ) = f.w I := by
      intro I
      by_cases h : f.w I = 0
      · simp [h]
      · rw [C.card_inter_table_eq_one f hf h t]; simp
    simp_rw [this]; exact hf
  have hnn : ∀ u ∈ tableSet (b := b) t, 0 ≤ cov f.w u - 1 := fun u _ => sub_nonneg.2 (f.cover u)
  have hz : ∑ u ∈ tableSet (b := b) t, (cov f.w u - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]; simp [tableSet_card]
  have hv : v ∈ tableSet (b := b) t := mem_mark.2 ⟨rfl, Finset.mem_univ _⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz v hv
  linarith

omit [Nonempty T] in
/-- The balanced distribution attached to a coloring of weight `b`. -/
lemma balanced_of_optimal :
    C.Balanced (fun σ => f.w (selSet σ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨fun σ => div_nonneg (f.nonneg _) hb'.le, ?_, ?_, ?_⟩
  · intro σ hσ
    by_cases h : f.w (selSet σ) = 0
    · simp [h]
    · exfalso
      obtain ⟨τ, hτ, hτσ⟩ := C.exists_sel f hf h
      rw [selSet_injective hτσ] at hτ; exact hσ hτ
  · rw [← Finset.sum_div]
    have := C.sum_w_eq_sum_sel f hf (fun _ => 1)
    simp only [mul_one] at this
    rw [← this]; unfold FracColoring.weight at hf; rw [hf]; field_simp
  · intro t e
    rw [← Finset.sum_div]
    have h1 := C.cov_eq_one f hf (t, e)
    rw [cov_eq] at h1
    have h2 := C.sum_w_eq_sum_sel f hf (fun I => if (t, e) ∈ I then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h2
    rw [h2] at h1
    rw [Finset.sum_filter]
    simp_rw [mem_selSet] at h1
    rw [h1]

omit [Nonempty T] in
lemma eventMass_eq_of_optimal (tA tB : T) (EA EB : Finset (Fin b)) :
    eventMass f.w (mark tA EA) (mark tB EB) =
      b * eventProb (fun σ => f.w (selSet σ) / b) tA tB EA EB := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold eventMass eventProb
  rw [← Finset.sum_div, mul_div_cancel₀ _ hb'.ne', Finset.sum_filter, Finset.sum_filter]
  have h2 := C.sum_w_eq_sum_sel f hf
    (fun I => if MeetsBoth (mark tA EA) (mark tB EB) I then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h2
  rw [h2]
  simp_rw [meetsBoth_selSet]

end Optimal

end TableSystem

end FracDenom
