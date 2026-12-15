/-
Labeled table systems.

Each entry of each table carries a label, and conflicts depend only on labels.
Balanced distributions on entry selections then correspond to distributions on
label assignments whose one-table marginals are the label multiplicities divided
by `b`.  This removes the bookkeeping of "copies" (the paper's "allocate the
occurrences of each entry type to its individual vertices") from everything
downstream.
-/
import FracDenom.Tables

open Finset

namespace FracDenom

variable {T : Type*} [Fintype T] [DecidableEq T] {b : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- A labeled table system. -/
structure LabeledSystem (T : Type*) (b : ℕ) (Λ : Type*) where
  /-- the label of each entry of each table -/
  lab : T → Fin b → Λ
  /-- label conflicts between two different tables -/
  bad : T → Λ → T → Λ → Prop
  [dec : ∀ s l t m, Decidable (bad s l t m)]

attribute [instance] LabeledSystem.dec

namespace LabeledSystem

variable (L : LabeledSystem T b Λ)

/-- Multiplicity of a label in a table. -/
def mult (t : T) (l : Λ) : ℕ := (univ.filter fun e => L.lab t e = l).card

/-- The underlying table system. -/
def toTables : TableSystem T b where
  conflict x y := x.1 ≠ y.1 ∧ L.bad x.1 (L.lab x.1 x.2) y.1 (L.lab y.1 y.2)

/-- A label assignment is consistent if no two different tables have a bad pair. -/
def Consistent (ℓ : T → Λ) : Prop := ∀ s t, s ≠ t → ¬ L.bad s (ℓ s) t (ℓ t)

instance (ℓ : T → Λ) : Decidable (L.Consistent ℓ) := by unfold Consistent; infer_instance

/-- Feasible label distributions: consistent support and marginals `mult / b`. -/
structure Feasible (ρ : (T → Λ) → ℝ) : Prop where
  nonneg : ∀ ℓ, 0 ≤ ρ ℓ
  consistent : ∀ ℓ, ¬ L.Consistent ℓ → ρ ℓ = 0
  total : ∑ ℓ, ρ ℓ = 1
  marginal : ∀ t l, ∑ ℓ ∈ univ.filter (fun ℓ : T → Λ => ℓ t = l), ρ ℓ = L.mult t l / b

/-- Probability of a joint label event. -/
def labelProb (ρ : (T → Λ) → ℝ) (tA tB : T) (SA SB : Finset Λ) : ℝ :=
  ∑ ℓ ∈ univ.filter (fun ℓ : T → Λ => ℓ tA ∈ SA ∧ ℓ tB ∈ SB), ρ ℓ

/-- Entry sets corresponding to label sets. -/
def entries (t : T) (S : Finset Λ) : Finset (Fin b) := univ.filter fun e => L.lab t e ∈ S

omit [Fintype T] [Fintype Λ] [DecidableEq Λ] in
lemma consistent_iff (σ : T → Fin b) :
    L.toTables.Consistent σ ↔ L.Consistent (fun t => L.lab t (σ t)) := by
  simp [TableSystem.Consistent, Consistent, toTables]

/-! ### From balanced distributions to feasible label distributions -/

/-- Push a distribution on selections to label assignments. -/
def pushLab (μ : (T → Fin b) → ℝ) (ℓ : T → Λ) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : T → Fin b => (fun t => L.lab t (σ t)) = ℓ), μ σ

lemma sum_pushLab (μ : (T → Fin b) → ℝ) (P : (T → Λ) → Prop) [DecidablePred P] :
    ∑ ℓ ∈ univ.filter P, L.pushLab μ ℓ =
      ∑ σ ∈ univ.filter (fun σ : T → Fin b => P (fun t => L.lab t (σ t))), μ σ := by
  unfold pushLab
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise (s := univ.filter (fun σ : T → Fin b => P (fun t => L.lab t (σ t))))
    (g := fun σ => fun t => L.lab t (σ t)) (f := μ)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs with hP
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ hP, h⟩
    · intro h; exact h.2
  · symm; apply Finset.sum_eq_zero
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact absurd (hσ.2 ▸ hσ.1) hP

theorem feasible_of_balanced {μ : (T → Fin b) → ℝ} (hμ : L.toTables.Balanced μ) :
    L.Feasible (L.pushLab μ) := by
  refine ⟨fun ℓ => Finset.sum_nonneg fun σ _ => hμ.nonneg σ, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    apply Finset.sum_eq_zero
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    apply hμ.consistent
    rw [consistent_iff, hσ]; exact hℓ
  · have := L.sum_pushLab μ (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, hμ.total]
  · intro t l
    rw [L.sum_pushLab μ (fun ℓ => ℓ t = l)]
    -- split according to the chosen entry
    rw [← Finset.sum_fiberwise (s := univ.filter (fun σ : T → Fin b => L.lab t (σ t) = l))
      (g := fun σ => σ t) (f := μ)]
    have : ∀ e : Fin b, ∑ σ ∈ (univ.filter (fun σ : T → Fin b => L.lab t (σ t) = l)).filter
        (fun σ => σ t = e), μ σ = if L.lab t e = l then (1 / b : ℝ) else 0 := by
      intro e
      split_ifs with he
      · rw [← hμ.marginal t e]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ he, h⟩
      · apply Finset.sum_eq_zero
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        exact absurd (hσ.2 ▸ hσ.1) he
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [mult, div_eq_mul_inv]

theorem labelProb_pushLab (μ : (T → Fin b) → ℝ) (tA tB : T) (SA SB : Finset Λ) :
    labelProb (L.pushLab μ) tA tB SA SB =
      TableSystem.eventProb μ tA tB (L.entries tA SA) (L.entries tB SB) := by
  unfold labelProb TableSystem.eventProb
  rw [L.sum_pushLab μ (fun ℓ => ℓ tA ∈ SA ∧ ℓ tB ∈ SB)]
  simp [entries]

/-! ### From feasible label distributions to balanced distributions -/

/-- The number of selections realizing `ℓ` with `σ t = e` forced. -/
def fiber (ℓ : T → Λ) : Finset (T → Fin b) :=
  Fintype.piFinset fun t => univ.filter fun e => L.lab t e = ℓ t

omit [Fintype Λ] in
lemma mem_fiber {ℓ : T → Λ} {σ : T → Fin b} :
    σ ∈ L.fiber ℓ ↔ (fun t => L.lab t (σ t)) = ℓ := by
  simp [fiber, Fintype.mem_piFinset, funext_iff]

/-- The weight of each selection: the label probability spread evenly over copies. -/
noncomputable def liftLab (ρ : (T → Λ) → ℝ) (σ : T → Fin b) : ℝ :=
  ρ (fun t => L.lab t (σ t)) / ∏ t, (L.mult t (L.lab t (σ t)) : ℝ)

omit [DecidableEq T] [Fintype Λ] in
lemma prod_mult_pos (σ : T → Fin b) : 0 < ∏ t, (L.mult t (L.lab t (σ t)) : ℝ) := by
  apply Finset.prod_pos
  intro t _
  have : 0 < L.mult t (L.lab t (σ t)) :=
    Finset.card_pos.2 ⟨σ t, by simp⟩
  exact_mod_cast this

omit [Fintype Λ] in
/-- Sum of the lift over the selections realizing `ℓ` and satisfying a constraint at one
table. -/
lemma sum_lift_fiber (ρ : (T → Λ) → ℝ) (ℓ : T → Λ) (t : T) (e : Fin b)
    (hℓ : ∀ s, 0 < L.mult s (ℓ s)) :
    ∑ σ ∈ (L.fiber ℓ).filter (fun σ => σ t = e), L.liftLab ρ σ =
      if L.lab t e = ℓ t then ρ ℓ / L.mult t (ℓ t) else 0 := by
  have hval : ∀ σ ∈ L.fiber ℓ, L.liftLab ρ σ = ρ ℓ / ∏ s, (L.mult s (ℓ s) : ℝ) := by
    intro σ hσ
    rw [mem_fiber] at hσ
    have hσ' : ∀ t, L.lab t (σ t) = ℓ t := fun t => congrFun hσ t
    simp only [liftLab, hσ']
  rw [Finset.sum_congr rfl fun σ hσ => hval σ (Finset.mem_filter.1 hσ).1, Finset.sum_const,
    nsmul_eq_mul]
  have hcard : ((L.fiber ℓ).filter (fun σ => σ t = e)) =
      Fintype.piFinset (fun s => if s = t then
        (univ.filter fun e' => L.lab s e' = ℓ s ∧ e' = e)
        else univ.filter fun e' => L.lab s e' = ℓ s) := by
    ext σ
    rw [Finset.mem_filter, fiber, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ s
      by_cases hs : s = t
      · subst hs; rw [ite_eq_left rfl]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (h1 s)).2, h2⟩
      · rw [ite_eq_right hs]; exact h1 s
    · intro h
      refine ⟨fun s => ?_, ?_⟩
      · have := h s
        by_cases hs : s = t
        · rw [ite_eq_left hs] at this
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 this).2.1⟩
        · rw [ite_eq_right hs] at this; exact this
      · have := h t; rw [ite_eq_left rfl] at this; exact (Finset.mem_filter.1 this).2.2
  rw [hcard, Fintype.card_piFinset]
  have hpos : ∀ s, (0 : ℝ) < L.mult s (ℓ s) := fun s => by exact_mod_cast hℓ s
  split_ifs with he
  · have hprod : ∏ s, ((if s = t then (univ.filter fun e' => L.lab s e' = ℓ s ∧ e' = e)
        else univ.filter fun e' => L.lab s e' = ℓ s).card : ℝ) =
        ∏ s, (if s = t then 1 else (L.mult s (ℓ s) : ℝ)) := by
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs with hs
      · subst hs
        have : (univ.filter fun e' => L.lab s e' = ℓ s ∧ e' = e) = {e} := by
          ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · intro h; subst h; exact ⟨he, rfl⟩
        simp [this]
      · rfl
    push_cast
    rw [hprod]
    rw [← Finset.mul_prod_erase univ (fun s => (L.mult s (ℓ s) : ℝ)) (Finset.mem_univ t),
      ← Finset.mul_prod_erase univ (fun s => if s = t then (1 : ℝ) else _) (Finset.mem_univ t)]
    have herase : ∏ s ∈ univ.erase t, (if s = t then (1 : ℝ) else (L.mult s (ℓ s) : ℝ)) =
        ∏ s ∈ univ.erase t, (L.mult s (ℓ s) : ℝ) :=
      Finset.prod_congr rfl fun s hs => ite_eq_right (Finset.ne_of_mem_erase hs)
    rw [ite_eq_left rfl, herase, one_mul]
    have hP : 0 < ∏ s ∈ univ.erase t, (L.mult s (ℓ s) : ℝ) :=
      Finset.prod_pos fun s _ => hpos s
    field_simp
  · have : ∃ s, ((if s = t then (univ.filter fun e' => L.lab s e' = ℓ s ∧ e' = e)
        else univ.filter fun e' => L.lab s e' = ℓ s).card) = 0 := by
      refine ⟨t, ?_⟩
      rw [ite_eq_left rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro e' - ⟨h1, rfl⟩; exact he h1
    obtain ⟨s, hs⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s) hs]; simp

theorem balanced_of_feasible {ρ : (T → Λ) → ℝ} (hρ : L.Feasible ρ) (hb : 0 < b) :
    L.toTables.Balanced (L.liftLab ρ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  -- labels with zero multiplicity have zero probability
  have hzero : ∀ ℓ : T → Λ, (∃ s, L.mult s (ℓ s) = 0) → ρ ℓ = 0 := by
    rintro ℓ ⟨s, hs⟩
    have hm := hρ.marginal s (ℓ s)
    rw [hs, Nat.cast_zero, zero_div] at hm
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun ℓ' _ => hρ.nonneg ℓ')).1 hm ℓ
      (by simp)
  -- decompose any sum of the lift by label assignment
  have hdecomp : ∀ (P : (T → Fin b) → Prop) [DecidablePred P],
      ∑ σ ∈ univ.filter P, L.liftLab ρ σ =
        ∑ ℓ, ∑ σ ∈ (L.fiber ℓ).filter P, L.liftLab ρ σ := by
    intro P _
    rw [← Finset.sum_fiberwise (s := univ.filter P) (g := fun σ => fun t => L.lab t (σ t))
      (f := L.liftLab ρ)]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp [mem_fiber, and_comm]
  refine ⟨fun σ => div_nonneg (hρ.nonneg _) (L.prod_mult_pos σ).le, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [consistent_iff] at hσ
    simp [liftLab, hρ.consistent _ hσ]
  · -- total mass
    have := hdecomp (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, ← hρ.total]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hℓ : ∀ s, 0 < L.mult s (ℓ s)
    · -- sum over the fiber, splitting at an arbitrary table is unnecessary: count directly
      have hval : ∀ σ ∈ L.fiber ℓ, L.liftLab ρ σ = ρ ℓ / ∏ s, (L.mult s (ℓ s) : ℝ) := by
        intro σ hσ; rw [mem_fiber] at hσ
        have hσ' : ∀ t, L.lab t (σ t) = ℓ t := fun t => congrFun hσ t
        simp only [liftLab, hσ']
      rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.sum_congr rfl hval,
        Finset.sum_const, nsmul_eq_mul, fiber, Fintype.card_piFinset]
      have : ∀ s, ((univ.filter fun e => L.lab s e = ℓ s).card : ℝ) = L.mult s (ℓ s) :=
        fun s => rfl
      push_cast
      simp_rw [this]
      have hP : 0 < ∏ s, (L.mult s (ℓ s) : ℝ) :=
        Finset.prod_pos fun s _ => by exact_mod_cast hℓ s
      field_simp
    · push Not at hℓ
      obtain ⟨s, hs⟩ := hℓ
      have hs0 : L.mult s (ℓ s) = 0 := Nat.le_zero.1 hs
      rw [hzero ℓ ⟨s, hs0⟩]
      apply Finset.sum_eq_zero
      intro σ hσ
      simp only [Finset.mem_filter] at hσ
      have := (mem_fiber L).1 hσ.1
      simp [liftLab, this, hzero ℓ ⟨s, hs0⟩]
  · intro t e
    rw [hdecomp (fun σ => σ t = e)]
    have : ∀ ℓ : T → Λ, ∑ σ ∈ (L.fiber ℓ).filter (fun σ => σ t = e), L.liftLab ρ σ =
        if ℓ t = L.lab t e then ρ ℓ / L.mult t (L.lab t e) else 0 := by
      intro ℓ
      by_cases hℓ : ∀ s, 0 < L.mult s (ℓ s)
      · rw [L.sum_lift_fiber ρ ℓ t e hℓ]
        by_cases h : L.lab t e = ℓ t
        · rw [ite_eq_left h, ite_eq_left h.symm, h]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      · push Not at hℓ
        obtain ⟨s, hs⟩ := hℓ
        have h0 := hzero ℓ ⟨s, Nat.le_zero.1 hs⟩
        rw [Finset.sum_eq_zero]
        · simp [h0]
        · intro σ hσ
          have := (mem_fiber L).1 (Finset.mem_filter.1 hσ).1
          simp [liftLab, this, h0]
    simp_rw [this]
    rw [← Finset.sum_filter, ← Finset.sum_div, hρ.marginal]
    have hm : 0 < L.mult t (L.lab t e) := Finset.card_pos.2 ⟨e, by simp⟩
    have hm' : (0 : ℝ) < L.mult t (L.lab t e) := by exact_mod_cast hm
    field_simp

theorem eventProb_liftLab {ρ : (T → Λ) → ℝ} (hρ : L.Feasible ρ) (tA tB : T)
    (SA SB : Finset Λ) (hb : 0 < b) :
    TableSystem.eventProb (L.liftLab ρ) tA tB (L.entries tA SA) (L.entries tB SB) =
      labelProb ρ tA tB SA SB := by
  have hμ := L.balanced_of_feasible hρ hb
  -- pushing the lift forward recovers `ρ`
  have hpush : L.pushLab (L.liftLab ρ) = ρ := by
    funext ℓ
    by_cases hℓ : ∀ s, 0 < L.mult s (ℓ s)
    · unfold pushLab
      have hval : ∀ σ ∈ univ.filter (fun σ : T → Fin b => (fun t => L.lab t (σ t)) = ℓ),
          L.liftLab ρ σ = ρ ℓ / ∏ s, (L.mult s (ℓ s) : ℝ) := by
        intro σ hσ
        simp only [Finset.mem_filter] at hσ
        have hσ' : ∀ t, L.lab t (σ t) = ℓ t := fun t => congrFun hσ.2 t
        simp only [liftLab, hσ']
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hset : univ.filter (fun σ : T → Fin b => (fun t => L.lab t (σ t)) = ℓ) = L.fiber ℓ := by
        ext σ; simp [mem_fiber]
      rw [hset, fiber, Fintype.card_piFinset]
      push_cast
      have : ∀ s, ((univ.filter fun e => L.lab s e = ℓ s).card : ℝ) = L.mult s (ℓ s) :=
        fun s => rfl
      simp_rw [this]
      have hP : 0 < ∏ s, (L.mult s (ℓ s) : ℝ) :=
        Finset.prod_pos fun s _ => by exact_mod_cast hℓ s
      field_simp
    · push Not at hℓ
      obtain ⟨s, hs⟩ := hℓ
      have hm := hρ.marginal s (ℓ s)
      rw [Nat.le_zero.1 hs, Nat.cast_zero, zero_div] at hm
      have h0 : ρ ℓ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun ℓ' _ => hρ.nonneg ℓ')).1 hm ℓ (by simp)
      rw [h0]
      apply Finset.sum_eq_zero
      intro σ hσ
      simp only [Finset.mem_filter] at hσ
      simp [liftLab, hσ.2, h0]
  rw [← labelProb_pushLab, hpush]

end LabeledSystem

end FracDenom

namespace FracDenom

open Finset

/-! ### Probabilities of label predicates -/

/-- Indicator of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Probability of a label predicate at one table, from the label counts. -/
lemma sum_pred {T Λ' : Type} [Fintype T] [DecidableEq T] [Fintype Λ'] [DecidableEq Λ'] {b : ℕ}
    (L : LabeledSystem T b Λ') {ρ : (T → Λ') → ℝ} (hρ : L.Feasible ρ) (t : T) (P : Λ' → Prop)
    [DecidablePred P] :
    ∑ ℓ, (if P (ℓ t) then ρ ℓ else 0) = (univ.filter fun e => P (L.lab t e)).card / b := by
  have h1 : ∀ ℓ : T → Λ', (if P (ℓ t) then ρ ℓ else 0) =
      ∑ l, if ℓ t = l then (if P l then ρ ℓ else 0) else 0 := fun ℓ => by
    rw [Finset.sum_ite_eq]; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ l : Λ', (∑ ℓ : T → Λ', if ℓ t = l then (if P l then ρ ℓ else 0) else 0) =
      if P l then (L.mult t l : ℝ) / b else 0 := fun l => by
    split_ifs with hl
    · rw [← hρ.marginal t l, Finset.sum_filter]
    · simp
  simp_rw [h2]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := L.lab t) (t := univ.filter P)
    (fun e he => by simpa using he)]
  push_cast
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [LabeledSystem.mult]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  constructor
  · intro h; exact ⟨h ▸ hl, h⟩
  · exact fun h => h.2

end FracDenom
