/-
Count programs in three sectors.

A count program (`Count.lean`) is compiled into a system of exactly-one triples and equal
counts (`Sectors.lean`).  An addition `a + b = c` uses three fresh wires with the counts of
`a`, `b`, `c`, and one triple saying that the first two are disjoint with union the third.
The result is linear in the size of the program.
-/
import FracDenom.Sectors
import FracDenom.Count

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.SectorProg

open Sectors _root_.FracDenom.Count

lemma triple_iff {W : Type} (τ : W → Bool) (l₀ l₁ l₂ : W × Bool) :
    (∃! j : Fin 3, Holds τ (![l₀, l₁, l₂] j)) ↔
      (Holds τ l₀ ∧ ¬ Holds τ l₁ ∧ ¬ Holds τ l₂) ∨ (¬ Holds τ l₀ ∧ Holds τ l₁ ∧ ¬ Holds τ l₂) ∨
        (¬ Holds τ l₀ ∧ ¬ Holds τ l₁ ∧ Holds τ l₂) := by
  unfold ExistsUnique
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ]
  by_cases h0 : Holds τ l₀ <;> by_cases h1 : Holds τ l₁ <;> by_cases h2 : Holds τ l₂ <;>
    simp [h0, h1, h2]

variable {V : Type} (P : Prog V)

/-- Wires: the variables, a false wire, and three wires per addition. -/
abbrev PW := V ⊕ Unit ⊕ (Fin P.adds.length × Fin 3)
/-- Triples. -/
abbrev PC := Fin P.adds.length ⊕ Unit ⊕ Fin P.fulls.length ⊕ Fin P.zeros.length
/-- Equal counts. -/
abbrev PE := Fin P.eqs.length ⊕ (Fin P.adds.length × Fin 3)

variable {P} in
/-- A variable as a wire. -/
abbrev wv (v : V) : PW P := Sum.inl v
variable {P} in
/-- The false wire. -/
abbrev wf : PW P := Sum.inr (Sum.inl ())
variable {P} in
/-- A wire of an addition. -/
abbrev wa (k : Fin P.adds.length) (i : Fin 3) : PW P := Sum.inr (Sum.inr (k, i))

/-- The system of a program. -/
def sys : Sys (PW P) (PC P) (PE P) where
  lit
    | Sum.inl k => ![(wa k 0, true), (wa k 1, true), (wa k 2, false)]
    | Sum.inr (Sum.inl _) => ![(wf, true), (wf, true), (wf, false)]
    | Sum.inr (Sum.inr (Sum.inl i)) => ![(wv (P.fulls.get i), true), (wf, true), (wf, true)]
    | Sum.inr (Sum.inr (Sum.inr i)) => ![(wv (P.zeros.get i), false), (wf, true), (wf, true)]
  eqn
    | Sum.inl i => (wv (P.eqs.get i).1, wv (P.eqs.get i).2)
    | Sum.inr (k, i) => (wa k i, wv (![(P.adds.get k).1, (P.adds.get k).2.1,
        (P.adds.get k).2.2] i))

/-- What the triples say about a trial. -/
lemma ok_iff (τ : PW P → Bool) : (sys P).Ok τ ↔ τ wf = false ∧
    (∀ k, (τ (wa k 2) = false ∧ τ (wa k 0) = false ∧ τ (wa k 1) = false) ∨
      (τ (wa k 2) = true ∧ τ (wa k 0) = !(τ (wa k 1)))) ∧
    (∀ i, τ (wv (P.fulls.get i)) = true) ∧ ∀ i, τ (wv (P.zeros.get i)) = false := by
  constructor
  · intro h
    have hf : τ wf = false := by
      have := (triple_iff _ _ _ _).1 (h (Sum.inr (Sum.inl ())))
      simp only [Holds] at this
      revert this; cases τ wf <;> simp
    refine ⟨hf, fun k => ?_, fun i => ?_, fun i => ?_⟩
    · have := (triple_iff _ _ _ _).1 (h (Sum.inl k))
      simp only [Holds] at this
      revert this; cases τ (wa k 0) <;> cases τ (wa k 1) <;> cases τ (wa k 2) <;> simp
    · have := (triple_iff _ _ _ _).1 (h (Sum.inr (Sum.inr (Sum.inl i))))
      simp only [Holds, hf] at this
      simpa using this
    · have := (triple_iff _ _ _ _).1 (h (Sum.inr (Sum.inr (Sum.inr i))))
      simp only [Holds, hf] at this
      simpa using this
  · rintro ⟨hf, ha, h1, h0⟩ (k | _ | i | i)
    · refine (triple_iff _ _ _ _).2 ?_
      have := ha k
      simp only [Holds]
      revert this; cases τ (wa k 0) <;> cases τ (wa k 1) <;> cases τ (wa k 2) <;> simp
    · exact (triple_iff _ _ _ _).2 (by simp [Holds, hf])
    · refine (triple_iff _ _ _ _).2 ?_
      have := h1 i
      simp only [Holds, hf, this]; simp
    · refine (triple_iff _ _ _ _).2 ?_
      have := h0 i
      simp only [Holds, hf, this]; simp

/-- **Soundness**: the wire probabilities solve the program at scale one. -/
theorem sound {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → PW P → Bool}
    (h : (sys P).Meets p σ) :
    P.Sol (1 : ℝ) (fun v => ∑ o ∈ univ.filter (fun o => σ o (wv v) = true), p o) := by
  have hok := fun o h0 => (ok_iff P (σ o)).1 (h.ok o h0)
  refine ⟨⟨fun e he => ?_, fun a ha => ?_, fun v hv => ?_, fun v hv => ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
    exact h.count (Sum.inl i)
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.1 ha
    have e0 := h.count (Sum.inr (k, 0))
    have e1 := h.count (Sum.inr (k, 1))
    have e2 := h.count (Sum.inr (k, 2))
    change ∑ o ∈ univ.filter (fun o => σ o (wa k 0) = true), p o =
      ∑ o ∈ univ.filter (fun o => σ o (wv (P.adds.get k).1) = true), p o at e0
    change ∑ o ∈ univ.filter (fun o => σ o (wa k 1) = true), p o =
      ∑ o ∈ univ.filter (fun o => σ o (wv (P.adds.get k).2.1) = true), p o at e1
    change ∑ o ∈ univ.filter (fun o => σ o (wa k 2) = true), p o =
      ∑ o ∈ univ.filter (fun o => σ o (wv (P.adds.get k).2.2) = true), p o at e2
    beta_reduce
    rw [← e0, ← e1, ← e2, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h0 : p o = 0
    · simp [h0]
    rcases (hok o h0).2.1 k with ⟨a, b, c⟩ | ⟨a, b⟩
    · simp [a, b, c]
    · cases hb : σ o (wa k 1) <;> simp [a, b, hb]
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hv
    beta_reduce
    rw [← h.total, Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h0 : p o = 0
    · simp [h0]
    rw [(hok o h0).2.2.1 i]; simp
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hv
    beta_reduce
    rw [Finset.sum_filter]
    refine Finset.sum_eq_zero fun o _ => ?_
    by_cases h0 : p o = 0
    · simp [h0]
    rw [(hok o h0).2.2.2 i]; simp
  · exact Finset.sum_nonneg fun o _ => h.nonneg o
  · rw [← h.total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun o _ _ => h.nonneg o

lemma card_interval {s a b : ℕ} (h : a + b ≤ s) :
    (univ.filter fun t : Fin s => a ≤ t.val ∧ t.val < a + b).card = b := by
  have : (univ.filter fun t : Fin s => a ≤ t.val ∧ t.val < a + b) =
      (Finset.Ico a (a + b)).attachFin (fun n hn => by
        have := Finset.mem_Ico.1 hn; omega) := by
    ext t; simp [Finset.mem_attachFin]
  rw [this, Finset.card_attachFin, Nat.card_Ico]; omega

lemma card_initial {s a : ℕ} (h : a ≤ s) :
    (univ.filter fun t : Fin s => t.val < a).card = a := by
  have := card_interval (s := s) (a := 0) (b := a) (by omega)
  simpa using this

lemma add_trial (t : ℕ) {a b c : ℕ} (h : a + b = c) :
    (decide (t < c) = false ∧ decide (t < a) = false ∧ decide (a ≤ t ∧ t < a + b) = false) ∨
      (decide (t < c) = true ∧ decide (t < a) = !decide (a ≤ t ∧ t < a + b)) := by
  subst h
  by_cases c0 : t < a
  · right
    have h1 : t < a + b := by omega
    have h2 : ¬ a ≤ t := by omega
    simp [c0, h1, h2]
  · by_cases c1 : t < a + b
    · right
      have h2 : a ≤ t := by omega
      simp [c0, c1, h2]
    · left; simp [c0, c1]

/-- The trials of a solution. -/
def trial (u : V → ℕ) (t : ℕ) : PW P → Bool
  | Sum.inl v => decide (t < u v)
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (k, i)) =>
      ![decide (t < u (P.adds.get k).1),
        decide (u (P.adds.get k).1 ≤ t ∧ t < u (P.adds.get k).1 + u (P.adds.get k).2.1),
        decide (t < u (P.adds.get k).2.2)] i

/-- **Completeness**: an integral solution at scale `s` is the vector of counts of `s`
trials satisfying the system. -/
theorem complete {s : ℕ} {u : V → ℕ} (h : P.Sol s u) :
    (∀ t : Fin s, (sys P).Ok (trial P u t)) ∧
    (∀ e, (univ.filter fun t : Fin s => trial P u t ((sys P).eqn e).1 = true).card =
      (univ.filter fun t : Fin s => trial P u t ((sys P).eqn e).2 = true).card) ∧
    ∀ v, (univ.filter fun t : Fin s => trial P u t (wv v) = true).card = u v := by
  obtain ⟨⟨he, ha, h1, h0⟩, hb⟩ := h
  have hv : ∀ v, (univ.filter fun t : Fin s => trial P u t (wv v) = true).card = u v := by
    intro v
    simp only [trial, decide_eq_true_eq]
    exact card_initial (hb v).2
  refine ⟨fun t => (ok_iff P _).2 ⟨rfl, fun k => ?_, fun i => ?_, fun i => ?_⟩, ?_, hv⟩
  · exact add_trial t (ha _ (List.get_mem P.adds k))
  · have := h1 _ (List.get_mem P.fulls i)
    simp only [trial, this, decide_eq_true_eq]; exact t.isLt
  · have := h0 _ (List.get_mem P.zeros i)
    simp only [trial, this, decide_eq_false_iff_not]; omega
  · rintro (i | ⟨k, i⟩)
    · exact (hv _).trans ((he _ (List.get_mem P.eqs i)).trans (hv _).symm)
    · have hs := ha _ (List.get_mem P.adds k)
      refine Eq.trans ?_ (hv _).symm
      fin_cases i
      · simp only [sys, trial]
        have := card_initial (hb (P.adds.get k).1).2
        simpa using this
      · simp only [sys, trial]
        have hle : u (P.adds.get k).1 + u (P.adds.get k).2.1 ≤ s := by rw [hs]; exact (hb _).2
        have := card_interval hle
        simpa using this
      · simp only [sys, trial]
        have := card_initial (hb (P.adds.get k).2.2).2
        simpa using this

end FracDenom.SectorProg
