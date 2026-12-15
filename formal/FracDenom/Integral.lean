/-
Integral optimal colorings from families of trials.

The lattice-point part of Theorem `markuniversal` needs the integral form of the
correspondences of `Tables.lean`, `Labeled.lean`, `Split.lean` and `Palette6.lean`: a list
of trials meeting the quotas exactly becomes a multiset of independent sets covering every
vertex exactly `s` times.  Multisets are handled as families indexed by a finite type.

* `TableSystem.intColoring_of_family`: a family of consistent selections hitting every
  entry exactly `s` times gives an integral coloring at scale `s`, with event counts read
  off the family;
* `LabeledSystem.alloc`: a family of label assignments whose label counts are
  `mult · s` is realized by entries hitting every entry exactly `s` times (paper: "allocate
  the occurrences of each entry type to its individual vertices `s` times each");
* `Palette6.family6`: trials and rotations give such a family for `system6`.
-/
import FracDenom.Split
import FracDenom.Palette6

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An integral coloring at scale `s` of total weight `b s`: a multiset of independent sets
covering every vertex at least `s` times. -/
structure IntColoring (G : SimpleGraph V) (b s : ℕ) where
  w : Finset V → ℕ
  indep : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)
  total : ∑ I, w I = b * s
  cover : ∀ v, s ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I

/-- The event count of an integral coloring. -/
def intEvent (w : Finset V → ℕ) (A B : Finset V) : ℕ :=
  ∑ I ∈ univ.filter (MeetsBoth A B), w I

namespace TableSystem

variable {T : Type} [Fintype T] [DecidableEq T] {b : ℕ} (C : TableSystem T b)

lemma sum_fiber_card {Ω : Type} [Fintype Ω] (g : Ω → Finset (T × Fin b))
    (P : Finset (T × Fin b) → Prop) [DecidablePred P] :
    ∑ I ∈ univ.filter P, (univ.filter fun o => g o = I).card =
      (univ.filter fun o => P (g o)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := univ.filter P)]
  · refine Finset.sum_congr rfl fun I hI => ?_
    congr 1; ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    constructor
    · rintro rfl; exact ⟨hI, rfl⟩
    · exact fun h => h.2
  · intro o ho; simpa using ho

/-- **Integral colorings from families of selections.** -/
theorem intColoring_of_family {Ω : Type} [Fintype Ω] {s : ℕ} (φ : Ω → T → Fin b)
    (hc : ∀ o, C.Consistent (φ o)) (hs : ∀ t e, (univ.filter fun o => φ o t = e).card = s)
    (hcard : Fintype.card Ω = b * s) :
    ∃ lam : IntColoring C.graph b s, ∀ (tA tB : T) (EA EB : Finset (Fin b)),
      intEvent lam.w (mark tA EA) (mark tB EB) =
        (univ.filter fun o => φ o tA ∈ EA ∧ φ o tB ∈ EB).card := by
  classical
  let w : Finset (T × Fin b) → ℕ := fun I => (univ.filter fun o => selSet (φ o) = I).card
  refine ⟨⟨w, fun I hI => ?_, ?_, fun v => ?_⟩, fun tA tB EA EB => ?_⟩
  · obtain ⟨o, ho⟩ : ∃ o, selSet (φ o) = I := by
      by_contra h; push Not at h
      exact hI (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun o _ => h o))
    rw [← ho]; exact C.selSet_indep (hc o)
  · rw [← hcard, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun o => selSet (φ o)) (t := univ) (fun _ _ => Finset.mem_univ _)]
  · have := sum_fiber_card (fun o => selSet (φ o)) (fun I => v ∈ I)
    rw [this]
    simp only [mem_selSet]
    rw [hs]
  · unfold intEvent
    rw [sum_fiber_card (fun o => selSet (φ o)) (MeetsBoth (mark tA EA) (mark tB EB))]
    simp_rw [meetsBoth_selSet]

end TableSystem

namespace LabeledSystem

variable {T : Type} [Fintype T] [DecidableEq T] {b : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (L : LabeledSystem T b Λ)

/-- One table at a time: a labeled family is realized by entries, each hit `s` times. -/
lemma alloc_table (_hb : 0 < b) {Ω : Type} [Fintype Ω] (ℓ : Ω → Λ) (t : T) {s : ℕ}
    (h : ∀ l, (univ.filter fun o => ℓ o = l).card = L.mult t l * s) :
    ∃ φ : Ω → Fin b, (∀ o, L.lab t (φ o) = ℓ o) ∧
      ∀ e, (univ.filter fun o => φ o = e).card = s := by
  classical
  have hE : ∀ l, Nonempty ({o // ℓ o = l} ≃ ({e // L.lab t e = l} × Fin s)) := by
    intro l
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, h, Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin]
    rfl
  let E := fun l => (hE l).some
  let φ : Ω → Fin b := fun o => ((E (ℓ o)) ⟨o, rfl⟩).1.1
  have hlab : ∀ o, L.lab t (φ o) = ℓ o := fun o => ((E (ℓ o)) ⟨o, rfl⟩).1.2
  refine ⟨φ, hlab, fun e => ?_⟩
  generalize hl' : L.lab t e = l
  -- the fiber over `e` lies over the label `l`
  have hsub : (univ.filter fun o => φ o = e) =
      (univ.filter fun o : {o // ℓ o = l} => ((E l) o).1.1 = e).map
        (Function.Embedding.subtype _) := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro ho
      have hl : ℓ o = l := by rw [← hlab o, ho, hl']
      refine ⟨hl, ?_⟩
      subst hl; exact ho
    · rintro ⟨hl, ho⟩
      subst hl; exact ho
  rw [hsub, Finset.card_map]
  have : (univ.filter fun o : {o // ℓ o = l} => ((E l) o).1.1 = e).card =
      (univ.filter fun q : {e' // L.lab t e' = l} × Fin s => q.1.1 = e).card := by
    refine Finset.card_bij (fun o _ => E l o) (fun o ho => by simpa using ho)
      (fun o _ o' _ h => (E l).injective h) (fun q hq => ⟨(E l).symm q, by simpa using hq, by simp⟩)
  rw [this]
  refine Eq.trans (Finset.card_bij (s := (univ : Finset (Fin s)))
    (fun k _ => ((⟨e, hl'⟩ : {e' // L.lab t e' = l}), k)) (fun k _ => by simp)
    (fun k _ k' _ h => by simp only [Prod.mk.injEq] at h; exact h.2)
    (fun q hq => ⟨q.2, Finset.mem_univ _, ?_⟩)).symm (by simp)
  obtain ⟨⟨e', he'⟩, k⟩ := q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  subst hq; rfl

/-- **Allocation**: a family of label assignments with label counts `mult · s` is
realized by entries hitting every entry exactly `s` times. -/
theorem alloc (hb : 0 < b) {Ω : Type} [Fintype Ω] (ℓ : Ω → T → Λ) {s : ℕ}
    (h : ∀ t l, (univ.filter fun o => ℓ o t = l).card = L.mult t l * s) :
    ∃ φ : Ω → T → Fin b, (∀ o t, L.lab t (φ o t) = ℓ o t) ∧
      ∀ t e, (univ.filter fun o => φ o t = e).card = s := by
  choose φ hφ using fun t => L.alloc_table hb (fun o => ℓ o t) t (h t)
  exact ⟨fun o t => φ t o, fun o t => (hφ t).1 o, fun t e => (hφ t).2 e⟩

/-- **Integral colorings from labeled families.** -/
theorem intColoring_of_labels (hb : 0 < b) [Nonempty T] {Ω : Type} [Fintype Ω]
    (ℓ : Ω → T → Λ) {s : ℕ} (hcons : ∀ o, L.Consistent (ℓ o))
    (h : ∀ t l, (univ.filter fun o => ℓ o t = l).card = L.mult t l * s) :
    ∃ lam : IntColoring L.toTables.graph b s, ∀ (tA tB : T) (SA SB : Finset Λ),
      intEvent lam.w (TableSystem.mark tA (L.entries tA SA)) (TableSystem.mark tB (L.entries tB SB)) =
        (univ.filter fun o => ℓ o tA ∈ SA ∧ ℓ o tB ∈ SB).card := by
  classical
  obtain ⟨φ, hlab, hs⟩ := L.alloc hb ℓ h
  have hcard : Fintype.card Ω = b * s := by
    obtain ⟨t⟩ := ‹Nonempty T›
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun o => φ o t)
      (t := univ) (fun _ _ => Finset.mem_univ _)]
    simp only [hs]
    simp
  obtain ⟨lam, hlam⟩ := L.toTables.intColoring_of_family φ (fun o => by
    rw [consistent_iff]
    have : (fun t => L.lab t (φ o t)) = ℓ o := funext (hlab o)
    rw [this]; exact hcons o) hs hcard
  refine ⟨lam, fun tA tB SA SB => ?_⟩
  rw [hlam]
  apply congrArg; ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, entries, hlab]

end LabeledSystem


/-! ### Splitting, integrally -/

namespace LabeledSystem

variable {T : Type} [Fintype T] [DecidableEq T] {b : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (L : LabeledSystem T b Λ) (Lk : Finset (T × T))

lemma family_split {Ω : Type} [Fintype Ω] (ℓ : Ω → T → Λ) {s : ℕ}
    (hcons : ∀ o, L.Consistent (ℓ o))
    (h : ∀ t l, (univ.filter fun o => ℓ o t = l).card = L.mult t l * s) :
    (∀ o, (L.split Lk).Consistent (dup Lk (ℓ o))) ∧
      ∀ x l, (univ.filter fun o => dup Lk (ℓ o) x = l).card = (L.split Lk).mult x l * s :=
  ⟨fun o => consistent_dup (hcons o), fun x l => h x.1 l⟩

end LabeledSystem

/-! ### Trials and rotations -/

namespace Palette6

open Signal

variable {Var Cl Cl₂ J : Type} [Fintype Var] [DecidableEq Var] [Fintype Cl] [DecidableEq Cl]
  [Fintype Cl₂] [DecidableEq Cl₂]
  [Fintype J] [DecidableEq J]
variable (lit : Cl → Fin 3 → Var × Bool) (lit₂ : Cl₂ → Fin 2 → Var × Bool) (out : J → Var)
  (hq : J → ℕ)

lemma card_prod_filter {n : ℕ} (P : Fin n × Fin 3 → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ k : Fin n, (univ.filter fun r : Fin 3 => P (k, r)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_filter]

/-- **The integral family of a list of trials.**  Every trial, under each of the three
rotations, gives a consistent label assignment; the label counts are `mult · s` when the
quotas hold exactly; the marked count is the number of trials with the observation true. -/
theorem family6 (hh : ∀ j, hq j ≤ 2) {s : ℕ} (τ : Fin (2 * s) → Var → Bool)
    (hsat : ∀ k, Sat lit lit₂ (τ k))
    (hquota : ∀ j, (univ.filter fun k => τ k (out j) = true).card = hq j * s) :
    (∀ o : Fin (2 * s) × Fin 3, (system6 lit lit₂ out hq).Consistent (ℓOf6 lit lit₂ out τ o.1 o.2)) ∧
    (∀ t l, (univ.filter fun o : Fin (2 * s) × Fin 3 => ℓOf6 lit lit₂ out τ o.1 o.2 t = l).card =
      (system6 lit lit₂ out hq).mult t l * s) ∧
    ∀ obs : Var, (univ.filter fun o : Fin (2 * s) × Fin 3 =>
      ℓOf6 lit lit₂ out τ o.1 o.2 tA6 ∈ S0 ∧ ℓOf6 lit lit₂ out τ o.1 o.2 (tB6 obs) ∈ S0).card =
        (univ.filter fun k => τ k obs = true).card := by
  classical
  refine ⟨fun o => consistent_ℓOf6 lit lit₂ out hq τ (hsat o.1) o.2, fun t l => ?_, fun obs => ?_⟩
  · rw [card_prod_filter]
    rcases t with x | j
    · have hm : (system6 lit lit₂ out hq).mult (Sum.inl x) l = if l.2 = false then 2 else 0 :=
        card_vlab6 l
      rw [hm]
      obtain ⟨c, β⟩ := l
      cases β
      · have : ∀ k : Fin (2 * s), (univ.filter fun r : Fin 3 =>
            ℓOf6 lit lit₂ out τ k r (Sum.inl x) = (c, false)).card = 1 := by
          intro k
          rw [← card_rot (colOf lit lit₂ (τ k) x) c]
          congr 1; ext r; simp [ℓOf6]
        simp [this]
      · have : ∀ k : Fin (2 * s), (univ.filter fun r : Fin 3 =>
            ℓOf6 lit lit₂ out τ k r (Sum.inl x) = (c, true)).card = 0 := by
          intro k; simp [ℓOf6]
        simp [this]
    · have hm : (system6 lit lit₂ out hq).mult (Sum.inr j) l = if l.2 then hq j else 2 - hq j :=
        card_qlab6 _ (hh j) l
      rw [hm]
      obtain ⟨c, β⟩ := l
      have hk : ∀ k : Fin (2 * s), (univ.filter fun r : Fin 3 =>
          ℓOf6 lit lit₂ out τ k r (Sum.inr j) = (c, β)).card =
            if τ k (out j) = β then 1 else 0 := by
        intro k
        by_cases hb : τ k (out j) = β
        · rw [ite_eq_left hb]
          rw [Finset.card_eq_one]; refine ⟨c, ?_⟩
          ext r; simp [ℓOf6, hb]
        · rw [ite_eq_right hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _; simp [ℓOf6, hb]
      simp_rw [hk]
      rw [← Finset.card_filter]
      cases β
      · have htot := Finset.card_filter_add_card_filter_not (s := univ)
          (fun k : Fin (2 * s) => τ k (out j) = true)
        rw [hquota j] at htot
        simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at htot
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.sub_mul]; omega
      · simp only [ite_true]; exact hquota j
  · rw [card_prod_filter]
    have hk : ∀ k : Fin (2 * s), (univ.filter fun r : Fin 3 =>
        ℓOf6 lit lit₂ out τ k r tA6 ∈ S0 ∧ ℓOf6 lit lit₂ out τ k r (tB6 obs) ∈ S0).card =
          if τ k obs = true then 1 else 0 := by
      intro k
      by_cases hb : τ k obs = true
      · rw [ite_eq_left hb, Finset.card_eq_one]; refine ⟨0, ?_⟩
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ℓOf6, S0,
          colOf, hb, ite_true]
        constructor
        · rintro ⟨h0, -⟩; simpa using h0
        · rintro rfl; simp
      · rw [ite_eq_right hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        simp only [ℓOf6, S0, Finset.mem_filter, Finset.mem_univ, true_and, colOf,
          not_and]
        intro h0
        have hr : r = 0 := by simpa using h0
        subst hr
        simp [hb]
    simp only [hk]
    rw [← Finset.card_filter]

end Palette6

end FracDenom
