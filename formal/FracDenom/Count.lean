/-
Count programs: linear relations on bounded counts.

A count program over variables `V` lists equalities `u v = u w`, additions
`u a + u b = u c`, and variables pinned to `s` or to `0`.  A solution at scale `s` gives
every variable a value in `[0, s]` satisfying all relations.  This file proves the
arithmetic of the paper's proof of Theorem `markuniversal`:

* `sumEq`: equality of two sums of counts `∑ u (f i) = ∑ u (g j)`, imposed by an array
  with row and column partial sums (sound in any additive monoid, complete over `ℕ` by the
  interval-overlap transport);
* helpers for the binary polytope program of `Binary.lean` (`Mr`, `int_toNat_sub`,
  `slack_sum`).
-/
import FracDenom.Prelude

open Finset

namespace FracDenom.Count

/-- A count program. -/
structure Prog (V : Type) where
  eqs : List (V × V)
  adds : List (V × V × V)
  fulls : List V
  zeros : List V

namespace Prog

variable {V W : Type}

/-- The relations hold (no bounds). -/
def Holds {K : Type} [Add K] (P : Prog V) (s : K) [Zero K] (u : V → K) : Prop :=
  (∀ e ∈ P.eqs, u e.1 = u e.2) ∧ (∀ a ∈ P.adds, u a.1 + u a.2.1 = u a.2.2) ∧
    (∀ v ∈ P.fulls, u v = s) ∧ (∀ v ∈ P.zeros, u v = 0)

/-- A solution at scale `s`: relations and bounds `0 ≤ u ≤ s`. -/
def Sol {K : Type} [Add K] [Zero K] [LE K] (P : Prog V) (s : K) (u : V → K) : Prop :=
  P.Holds s u ∧ ∀ v, 0 ≤ u v ∧ u v ≤ s

/-- Rename variables. -/
def map (f : V → W) (P : Prog V) : Prog W :=
  ⟨P.eqs.map (Prod.map f f), P.adds.map (fun a => (f a.1, f a.2.1, f a.2.2)),
    P.fulls.map f, P.zeros.map f⟩

/-- Concatenate a list of programs. -/
def join (L : List (Prog V)) : Prog V :=
  ⟨L.flatMap Prog.eqs, L.flatMap Prog.adds, L.flatMap Prog.fulls, L.flatMap Prog.zeros⟩

variable {K : Type} [Add K] [Zero K]

lemma holds_map {f : V → W} {P : Prog V} {s : K} {u : W → K} :
    (P.map f).Holds s u ↔ P.Holds s (u ∘ f) := by
  simp only [Holds, map, List.mem_map, Function.comp]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun e he => h1 _ ⟨e, he, rfl⟩, fun a ha => h2 _ ⟨a, ha, rfl⟩,
      fun v hv => h3 _ ⟨v, hv, rfl⟩, fun v hv => h4 _ ⟨v, hv, rfl⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩; exact h1 e he
    · rintro _ ⟨a, ha, rfl⟩; exact h2 a ha
    · rintro _ ⟨v, hv, rfl⟩; exact h3 v hv
    · rintro _ ⟨v, hv, rfl⟩; exact h4 v hv

lemma holds_join {L : List (Prog V)} {s : K} {u : V → K} :
    (join L).Holds s u ↔ ∀ P ∈ L, P.Holds s u := by
  simp only [Holds, join, List.mem_flatMap]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ P hP
    exact ⟨fun e he => h1 e ⟨P, hP, he⟩, fun a ha => h2 a ⟨P, hP, ha⟩,
      fun v hv => h3 v ⟨P, hP, hv⟩, fun v hv => h4 v ⟨P, hP, hv⟩⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro e ⟨P, hP, he⟩; exact (h P hP).1 e he
    · rintro a ⟨P, hP, ha⟩; exact (h P hP).2.1 a ha
    · rintro v ⟨P, hP, hv⟩; exact (h P hP).2.2.1 v hv
    · rintro v ⟨P, hP, hv⟩; exact (h P hP).2.2.2 v hv

end Prog

/-! ### Equality of two sums -/

section SumEq

variable {V : Type} {p q : ℕ}

/-- Variables of the sum-equality gadget: the outer variables and, for each cell of a
`(p+1) × (q+1)` array, the entry, its row partial sum and its column partial sum. -/
abbrev GV (V : Type) (p q : ℕ) := V ⊕ (Fin (p + 1) × Fin (q + 1) × Fin 3)

/-- The entry `(i, j)`. -/
def ent (i : Fin (p + 1)) (j : Fin (q + 1)) : GV V p q := Sum.inr (i, j, 0)
/-- The row partial sum through column `j`. -/
def rps (i : Fin (p + 1)) (j : Fin (q + 1)) : GV V p q := Sum.inr (i, j, 1)
/-- The column partial sum through row `i`. -/
def cps (i : Fin (p + 1)) (j : Fin (q + 1)) : GV V p q := Sum.inr (i, j, 2)

/-- **The sum-equality gadget** `∑ i, u (f i) = ∑ j, u (g j)`. -/
def sumEq (f : Fin (p + 1) → V) (g : Fin (q + 1) → V) : Prog (GV V p q) where
  eqs :=
    (List.finRange (p + 1)).map (fun i => (rps i 0, ent i 0)) ++
    (List.finRange (p + 1)).map (fun i => (rps i (Fin.last q), Sum.inl (f i))) ++
    (List.finRange (q + 1)).map (fun j => (cps 0 j, ent 0 j)) ++
    (List.finRange (q + 1)).map (fun j => (cps (Fin.last p) j, Sum.inl (g j)))
  adds :=
    (List.finRange (p + 1)).flatMap (fun i => (List.finRange q).map fun j =>
      (rps i j.castSucc, ent i j.succ, rps i j.succ)) ++
    (List.finRange (q + 1)).flatMap (fun j => (List.finRange p).map fun i =>
      (cps i.castSucc j, ent i.succ j, cps i.succ j))
  fulls := []
  zeros := []

variable {K : Type} [AddCommMonoid K]

lemma rps_eq {s : K} {f : Fin (p + 1) → V} {g : Fin (q + 1) → V} {u : GV V p q → K}
    (h : (sumEq f g).Holds s u) (i : Fin (p + 1)) :
    ∀ (k : ℕ) (hk : k < q + 1),
      u (rps i ⟨k, hk⟩) = ∑ j : Fin (q + 1) with j.val ≤ k, u (ent i j) := by
  obtain ⟨he, ha, -, -⟩ := h
  intro k
  induction k with
  | zero =>
    intro hk
    have := he (rps i 0, ent i 0) (by simp [sumEq]; exact Or.inl ⟨i, rfl, rfl⟩)
    rw [show (⟨0, hk⟩ : Fin (q + 1)) = 0 from rfl, this]
    rw [Finset.sum_eq_single (0 : Fin (q + 1))]
    · intro j hj hj0; exfalso; simp at hj; exact hj0 (Fin.ext (by simpa using hj))
    · simp
  | succ k ih =>
    intro hk
    have hadd := ha (rps i (⟨k, by omega⟩ : Fin q).castSucc, ent i (⟨k, by omega⟩ : Fin q).succ,
      rps i (⟨k, by omega⟩ : Fin q).succ) (by
        simp only [sumEq, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map,
          true_and]
        left; exact ⟨i, ⟨k, by omega⟩, rfl⟩)
    simp only at hadd
    have e1 : (⟨k, by omega⟩ : Fin q).castSucc = ⟨k, by omega⟩ := rfl
    have e2 : (⟨k, by omega⟩ : Fin q).succ = ⟨k + 1, hk⟩ := rfl
    rw [e1, e2, ih (by omega)] at hadd
    rw [← hadd]
    have : (univ.filter fun j : Fin (q + 1) => j.val ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (univ.filter fun j : Fin (q + 1) => j.val ≤ k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [this, Finset.sum_insert (by simp), add_comm]

lemma cps_eq {s : K} {f : Fin (p + 1) → V} {g : Fin (q + 1) → V} {u : GV V p q → K}
    (h : (sumEq f g).Holds s u) (j : Fin (q + 1)) :
    ∀ (k : ℕ) (hk : k < p + 1),
      u (cps ⟨k, hk⟩ j) = ∑ i : Fin (p + 1) with i.val ≤ k, u (ent i j) := by
  obtain ⟨he, ha, -, -⟩ := h
  intro k
  induction k with
  | zero =>
    intro hk
    have := he (cps 0 j, ent 0 j) (by simp [sumEq]; exact Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩)))
    rw [show (⟨0, hk⟩ : Fin (p + 1)) = 0 from rfl, this]
    rw [Finset.sum_eq_single (0 : Fin (p + 1))]
    · intro i hi hi0; exfalso; simp at hi; exact hi0 (Fin.ext (by simpa using hi))
    · simp
  | succ k ih =>
    intro hk
    have hadd := ha (cps (⟨k, by omega⟩ : Fin p).castSucc j, ent (⟨k, by omega⟩ : Fin p).succ j,
      cps (⟨k, by omega⟩ : Fin p).succ j) (by
        simp only [sumEq, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map,
          true_and]
        right; exact ⟨j, ⟨k, by omega⟩, rfl⟩)
    simp only at hadd
    have e1 : (⟨k, by omega⟩ : Fin p).castSucc = ⟨k, by omega⟩ := rfl
    have e2 : (⟨k, by omega⟩ : Fin p).succ = ⟨k + 1, hk⟩ := rfl
    rw [e1, e2, ih (by omega)] at hadd
    rw [← hadd]
    have : (univ.filter fun i : Fin (p + 1) => i.val ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (univ.filter fun i : Fin (p + 1) => i.val ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [this, Finset.sum_insert (by simp), add_comm]

/-- **Soundness of the sum-equality gadget.** -/
theorem sumEq_sound {s : K} {f : Fin (p + 1) → V} {g : Fin (q + 1) → V} {u : GV V p q → K}
    (h : (sumEq f g).Holds s u) :
    ∑ i, u (Sum.inl (f i)) = ∑ j, u (Sum.inl (g j)) := by
  have hrow : ∀ i, u (Sum.inl (f i)) = ∑ j, u (ent i j) := by
    intro i
    have := h.1 (rps i (Fin.last q), Sum.inl (f i)) (by simp [sumEq]; exact Or.inr (Or.inl ⟨i, rfl, rfl⟩))
    rw [← this, show Fin.last q = ⟨q, by omega⟩ from rfl, rps_eq h i q (by omega)]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hcol : ∀ j, u (Sum.inl (g j)) = ∑ i, u (ent i j) := by
    intro j
    have := h.1 (cps (Fin.last p) j, Sum.inl (g j)) (by simp [sumEq]; exact Or.inr (Or.inr (Or.inr ⟨j, rfl, rfl⟩)))
    rw [← this, show Fin.last p = ⟨p, by omega⟩ from rfl, cps_eq h j p (by omega)]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  simp_rw [hrow, hcol]
  exact Finset.sum_comm

/-! ### Transport over `ℕ` -/

lemma card_sigma_fiber {m : ℕ} (y : Fin m → ℕ) (i : Fin m) :
    (univ.filter fun x : (Σ i : Fin m, Fin (y i)) => x.1 = i).card = y i := by
  classical
  have : (univ.filter fun x : (Σ i : Fin m, Fin (y i)) => x.1 = i) =
      (univ : Finset (Fin (y i))).image (Sigma.mk i) := by
    ext ⟨i', k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro rfl; exact ⟨k, rfl⟩
    · rintro ⟨k', h⟩; cases h; rfl
  rw [this, Finset.card_image_of_injective _ sigma_mk_injective, Finset.card_univ,
    Fintype.card_fin]

/-- **Transport**: two families of naturals with equal sums are the row and column sums of
a natural array. -/
theorem transport {n m : ℕ} (y : Fin n → ℕ) (z : Fin m → ℕ) (h : ∑ i, y i = ∑ j, z j) :
    ∃ a : Fin n → Fin m → ℕ, (∀ i, ∑ j, a i j = y i) ∧ ∀ j, ∑ i, a i j = z j := by
  classical
  let e1 : Fin (∑ i, y i) ≃ (Σ i, Fin (y i)) := finSigmaFinEquiv.symm
  let e2 : Fin (∑ i, y i) ≃ (Σ j, Fin (z j)) := (finCongr h).trans finSigmaFinEquiv.symm
  refine ⟨fun i j => (univ.filter fun k => (e1 k).1 = i ∧ (e2 k).1 = j).card, fun i => ?_,
    fun j => ?_⟩
  · have := (Finset.card_eq_sum_card_fiberwise (s := univ.filter fun k => (e1 k).1 = i)
      (t := univ) (f := fun k => (e2 k).1) (fun _ _ => Finset.mem_univ _)).symm
    rw [show (univ.filter fun k => (e1 k).1 = i).card = y i by
      rw [← card_sigma_fiber y i, ← Finset.card_map e1.toEmbedding]
      congr 1; ext x; simp] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_filter]
  · have := (Finset.card_eq_sum_card_fiberwise (s := univ.filter fun k => (e2 k).1 = j)
      (t := univ) (f := fun k => (e1 k).1) (fun _ _ => Finset.mem_univ _)).symm
    rw [show (univ.filter fun k => (e2 k).1 = j).card = z j by
      rw [← card_sigma_fiber z j, ← Finset.card_map e2.toEmbedding]
      congr 1; ext x; simp] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_filter]; simp only [and_comm]

/-- **Completeness of the sum-equality gadget** over `ℕ`. -/
theorem sumEq_complete {s : ℕ} {f : Fin (p + 1) → V} {g : Fin (q + 1) → V} (w : V → ℕ)
    (hw : ∀ v, w v ≤ s) (h : ∑ i, w (f i) = ∑ j, w (g j)) :
    ∃ u : GV V p q → ℕ, (sumEq f g).Sol s u ∧ ∀ v, u (Sum.inl v) = w v := by
  classical
  obtain ⟨a, hr, hc⟩ := transport (fun i => w (f i)) (fun j => w (g j)) h
  let u : GV V p q → ℕ
    | Sum.inl v => w v
    | Sum.inr (i, j, 0) => a i j
    | Sum.inr (i, j, 1) => ∑ j' : Fin (q + 1) with j'.val ≤ j.val, a i j'
    | Sum.inr (i, j, 2) => ∑ i' : Fin (p + 1) with i'.val ≤ i.val, a i' j
  have hrow : ∀ i (j : Fin (q + 1)), ∑ j' : Fin (q + 1) with j'.val ≤ j.val, a i j' ≤ s :=
    fun i j => (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      ((hr i).le.trans (hw _))
  have hcol : ∀ (i : Fin (p + 1)) j, ∑ i' : Fin (p + 1) with i'.val ≤ i.val, a i' j ≤ s :=
    fun i j => (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      ((hc j).le.trans (hw _))
  refine ⟨u, ⟨⟨?_, ?_, by simp [sumEq], by simp [sumEq]⟩, fun v => ⟨Nat.zero_le _, ?_⟩⟩,
    fun v => rfl⟩
  · intro e he
    simp only [sumEq, List.mem_append, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · show ∑ j' : Fin (q + 1) with j'.val ≤ 0, a i j' = a i 0
      rw [Finset.sum_eq_single (0 : Fin (q + 1))]
      · intro j hj hj0; exfalso; simp at hj; exact hj0 (Fin.ext (by simpa using hj))
      · simp
    · show ∑ j' : Fin (q + 1) with j'.val ≤ q, a i j' = w (f i)
      rw [← hr i]; congr 1; ext j; simp; omega
    · show ∑ i' : Fin (p + 1) with i'.val ≤ 0, a i' j = a 0 j
      rw [Finset.sum_eq_single (0 : Fin (p + 1))]
      · intro i hi hi0; exfalso; simp at hi; exact hi0 (Fin.ext (by simpa using hi))
      · simp
    · show ∑ i' : Fin (p + 1) with i'.val ≤ p, a i' j = w (g j)
      rw [← hc j]; congr 1; ext i; simp; omega
  · intro x hx
    simp only [sumEq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at hx
    rcases hx with ⟨i, j, rfl⟩ | ⟨j, i, rfl⟩
    · show ∑ j' : Fin (q + 1) with j'.val ≤ j.val, a i j' + a i j.succ =
        ∑ j' : Fin (q + 1) with j'.val ≤ j.val + 1, a i j'
      have : (univ.filter fun j' : Fin (q + 1) => j'.val ≤ j.val + 1) =
          insert j.succ (univ.filter fun j' : Fin (q + 1) => j'.val ≤ j.val) := by
        ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.val_succ]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
    · show ∑ i' : Fin (p + 1) with i'.val ≤ i.val, a i' j + a i.succ j =
        ∑ i' : Fin (p + 1) with i'.val ≤ i.val + 1, a i' j
      have : (univ.filter fun i' : Fin (p + 1) => i'.val ≤ i.val + 1) =
          insert i.succ (univ.filter fun i' : Fin (p + 1) => i'.val ≤ i.val) := by
        ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.val_succ]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
  · rcases v with v | ⟨i, j, k⟩
    · exact hw v
    · fin_cases k
      · exact (Finset.single_le_sum (f := fun j' => a i j') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans ((hr i).le.trans (hw _))
      · exact hrow i j
      · exact hcol i j

end SumEq

end FracDenom.Count

namespace FracDenom.Count

/-! ### Lists of variables -/

lemma sum_getD {B K : Type} [AddCommMonoid K] (L : List B) (d : B) (w : B → K) {n : ℕ}
    (h : L.length = n + 1) : ∑ k : Fin (n + 1), w (L.getD k d) = (L.map w).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  refine Fintype.sum_equiv (finCongr h.symm) _ _ fun k => ?_
  have hk : k.val < L.length := by rw [h]; exact k.isLt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

lemma sum_rep {B K : Type} [AddCommMonoid K] {m : ℕ} (n : Fin m → ℕ) (x : Fin m → B)
    (w : B → K) :
    (((List.finRange m).flatMap fun i => List.replicate (n i) (x i)).map w).sum =
      ∑ i, n i • w (x i) := by
  have gen : ∀ L : List (Fin m), ((L.flatMap fun i => List.replicate (n i) (x i)).map w).sum =
      (L.map fun i => n i • w (x i)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih, List.sum_replicate]
  rw [gen, ← List.ofFn_eq_map, List.sum_ofFn]

/-! ### Helpers for the polytope program of `Binary.lean` -/

section Poly

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin m → ℤ) (c : R → ℤ)

/-- The slack bound of row `r`: `∑ |A r i| + |c r|`. -/
def Mr (r : R) : ℕ := ∑ i, (A r i).natAbs + (c r).natAbs

lemma int_toNat_sub (a : ℤ) : (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := by omega

lemma slack_sum (s σ : ℕ) : ∀ M : ℕ, ∑ k : Fin M, min s (σ - k * s) = min σ (M * s) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases le_or_gt σ (M * s) with h | h
    · have : σ - M * s = 0 := by omega
      have e : (M + 1) * s = M * s + s := by ring
      rw [this, e]; omega
    · rw [min_eq_right h.le]
      have e : (M + 1) * s = M * s + s := by ring
      rw [e]; omega

end Poly

end FracDenom.Count
