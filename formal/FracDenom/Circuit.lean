/-
Circuits and their Tseitin 3-CNF, and the Walsh circuit of the paper's subsection
"A compulsory event of mass r^{-r}".

A circuit assigns to every non-input variable a binary gate `g` and two arguments of
smaller rank.  Its Tseitin CNF has, for each gate variable `v` and each pair of argument
values `(α, β)`, the clause `a ≠ α ∨ b ≠ β ∨ v = g α β`; input variables get a tautology.
Satisfying assignments are exactly the assignments obeying every gate equation
(`sat_iff`), and such an assignment is determined by its inputs (`eq_of_eqns`).

The Walsh circuit (`r = 2^h` addresses `Fin h → Bool`) reads a symbol tag (four
priority-encoded bits: `X`, `Y⁺`, `Y⁻`, terminal, else dummy), `h` address bits and one
free bit per row.  A shared prefix tree of `2r - 1` nodes computes both the decoder
`[address = w]` and the parities `w · address` on every prefix `w`; the parity tree
replaces the paper's chain of XOR gates and has the same size.  Each of the `2r` rows
then uses twelve gates, so the circuit has `O(r)` variables (`card_le`).
-/
import FracDenom.Signal

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

/-! ### Circuits -/

/-- A circuit: each non-input variable is a binary gate of two variables of smaller rank. -/
structure Circuit (V : Type) where
  gate : V → Option ((Bool → Bool → Bool) × V × V)
  rank : V → ℕ
  rank_lt : ∀ v g a b, gate v = some (g, a, b) → rank a < rank v ∧ rank b < rank v

namespace Circuit

variable {V : Type} (C : Circuit V)

/-- The Tseitin clauses, indexed by a variable and two argument values. -/
def lit (c : V × Bool × Bool) : Fin 3 → V × Bool :=
  match C.gate c.1 with
  | none => ![(c.1, true), (c.1, false), (c.1, false)]
  | some (g, a, b) => ![(a, !c.2.1), (b, !c.2.2), (c.1, g c.2.1 c.2.2)]

/-- The gate equations. -/
def Eqns (σ : V → Bool) : Prop := ∀ v g a b, C.gate v = some (g, a, b) → σ v = g (σ a) (σ b)

lemma sat_iff (σ : V → Bool) : Signal.Sat3 C.lit σ ↔ C.Eqns σ := by
  constructor
  · intro hs v g a b hv
    obtain ⟨k, hk⟩ := hs (v, σ a, σ b)
    simp only [lit, hv] at hk
    fin_cases k <;> simp_all
  · rintro he ⟨v, α, β⟩
    cases hv : C.gate v with
    | none =>
      by_cases h : σ v = true
      · exact ⟨0, by simp [lit, hv, h]⟩
      · exact ⟨1, by simp [lit, hv]; simpa using h⟩
    | some gab =>
      obtain ⟨g, a, b⟩ := gab
      by_cases ha : σ a = α
      · by_cases hb : σ b = β
        · exact ⟨2, by simp [lit, hv, he v g a b hv, ha, hb]⟩
        · exact ⟨1, by simp only [lit, hv]; cases β <;> simp_all⟩
      · exact ⟨0, by simp only [lit, hv]; cases α <;> simp_all⟩

/-- Gate equations determine every variable from the inputs. -/
lemma eq_of_eqns {σ τ : V → Bool} (hσ : C.Eqns σ) (hτ : C.Eqns τ)
    (hin : ∀ v, C.gate v = none → σ v = τ v) : σ = τ := by
  funext v
  induction hn : C.rank v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases hv : C.gate v with
    | none => exact hin v hv
    | some gab =>
      obtain ⟨g, a, b⟩ := gab
      have hr := C.rank_lt v g a b hv
      rw [hσ v g a b hv, hτ v g a b hv, ih _ (hn ▸ hr.1) a rfl, ih _ (hn ▸ hr.2) b rfl]


/-! ### Reduced Tseitin clauses

When the gate value does not depend on `b` once `a = α`, the two clauses `(α, false)` and
`(α, true)` both say `a ≠ α ∨ v = g α ·`; only the first is kept, with the literal of `a`
repeated in place of `b`.  When it does not depend on `a` once `b = β`, the clause repeats the
literal of `b`.  Input variables get no clause.  So an AND- or OR-type gate costs three clauses,
an XOR gate four, an input none. -/

/-- The kept clauses. -/
def keep (c : V × Bool × Bool) : Prop :=
  match C.gate c.1 with
  | none => False
  | some (g, _, _) => g c.2.1 true = g c.2.1 false → c.2.2 = false

/-- The reduced clause. -/
def lit' (c : V × Bool × Bool) : Fin 3 → V × Bool :=
  match C.gate c.1 with
  | none => ![(c.1, true), (c.1, true), (c.1, true)]
  | some (g, a, b) =>
    if g c.2.1 true = g c.2.1 false then ![(a, !c.2.1), (a, !c.2.1), (c.1, g c.2.1 c.2.2)]
    else if g true c.2.2 = g false c.2.2 then
      ![(b, !c.2.2), (b, !c.2.2), (c.1, g c.2.1 c.2.2)]
    else ![(a, !c.2.1), (b, !c.2.2), (c.1, g c.2.1 c.2.2)]

/-- The reduced clause set. -/
abbrev Cl' := {c : V × Bool × Bool // C.keep c}

noncomputable instance [Fintype V] : Fintype C.Cl' := by classical exact Subtype.fintype _

/-- The reduced Tseitin CNF. -/
def litR (c : C.Cl') : Fin 3 → V × Bool := C.lit' c.1

lemma sat'_iff (σ : V → Bool) : Signal.Sat3 C.litR σ ↔ C.Eqns σ := by
  constructor
  · intro hs v g a b hv
    by_cases hA : g (σ a) true = g (σ a) false
    · have hk : C.keep (v, σ a, false) := by simp [keep, hv]
      obtain ⟨k, hk'⟩ := hs ⟨_, hk⟩
      simp only [litR, lit', hv, ite_eq_left hA] at hk'
      have hb : g (σ a) (σ b) = g (σ a) false := by cases hσb : σ b <;> simp [hA]
      fin_cases k <;> simp at hk'
      simp_all
    · have hk : C.keep (v, σ a, σ b) := by simp [keep, hv, hA]
      obtain ⟨k, hk'⟩ := hs ⟨_, hk⟩
      simp only [litR, lit', hv, ite_eq_right hA] at hk'
      by_cases hB : g true (σ b) = g false (σ b)
      · simp only [ite_eq_left hB] at hk'
        fin_cases k <;> simp at hk'
        simp_all
      · simp only [ite_eq_right hB] at hk'
        fin_cases k <;> simp at hk'
        simp_all
  · rintro he ⟨⟨v, α, β⟩, hk⟩
    cases hv : C.gate v with
    | none => simp [keep, hv] at hk
    | some gab =>
      obtain ⟨g, a, b⟩ := gab
      have hval := he v g a b hv
      by_cases hA : g α true = g α false
      · by_cases ha : σ a = α
        · refine ⟨2, ?_⟩
          simp only [litR, lit', hv, ite_eq_left hA]
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [hval, ha]; cases hσb : σ b <;> cases β <;> simp [hA]
        · refine ⟨0, ?_⟩
          simp only [litR, lit', hv, ite_eq_left hA]
          cases α <;> simp_all
      · by_cases hB : g true β = g false β
        · by_cases hb : σ b = β
          · refine ⟨2, ?_⟩
            simp only [litR, lit', hv, ite_eq_right hA, ite_eq_left hB]
            simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [hval, hb]; cases hσa : σ a <;> cases α <;> simp [hB]
          · refine ⟨0, ?_⟩
            simp only [litR, lit', hv, ite_eq_right hA, ite_eq_left hB]
            cases β <;> simp_all
        · by_cases ha : σ a = α
          · by_cases hb : σ b = β
            · refine ⟨2, ?_⟩
              simp only [litR, lit', hv, ite_eq_right hA, ite_eq_right hB]
              simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              rw [hval, ha, hb]
            · refine ⟨1, ?_⟩
              simp only [litR, lit', hv, ite_eq_right hA, ite_eq_right hB]
              cases β <;> simp_all
          · refine ⟨0, ?_⟩
            simp only [litR, lit', hv, ite_eq_right hA, ite_eq_right hB]
            cases α <;> simp_all

lemma sat'_iff_sat (σ : V → Bool) : Signal.Sat3 C.litR σ ↔ Signal.Sat3 C.lit σ :=
  (C.sat'_iff σ).trans (C.sat_iff σ).symm

/-- Number of kept clauses of a variable. -/
noncomputable def kc (v : V) : ℕ := by
  classical exact (univ.filter fun p : Bool × Bool => C.keep (v, p)).card

lemma card_Cl' [Fintype V] : Fintype.card C.Cl' = ∑ v, C.kc v := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [kc, Finset.card_filter]

lemma kc_le_four (v : V) : C.kc v ≤ 4 := by
  classical
  unfold kc
  convert Finset.card_filter_le _ _
  simp

lemma card_Cl'_le_four [Fintype V] : Fintype.card C.Cl' ≤ 4 * Fintype.card V := by
  rw [card_Cl']
  calc ∑ v, C.kc v ≤ ∑ _v : V, 4 := Finset.sum_le_sum fun v _ => C.kc_le_four v
    _ = 4 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

lemma kc_input {v : V} (hv : C.gate v = none) : C.kc v = 0 := by
  classical
  unfold kc
  convert Finset.card_empty
  ext p; simp [keep, hv]

lemma kc_le_three {v : V} {g a b} (hv : C.gate v = some (g, a, b)) (α : Bool)
    (hα : g α true = g α false) : C.kc v ≤ 3 := by
  classical
  unfold kc
  have hsub : (univ.filter fun p : Bool × Bool => C.keep (v, p)) ⊆ univ.erase (α, true) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    simp [keep, hv, hα] at hp
  convert Finset.card_le_card hsub
  simp

/-! ### Splitting off the two-literal clauses

A kept clause whose first two literals coincide is a two-literal clause; it is realized by the
cheaper two-vertex gadget of `Signal`.  The *full* clauses are those of an `(α, β)` at which the
gate depends on both inputs. -/

/-- Full (genuinely three-literal) clauses. -/
def full (c : V × Bool × Bool) : Prop :=
  match C.gate c.1 with
  | none => False
  | some (g, _, _) => g c.2.1 true ≠ g c.2.1 false ∧ g true c.2.2 ≠ g false c.2.2

/-- Three-literal clauses. -/
abbrev Cl3 := {c : C.Cl' // C.full c.1}

/-- Two-literal clauses. -/
abbrev Cl2 := {c : C.Cl' // ¬ C.full c.1}

noncomputable instance [Fintype V] : Fintype C.Cl3 := by classical exact Subtype.fintype _
noncomputable instance [Fintype V] : Fintype C.Cl2 := by classical exact Subtype.fintype _
instance [DecidableEq V] : DecidableEq C.Cl3 := Subtype.instDecidableEq
instance [DecidableEq V] : DecidableEq C.Cl2 := Subtype.instDecidableEq

/-- Literals of the three-literal clauses. -/
def lit3 (c : C.Cl3) : Fin 3 → V × Bool := C.lit' c.1.1

/-- Literals of the two-literal clauses. -/
def lit2 (c : C.Cl2) : Fin 2 → V × Bool := ![C.lit' c.1.1 0, C.lit' c.1.1 2]

lemma lit'_01 {c : V × Bool × Bool} (hc : ¬ C.full c) : C.lit' c 0 = C.lit' c 1 := by
  unfold lit'
  unfold full at hc
  cases hv : C.gate c.1 with
  | none => simp
  | some gab =>
    obtain ⟨g, a, b⟩ := gab
    simp only [hv] at hc ⊢
    split_ifs with hA hB
    · rfl
    · rfl
    · exact absurd ⟨hA, hB⟩ hc

lemma sat2_iff (σ : V → Bool) :
    Signal.Sat C.lit3 C.lit2 σ ↔ Signal.Sat3 C.litR σ := by
  constructor
  · rintro ⟨h3, h2⟩ c
    by_cases hf : C.full c.1
    · exact h3 ⟨c, hf⟩
    · obtain ⟨k, hk⟩ := h2 ⟨c, hf⟩
      fin_cases k
      · exact ⟨0, hk⟩
      · exact ⟨2, hk⟩
  · intro hs
    refine ⟨fun c => hs c.1, fun c => ?_⟩
    obtain ⟨k, hk⟩ := hs c.1
    have h01 := C.lit'_01 c.2
    fin_cases k
    · exact ⟨0, hk⟩
    · exact ⟨0, by simp only [lit2, Matrix.cons_val_zero]; rw [h01]; exact hk⟩
    · exact ⟨1, hk⟩

lemma sat2_iff_eqns (σ : V → Bool) : Signal.Sat C.lit3 C.lit2 σ ↔ C.Eqns σ :=
  (C.sat2_iff σ).trans (C.sat'_iff σ)

/-- Number of kept three-literal clauses of a variable. -/
noncomputable def k3 (v : V) : ℕ := by
  classical exact (univ.filter fun p : Bool × Bool => C.keep (v, p) ∧ C.full (v, p)).card

/-- Number of kept two-literal clauses of a variable. -/
noncomputable def k2 (v : V) : ℕ := by
  classical exact (univ.filter fun p : Bool × Bool => C.keep (v, p) ∧ ¬ C.full (v, p)).card

lemma card_Cl3 [Fintype V] : Fintype.card C.Cl3 = ∑ v, C.k3 v := by
  classical
  rw [Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun c => C.keep c) (fun c => C.full c)),
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [k3, Finset.card_filter]

lemma card_Cl2 [Fintype V] : Fintype.card C.Cl2 = ∑ v, C.k2 v := by
  classical
  rw [Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun c => C.keep c) (fun c => ¬ C.full c)),
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [k2, Finset.card_filter]

lemma k32_le (v : V) : C.k3 v + C.k2 v ≤ 4 := by
  classical
  unfold k3 k2
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h h' => h'.2 h.2)]
  exact (Finset.card_le_univ _).trans (by simp)

lemma k32_input {v : V} (hv : C.gate v = none) : C.k3 v = 0 ∧ C.k2 v = 0 := by
  classical
  unfold k3 k2
  simp [keep, hv]

/-- An AND/OR-type gate has one three-literal and two two-literal clauses. -/
lemma k32_and {v : V} {g a b} (hv : C.gate v = some (g, a, b)) (α : Bool)
    (hα : g α true = g α false) : C.k3 v ≤ 1 ∧ C.k3 v + C.k2 v ≤ 3 := by
  classical
  unfold k3 k2
  simp only [keep, full, hv]
  revert hα
  generalize g = g'
  revert g' α
  decide

/-- Weighted clause cost of a variable (`a` per three-literal, `b` per two-literal clause). -/
noncomputable def wc (a b : ℕ) (v : V) : ℕ := a * C.k3 v + b * C.k2 v

lemma sum_wc [Fintype V] (a b : ℕ) :
    a * Fintype.card C.Cl3 + b * Fintype.card C.Cl2 = ∑ v, C.wc a b v := by
  rw [card_Cl3, card_Cl2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

lemma wc_le {a b : ℕ} (hab : b ≤ a) (v : V) : C.wc a b v ≤ 4 * a := by
  unfold wc
  have := C.k32_le v
  nlinarith

lemma wc_input (a b : ℕ) {v : V} (hv : C.gate v = none) : C.wc a b v = 0 := by
  unfold wc; rw [(C.k32_input hv).1, (C.k32_input hv).2]; simp

lemma wc_le_and {a b : ℕ} (hab : b ≤ a) {v : V} {g x y} (hv : C.gate v = some (g, x, y))
    (α : Bool) (hα : g α true = g α false) : C.wc a b v ≤ a + 2 * b := by
  unfold wc
  obtain ⟨h1, h2⟩ := C.k32_and hv α hα
  nlinarith

lemma sum_wc_le [Fintype V] {a b : ℕ} (hab : b ≤ a) :
    a * Fintype.card C.Cl3 + b * Fintype.card C.Cl2 ≤ 4 * a * Fintype.card V := by
  rw [sum_wc]
  calc ∑ v, C.wc a b v ≤ ∑ _v : V, 4 * a := Finset.sum_le_sum fun v _ => C.wc_le hab v
    _ = 4 * a * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end Circuit

/-! ### The Walsh circuit -/

namespace WalshCircuit

variable (h : ℕ)

/-- Addresses. -/
abbrev A := Fin h → Bool

/-- Prefixes of addresses: the nodes of the prefix tree. -/
abbrev Pre := Σ ℓ : Fin (h + 1), (Fin ℓ → Bool)

/-- The full address as a leaf of the prefix tree. -/
def leaf (i : A h) : Pre h := ⟨Fin.last h, i⟩

/-- Variables of the Walsh circuit. -/
inductive WV
  | tag (k : Fin 4)
  | bit (k : Fin h)
  | free (b : Bool) (i : A h)
  | sym (k : Fin 5)
  | dec (w : Pre h)
  | par (w : Pre h)
  | row1 (i : A h) (k : Fin 10)
  | row2 (i : A h) (k : Fin 12)
  | zbit (k : Fin 2)
  | zfree (k : Fin 2)
  | row3 (k : Fin 2) (g : Fin 6)
  | obs
  deriving DecidableEq

variable {h}

/-- Encoding into a sum type, for finiteness and counting. -/
def toSum : WV h → Fin 4 ⊕ Fin h ⊕ (Bool × A h) ⊕ Fin 5 ⊕ Pre h ⊕ Pre h ⊕ (A h × Fin 10) ⊕
    (A h × Fin 12) ⊕ Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 6) ⊕ Unit
  | .tag k => Sum.inl k
  | .bit k => Sum.inr (Sum.inl k)
  | .free b i => Sum.inr (Sum.inr (Sum.inl (b, i)))
  | .sym k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
  | .dec w => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))
  | .par w => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl w)))))
  | .row1 i k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))))
  | .row2 i k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))))))
  | .zbit k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl k))))))))
  | .zfree k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inl k)))))))))
  | .row3 k g => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl (k, g)))))))))))
  | .obs => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr ()))))))))))

lemma toSum_injective : Function.Injective (toSum (h := h)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [toSum]

noncomputable instance : Fintype (WV h) := Fintype.ofInjective _ toSum_injective

lemma sum_two_pow (n : ℕ) : ∑ ℓ ∈ range n, 2 ^ ℓ + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma card_pre : Fintype.card (Pre h) + 1 = 2 * 2 ^ h := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => 2 ^ ℓ) (h + 1), sum_two_pow, pow_succ]; ring

/-- The Walsh circuit has at most `60 r` variables. -/
lemma card_le : Fintype.card (WV h) ≤ 60 * 2 ^ h := by
  have h1 := Fintype.card_le_of_injective _ (toSum_injective (h := h))
  have h2 := card_pre (h := h)
  have h3 : h < 2 ^ h := Nat.lt_two_pow_self
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_unit] at h1
  have h4 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

/-- The Walsh circuit has at most `29 r + 23` variables (exactly `28 r + h + 24`). -/
lemma card_le' : Fintype.card (WV h) ≤ 29 * 2 ^ h + 23 := by
  have h1 := Fintype.card_le_of_injective _ (toSum_injective (h := h))
  have h2 := card_pre (h := h)
  have h3 : h < 2 ^ h := Nat.lt_two_pow_self
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_unit] at h1
  omega


/-- An enumeration of the addresses, defining the chain `x_0, x_1, …`. -/
noncomputable def enum : Fin (2 ^ h) ≃ A h :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The first address of the chain. -/
noncomputable def a0 : A h := enum ⟨0, Nat.two_pow_pos h⟩

/-- The successor along the chain (`none` after the last address). -/
noncomputable def nxt (i : A h) : Option (A h) :=
  if hk : (enum.symm i).val + 1 < 2 ^ h then some (enum ⟨_, hk⟩) else none

/-- The row gates of `y = W x` at address `i`. -/
def row1Gate (i : A h) : Fin 10 → (Bool → Bool → Bool) × WV h × WV h :=
  ![(fun x y => x && y, .sym 0, .dec (leaf h i)),
    (fun x y => x && y, .tag 0, .par (leaf h i)),
    (fun x y => x || y, .row1 i 0, .row1 i 1),
    (fun x y => x && y, .sym 2, .dec (leaf h i)),
    (fun x y => x && !y, .tag 0, .par (leaf h i)),
    (fun x y => x || y, .row1 i 3, .row1 i 4),
    (fun x y => !x && !y, .row1 i 2, .row1 i 5),
    (fun x y => x && y, .row1 i 6, .free false i),
    (fun x y => x || y, .row1 i 2, .row1 i 7),
    (fun x y => x || y, .row1 i 5, .row1 i 7)]

/-- The gate reading the right-hand side `x_{next}` (or the terminal symbol). -/
noncomputable def nGate (i : A h) : (Bool → Bool → Bool) × WV h × WV h :=
  match nxt i with
  | some i' => (fun x y => x && y, .tag 0, .dec (leaf h i'))
  | none => (fun x _ => x, .row3 1 0, .row3 1 0)

/-- The two halving rows: row `0` splits the symbol `S` (tag `t₃`) by the bit `z₀` into
`S₁, S₀`, row `1` splits `S₁` by `z₁` into `S₁₁, S₁₀`; each with the quota-pair outputs. -/
def row3Gate (k : Fin 2) : Fin 6 → (Bool → Bool → Bool) × WV h × WV h :=
  let src : WV h := if k = 0 then .sym 4 else .row3 0 0
  ![(fun x y => x && y, src, .zbit k),
    (fun x y => x && !y, src, .zbit k),
    (fun x y => !x && !y, .row3 k 0, .row3 k 1),
    (fun x y => x && y, .row3 k 2, .zfree k),
    (fun x y => x || y, .row3 k 0, .row3 k 3),
    (fun x y => x || y, .row3 k 1, .row3 k 3)]

/-- The row gates of `W y = x ∘ next` at address `i`. -/
noncomputable def row2Gate (i : A h) : Fin 12 → (Bool → Bool → Bool) × WV h × WV h :=
  ![(fun x y => x && !y, .sym 0, .par (leaf h i)),
    (fun x y => x && y, .sym 2, .par (leaf h i)),
    (fun x y => x || y, .row2 i 0, .row2 i 1),
    (fun x y => x && y, .sym 0, .par (leaf h i)),
    (fun x y => x && !y, .sym 2, .par (leaf h i)),
    (fun x y => x || y, .row2 i 3, .row2 i 4),
    nGate i,
    (fun x y => x || y, .row2 i 5, .row2 i 6),
    (fun x y => !x && !y, .row2 i 2, .row2 i 7),
    (fun x y => x && y, .row2 i 8, .free true i),
    (fun x y => x || y, .row2 i 2, .row2 i 9),
    (fun x y => x || y, .row2 i 7, .row2 i 9)]

/-- The symbol gates: `Y⁺, ¬X∧¬t₁, Y⁻, ¬X∧¬t₁∧¬t₂, terminal` (priority encoding). -/
def symGate : Fin 5 → (Bool → Bool → Bool) × WV h × WV h :=
  ![(fun x y => !x && y, .tag 0, .tag 1),
    (fun x y => !x && !y, .tag 0, .tag 1),
    (fun x y => x && y, .sym 1, .tag 2),
    (fun x y => x && !y, .sym 1, .tag 2),
    (fun x y => x && y, .sym 3, .tag 3)]

/-- Gates. -/
noncomputable def gate : WV h → Option ((Bool → Bool → Bool) × WV h × WV h)
  | .tag _ => none
  | .bit _ => none
  | .free _ _ => none
  | .sym k => some (symGate k)
  | .dec ⟨⟨0, _⟩, _⟩ => some (fun _ _ => true, .tag 0, .tag 0)
  | .dec ⟨⟨m + 1, hm⟩, w⟩ =>
      some (fun x y => x && (y == w (Fin.last m)), .dec ⟨⟨m, by omega⟩, Fin.init w⟩,
        .bit ⟨m, by omega⟩)
  | .par ⟨⟨0, _⟩, _⟩ => some (fun _ _ => false, .tag 0, .tag 0)
  | .par ⟨⟨m + 1, hm⟩, w⟩ =>
      some (fun x y => xor x (w (Fin.last m) && y), .par ⟨⟨m, by omega⟩, Fin.init w⟩,
        .bit ⟨m, by omega⟩)
  | .row1 i k => some (row1Gate i k)
  | .row2 i k => some (row2Gate i k)
  | .zbit _ => none
  | .zfree _ => none
  | .row3 k g => some (row3Gate k g)
  | .obs => some (fun x y => x && y, .tag 0, .dec (leaf h a0))

/-- Ranks. -/
def rank : WV h → ℕ
  | .tag _ => 0
  | .bit _ => 0
  | .free _ _ => 0
  | .sym k => (![1, 1, 2, 2, 3] : Fin 5 → ℕ) k
  | .dec w => w.1.val + 1
  | .par w => w.1.val + 1
  | .row1 _ k => h + 5 + k.val
  | .row2 _ k => h + 11 + k.val
  | .zbit _ => 0
  | .zfree _ => 0
  | .row3 k g => 4 + 6 * k.val + g.val
  | .obs => h + 5

/-- **The Walsh circuit.** -/
noncomputable def circuit : Circuit (WV h) where
  gate := gate
  rank := rank
  rank_lt := by
    intro v g a b hv
    cases v with
    | tag _ => simp [gate] at hv
    | bit _ => simp [gate] at hv
    | free _ _ => simp [gate] at hv
    | sym k =>
      simp only [gate, Option.some.injEq] at hv
      fin_cases k <;> simp only [symGate] at hv <;> simp at hv <;>
        obtain ⟨-, rfl, rfl⟩ := hv <;> simp [rank]
    | dec w =>
      obtain ⟨⟨_ | m, hm⟩, w⟩ := w
      · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨-, rfl, rfl⟩ := hv; simp [rank]
      · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨-, rfl, rfl⟩ := hv; simp [rank]
    | par w =>
      obtain ⟨⟨_ | m, hm⟩, w⟩ := w
      · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨-, rfl, rfl⟩ := hv; simp [rank]
      · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨-, rfl, rfl⟩ := hv; simp [rank]
    | row1 i k =>
      simp only [gate, Option.some.injEq] at hv
      fin_cases k <;> simp only [row1Gate] at hv <;> simp at hv <;>
        obtain ⟨-, rfl, rfl⟩ := hv <;> simp [rank, leaf]
    | row2 i k =>
      simp only [gate, Option.some.injEq] at hv
      fin_cases k
      all_goals simp only [row2Gate] at hv
      all_goals first
        | (simp at hv; obtain ⟨-, rfl, rfl⟩ := hv; simp [rank, leaf])
        | (simp only [nGate] at hv
           split at hv <;> simp at hv <;> obtain ⟨-, rfl, rfl⟩ := hv <;> simp [rank, leaf])
    | zbit _ => simp [gate] at hv
    | zfree _ => simp [gate] at hv
    | row3 k g =>
      simp only [gate, Option.some.injEq] at hv
      fin_cases k <;> fin_cases g <;> simp [row3Gate] at hv <;>
        obtain ⟨-, rfl, rfl⟩ := hv <;> simp [rank]
    | obs =>
      simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨-, rfl, rfl⟩ := hv; simp [rank, leaf]

/-! ### Closed-form values -/

variable (σ : WV h → Bool)

/-- Symbol `X`. -/
def tX : Bool := σ (.tag 0)
/-- Symbol `Y⁺`. -/
def tYp : Bool := !σ (.tag 0) && σ (.tag 1)
/-- Neither `X` nor `Y⁺`. -/
def tN12 : Bool := !σ (.tag 0) && !σ (.tag 1)
/-- Symbol `Y⁻`. -/
def tYm : Bool := tN12 σ && σ (.tag 2)
/-- Neither `X`, `Y⁺` nor `Y⁻`. -/
def tN123 : Bool := tN12 σ && !σ (.tag 2)
/-- The terminal symbol. -/
def tTerm : Bool := tN123 σ && σ (.tag 3)

/-- The address read by the circuit. -/
def adr : A h := fun k => σ (.bit k)

/-- Number of common ones of a prefix and an address. -/
def cnt (w : Pre h) (a : A h) : ℕ :=
  ∑ k : Fin w.1, if w.2 k && a (Fin.castLE (by omega) k) then 1 else 0

/-- Decoder value at a prefix. -/
def decV (w : Pre h) : Bool := decide (∀ k : Fin w.1, adr σ (Fin.castLE (by omega) k) = w.2 k)

/-- Parity value at a prefix. -/
def parV (w : Pre h) : Bool := (cnt w (adr σ)).bodd

/-- `[address = i]`. -/
def D (i : A h) : Bool := decV σ (leaf h i)

/-- The parity `i · address`. -/
def Q (i : A h) : Bool := parV σ (leaf h i)

/-- Row values of `y = W x`. -/
def row1V (i : A h) : Fin 10 → Bool :=
  ![tYp σ && D σ i, tX σ && Q σ i, (tYp σ && D σ i) || (tX σ && Q σ i),
    tYm σ && D σ i, tX σ && !Q σ i, (tYm σ && D σ i) || (tX σ && !Q σ i),
    !((tYp σ && D σ i) || (tX σ && Q σ i)) && !((tYm σ && D σ i) || (tX σ && !Q σ i)),
    (!((tYp σ && D σ i) || (tX σ && Q σ i)) && !((tYm σ && D σ i) || (tX σ && !Q σ i))) &&
      σ (.free false i),
    ((tYp σ && D σ i) || (tX σ && Q σ i)) ||
      ((!((tYp σ && D σ i) || (tX σ && Q σ i)) && !((tYm σ && D σ i) || (tX σ && !Q σ i))) &&
        σ (.free false i)),
    ((tYm σ && D σ i) || (tX σ && !Q σ i)) ||
      ((!((tYp σ && D σ i) || (tX σ && Q σ i)) && !((tYm σ && D σ i) || (tX σ && !Q σ i))) &&
        σ (.free false i))]

/-- The source of halving row `k`: `S` for `k = 0`, `S₁ = S ∧ z₀` for `k = 1`. -/
def tSrc (k : Fin 2) : Bool := if k = 0 then tTerm σ else tTerm σ && σ (.zbit 0)

/-- Values of the halving rows. -/
def row3V (k : Fin 2) : Fin 6 → Bool :=
  let pos := tSrc σ k && σ (.zbit k)
  let neg := tSrc σ k && !σ (.zbit k)
  let nt := !pos && !neg
  ![pos, neg, nt, nt && σ (.zfree k), pos || (nt && σ (.zfree k)), neg || (nt && σ (.zfree k))]

/-- The terminal symbol `S₁₁ = S ∧ z₀ ∧ z₁`. -/
def tFin : Bool := (tTerm σ && σ (.zbit 0)) && σ (.zbit 1)

/-- The right-hand side symbol of row `i` of `W y = x ∘ next`. -/
noncomputable def NV (i : A h) : Bool :=
  match nxt i with
  | some i' => tX σ && D σ i'
  | none => tFin σ

/-- Row values of `W y = x ∘ next`. -/
noncomputable def row2V (i : A h) : Fin 12 → Bool :=
  let pos := (tYp σ && !Q σ i) || (tYm σ && Q σ i)
  let neg := ((tYp σ && Q σ i) || (tYm σ && !Q σ i)) || NV σ i
  let nt := !pos && !neg
  ![tYp σ && !Q σ i, tYm σ && Q σ i, pos, tYp σ && Q σ i, tYm σ && !Q σ i,
    (tYp σ && Q σ i) || (tYm σ && !Q σ i), NV σ i, neg, nt, nt && σ (.free true i),
    pos || (nt && σ (.free true i)), neg || (nt && σ (.free true i))]

/-- The intended value of every variable, as a function of the inputs of `σ`. -/
noncomputable def val : WV h → Bool
  | .tag k => σ (.tag k)
  | .bit k => σ (.bit k)
  | .free b i => σ (.free b i)
  | .sym k => ![tYp σ, tN12 σ, tYm σ, tN123 σ, tTerm σ] k
  | .dec w => decV σ w
  | .par w => parV σ w
  | .row1 i k => row1V σ i k
  | .row2 i k => row2V σ i k
  | .zbit k => σ (.zbit k)
  | .zfree k => σ (.zfree k)
  | .row3 k g => row3V σ k g
  | .obs => tX σ && D σ a0

lemma castLE_castSucc {m n : ℕ} (hm : m + 1 ≤ n) (k : Fin m) :
    Fin.castLE hm (Fin.castSucc k) = Fin.castLE (by omega) k := Fin.ext rfl

lemma castLE_last {m n : ℕ} (hm : m + 1 ≤ n) :
    Fin.castLE hm (Fin.last m) = ⟨m, by omega⟩ := Fin.ext rfl

/-- The intended values obey the gate equations. -/
lemma val_eqns : circuit.Eqns (val σ) := by
  intro v g a b hv
  change gate v = _ at hv
  cases v with
  | tag _ => simp [gate] at hv
  | bit _ => simp [gate] at hv
  | free _ _ => simp [gate] at hv
  | sym k =>
    simp only [gate, Option.some.injEq] at hv
    fin_cases k <;> simp only [symGate] at hv <;> simp at hv <;>
      obtain ⟨rfl, rfl, rfl⟩ := hv <;> rfl
  | dec w =>
    obtain ⟨⟨_ | m, hm⟩, w⟩ := w
    · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      simp [val, decV]
    · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      simp only [val, decV, adr]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro H
        have H := of_decide_eq_true H
        refine ⟨decide_eq_true fun k => ?_, ?_⟩
        · have := H (Fin.castSucc k); rw [castLE_castSucc] at this; exact this
        · have := H (Fin.last m); rw [castLE_last] at this; exact this
      · rintro ⟨H1, H2⟩
        have H1 := of_decide_eq_true H1
        apply decide_eq_true
        intro k
        induction k using Fin.lastCases with
        | last => rw [castLE_last]; exact H2
        | cast k => rw [castLE_castSucc]; exact H1 k
  | par w =>
    obtain ⟨⟨_ | m, hm⟩, w⟩ := w
    · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      simp [val, parV, cnt]
    · simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      simp only [val, parV, cnt]
      rw [Fin.sum_univ_castSucc, Nat.bodd_add]
      simp only [castLE_castSucc, Fin.init]
      congr 1
      simp only [adr, castLE_last]
      cases w (Fin.last m) <;> cases σ (WV.bit ⟨m, by omega⟩) <;> rfl
  | row1 i k =>
    simp only [gate, Option.some.injEq] at hv
    fin_cases k <;> simp only [row1Gate] at hv <;> simp at hv <;>
      obtain ⟨rfl, rfl, rfl⟩ := hv <;> rfl
  | row2 i k =>
    simp only [gate, Option.some.injEq] at hv
    fin_cases k
    all_goals simp only [row2Gate] at hv
    all_goals first
      | (simp at hv; obtain ⟨rfl, rfl, rfl⟩ := hv; rfl)
      | (simp only [nGate] at hv
         simp only [val, row2V]
         split at hv
         · rename_i i' hi
           simp at hv; obtain ⟨rfl, rfl, rfl⟩ := hv
           simp [NV, hi, D, tX]
         · rename_i hi
           simp at hv; obtain ⟨rfl, rfl, rfl⟩ := hv
           simp [NV, hi, tFin, row3V, tSrc])
  | zbit _ => simp [gate] at hv
  | zfree _ => simp [gate] at hv
  | row3 k g =>
    simp only [gate, Option.some.injEq] at hv
    fin_cases k <;> fin_cases g <;> simp [row3Gate] at hv <;>
      obtain ⟨rfl, rfl, rfl⟩ := hv <;> simp [val, row3V, tSrc]
  | obs =>
    simp only [gate, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv; rfl

/-- **Soundness of the circuit.**  A satisfying assignment of the Tseitin CNF equals the
intended values of its own inputs. -/
lemma eq_val {σ : WV h → Bool} (hσ : Signal.Sat3 circuit.lit σ) : σ = val σ := by
  apply circuit.eq_of_eqns ((circuit.sat_iff σ).1 hσ) (val_eqns σ)
  intro v hv
  change gate v = none at hv
  cases v with
  | tag k => rfl
  | bit k => rfl
  | free b i => rfl
  | sym k => simp [gate] at hv
  | dec w => obtain ⟨⟨_ | m, hm⟩, w⟩ := w <;> simp [gate] at hv
  | par w => obtain ⟨⟨_ | m, hm⟩, w⟩ := w <;> simp [gate] at hv
  | row1 i k => simp [gate] at hv
  | row2 i k => simp [gate] at hv
  | zbit k => rfl
  | zfree k => rfl
  | row3 k g => simp [gate] at hv
  | obs => simp [gate] at hv

/-- **Completeness of the circuit.** -/
lemma sat_val : Signal.Sat3 circuit.lit (val σ) := (circuit.sat_iff _).2 (val_eqns σ)

/-! ### The reduced clause count -/

/-- Clause budget per summand of `toSum`: inputs none, AND/OR-type gates three, others four. -/
def bnd' : Fin 4 ⊕ Fin h ⊕ (Bool × A h) ⊕ Fin 5 ⊕ Pre h ⊕ Pre h ⊕ (A h × Fin 10) ⊕
    (A h × Fin 12) ⊕ Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 6) ⊕ Unit → ℕ :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) <|
  Sum.elim (fun _ => 4) <| Sum.elim (fun _ => 3) <| Sum.elim (fun _ => 4) <|
  Sum.elim (fun _ => 3) <| Sum.elim (fun _ => 3) <| Sum.elim (fun _ => 0) <|
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 4) (fun _ => 4)

lemma kc_le3 {v : WV h} (hv : ∃ g a b, circuit.gate v = some (g, a, b) ∧
    ∃ α, g α true = g α false) : circuit.kc v ≤ 3 := by
  obtain ⟨g, a, b, hv, α, hα⟩ := hv
  exact circuit.kc_le_three hv α hα

lemma kc_le_bnd (v : WV h) : circuit.kc v ≤ bnd' (toSum v) := by
  cases v with
  | tag _ => exact (circuit.kc_input rfl).le
  | bit _ => exact (circuit.kc_input rfl).le
  | free _ _ => exact (circuit.kc_input rfl).le
  | zbit _ => exact (circuit.kc_input rfl).le
  | zfree _ => exact (circuit.kc_input rfl).le
  | sym _ => exact circuit.kc_le_four _
  | par _ => exact circuit.kc_le_four _
  | row3 _ _ => exact circuit.kc_le_four _
  | obs => exact circuit.kc_le_four _
  | dec w =>
    obtain ⟨⟨_ | m, hm⟩, w⟩ := w
    · exact kc_le3 ⟨_, _, _, rfl, false, rfl⟩
    · exact kc_le3 ⟨_, _, _, rfl, false, rfl⟩
  | row1 i k =>
    show _ ≤ 3
    fin_cases k <;> first
      | exact kc_le3 ⟨_, _, _, rfl, false, rfl⟩
      | exact kc_le3 ⟨_, _, _, rfl, true, rfl⟩
  | row2 i k =>
    show _ ≤ 3
    fin_cases k
    case «6» =>
      refine kc_le3 ⟨(nGate i).1, (nGate i).2.1, (nGate i).2.2, rfl, false, ?_⟩
      unfold nGate; cases nxt i <;> rfl
    all_goals first
      | exact kc_le3 ⟨_, _, _, rfl, false, rfl⟩
      | exact kc_le3 ⟨_, _, _, rfl, true, rfl⟩

/-- The reduced Tseitin CNF of the Walsh circuit has at most `80 r + 65` clauses. -/
lemma card_Cl'_le : Fintype.card (circuit (h := h)).Cl' ≤ 80 * 2 ^ h + 65 := by
  rw [Circuit.card_Cl']
  have e1 : ∑ v : WV h, circuit.kc v ≤ ∑ v : WV h, bnd' (toSum v) :=
    Finset.sum_le_sum fun v _ => kc_le_bnd v
  have e2 : ∑ v : WV h, bnd' (toSum v) ≤ ∑ s, bnd' (h := h) s := by
    have := Finset.sum_map univ ⟨toSum, toSum_injective⟩ (bnd' (h := h))
    simp only [Function.Embedding.coeFn_mk] at this
    rw [← this]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have e3 : ∑ s, bnd' (h := h) s = 4 * 5 + 7 * Fintype.card (Pre h) + 22 * 3 * 2 ^ h +
      4 * 12 + 4 := by
    simp only [bnd', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_unit]
    ring
  have h2 := card_pre (h := h)
  omega

/-! ### The split clause count -/

/-- Weighted budget per summand of `toSum`: inputs none, AND/OR-type gates `a + 2 b`, XOR-type
(parity) gates `4 a`. -/
def bndW (a b : ℕ) : Fin 4 ⊕ Fin h ⊕ (Bool × A h) ⊕ Fin 5 ⊕ Pre h ⊕ Pre h ⊕ (A h × Fin 10) ⊕
    (A h × Fin 12) ⊕ Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 6) ⊕ Unit → ℕ :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) <|
  Sum.elim (fun _ => a + 2 * b) <| Sum.elim (fun _ => a + 2 * b) <| Sum.elim (fun _ => 4 * a) <|
  Sum.elim (fun _ => a + 2 * b) <| Sum.elim (fun _ => a + 2 * b) <| Sum.elim (fun _ => 0) <|
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => a + 2 * b) (fun _ => a + 2 * b)

lemma wc_and {a b : ℕ} (hab : b ≤ a) {v : WV h} (hv : ∃ g x y, circuit.gate v = some (g, x, y) ∧
    ∃ α, g α true = g α false) : circuit.wc a b v ≤ a + 2 * b := by
  obtain ⟨g, x, y, hv, α, hα⟩ := hv
  exact circuit.wc_le_and hab hv α hα

lemma wc_le_bndW {a b : ℕ} (hab : b ≤ a) (v : WV h) : circuit.wc a b v ≤ bndW a b (toSum v) := by
  cases v with
  | tag _ => exact (circuit.wc_input a b rfl).le
  | bit _ => exact (circuit.wc_input a b rfl).le
  | free _ _ => exact (circuit.wc_input a b rfl).le
  | zbit _ => exact (circuit.wc_input a b rfl).le
  | zfree _ => exact (circuit.wc_input a b rfl).le
  | par _ => exact circuit.wc_le hab _
  | obs => exact wc_and hab ⟨_, _, _, rfl, false, rfl⟩
  | sym k =>
    show _ ≤ a + 2 * b
    fin_cases k <;> first
      | exact wc_and hab ⟨_, _, _, rfl, false, rfl⟩
      | exact wc_and hab ⟨_, _, _, rfl, true, rfl⟩
  | row3 k g =>
    show _ ≤ a + 2 * b
    fin_cases k <;> fin_cases g <;> first
      | exact wc_and hab ⟨_, _, _, rfl, false, rfl⟩
      | exact wc_and hab ⟨_, _, _, rfl, true, rfl⟩
  | dec w =>
    obtain ⟨⟨_ | m, hm⟩, w⟩ := w
    · exact wc_and hab ⟨_, _, _, rfl, false, rfl⟩
    · exact wc_and hab ⟨_, _, _, rfl, false, rfl⟩
  | row1 i k =>
    show _ ≤ a + 2 * b
    fin_cases k <;> first
      | exact wc_and hab ⟨_, _, _, rfl, false, rfl⟩
      | exact wc_and hab ⟨_, _, _, rfl, true, rfl⟩
  | row2 i k =>
    show _ ≤ a + 2 * b
    fin_cases k
    case «6» =>
      refine wc_and hab ⟨(nGate i).1, (nGate i).2.1, (nGate i).2.2, rfl, false, ?_⟩
      unfold nGate; cases nxt i <;> rfl
    all_goals first
      | exact wc_and hab ⟨_, _, _, rfl, false, rfl⟩
      | exact wc_and hab ⟨_, _, _, rfl, true, rfl⟩

lemma sum_wc_walsh {a b : ℕ} (hab : b ≤ a) :
    a * Fintype.card (circuit (h := h)).Cl3 + b * Fintype.card (circuit (h := h)).Cl2 ≤
      (a + 2 * b) * (22 * 2 ^ h + 18) + (a + 2 * b + 4 * a) * Fintype.card (Pre h) := by
  rw [Circuit.sum_wc]
  have e1 : ∑ v : WV h, circuit.wc a b v ≤ ∑ v : WV h, bndW a b (toSum v) :=
    Finset.sum_le_sum fun v _ => wc_le_bndW hab v
  have e2 : ∑ v : WV h, bndW a b (toSum v) ≤ ∑ s, bndW (h := h) a b s := by
    have := Finset.sum_map univ ⟨toSum, toSum_injective⟩ (bndW (h := h) a b)
    simp only [Function.Embedding.coeFn_mk] at this
    rw [← this]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have e3 : ∑ s, bndW (h := h) a b s = (a + 2 * b) * (22 * 2 ^ h + 18) +
      (a + 2 * b + 4 * a) * Fintype.card (Pre h) := by
    simp only [bndW, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_unit]
    ring
  omega

/-- Table cost of the split clauses before splitting: `5 |Cl3| + 2 |Cl2| ≤ 256 r + 133`. -/
lemma card_Cl52 : 5 * Fintype.card (circuit (h := h)).Cl3 +
    2 * Fintype.card (circuit (h := h)).Cl2 ≤ 256 * 2 ^ h + 133 := by
  have := sum_wc_walsh (h := h) (a := 5) (b := 2) (by norm_num)
  have h2 := card_pre (h := h)
  omega

/-- Table cost of the split clauses after splitting: `27 |Cl3| + 12 |Cl2| ≤ 1440 r + 759`. -/
lemma card_Cl2712 : 27 * Fintype.card (circuit (h := h)).Cl3 +
    12 * Fintype.card (circuit (h := h)).Cl2 ≤ 1440 * 2 ^ h + 759 := by
  have := sum_wc_walsh (h := h) (a := 27) (b := 12) (by norm_num)
  have h2 := card_pre (h := h)
  omega

end WalshCircuit

end FracDenom
