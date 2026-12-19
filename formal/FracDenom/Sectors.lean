/-
Three sectors: the triangle compiler (transfer of counts, before degree reduction).

A trial assigns a truth value to every wire.  A system lists triples of literals of which
exactly one must be true, and pairs of wires that must be true equally often.  It becomes a
table system with three entries per table.  The value of an anchor table divides the mass into
three sectors; balance makes the mass of a wire the same in each, so the triples can be imposed in
sector `0` and each equality can be passed through sectors `1` and `2` by a fresh wire.
-/
import FracDenom.Integral

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Sectors

/-- Exactly-one triples of literals on wires `W`, and pairs of wires of equal count. -/
structure Sys (W C E : Type) where
  lit : C → Fin 3 → W × Bool
  eqn : E → W × W

variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
  [Fintype E] [DecidableEq E] (Y : Sys W C E)

/-- A literal `(w, a)` is true when `w` has the value `a`. -/
def Holds (τ : W → Bool) (l : W × Bool) : Prop := τ l.1 = l.2
instance (τ : W → Bool) (l : W × Bool) : Decidable (Holds τ l) := by unfold Holds; infer_instance

/-- All triples have exactly one true literal. -/
def Sys.Ok (τ : W → Bool) : Prop := ∀ c, ∃! j, Holds τ (Y.lit c j)

/-- A probability distribution on trials satisfying the system. -/
structure Sys.Meets {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W → Bool) : Prop where
  nonneg : ∀ o, 0 ≤ p o
  total : ∑ o, p o = 1
  ok : ∀ o, p o ≠ 0 → Y.Ok (σ o)
  count : ∀ e, ∑ o ∈ univ.filter (fun o => σ o (Y.eqn e).1 = true), p o =
    ∑ o ∈ univ.filter (fun o => σ o (Y.eqn e).2 = true), p o

/-- Wires of the graph: the given ones and one fresh wire per equality. -/
abbrev Wire (W E : Type) := W ⊕ E

/-- The tables: the anchor, two rows per wire, one selector per triple. -/
abbrev Tab (W C E : Type) := Unit ⊕ (Wire W E × Bool) ⊕ C

abbrev anchor : Tab W C E := Sum.inl ()
abbrev row (x : Wire W E) (a : Bool) : Tab W C E := Sum.inr (Sum.inl (x, a))
abbrev sel (c : C) : Tab W C E := Sum.inr (Sum.inr c)

/-- The value of row `a` of a wire with truth value `x` in sector `r`. -/
def val (r : Fin 3) (x a : Bool) : Fin 3 := if xor x a then r + 1 else r

/-- The edge forbidding that `l` and `m` both hold in sector `t`. -/
def Forbid (t : Fin 3) (l m : Wire W E × Bool) (u v : Tab W C E × Fin 3) : Prop :=
  u = (row l.1 l.2, t) ∧ v = (row m.1 (!m.2), t + 1)

instance (t : Fin 3) (l m : Wire W E × Bool) (u v : Tab W C E × Fin 3) :
    Decidable (Forbid t l m u v) := by unfold Forbid; infer_instance

/-- A literal of the system as a literal on the wires of the graph. -/
abbrev up (l : W × Bool) : Wire W E × Bool := (Sum.inl l.1, l.2)

/-- The conflicts. -/
def Conf (u v : Tab W C E × Fin 3) : Prop :=
  (∃ x a r, u = (anchor, r) ∧ v = (row x a, r + 2)) ∨
  (∃ x r, u = (row x false, r) ∧ v = (row x true, r)) ∨
  (∃ c i j, i ≠ j ∧ Forbid 0 (up (Y.lit c i)) (up (Y.lit c j)) u v) ∨
  (∃ c j, u = (sel c, j) ∧ v = (row (Sum.inl (Y.lit c j).1) (!(Y.lit c j).2), 0)) ∨
  (∃ e a, Forbid 1 (Sum.inl (Y.eqn e).1, a) (Sum.inr e, !a) u v) ∨
  (∃ e a, Forbid 2 (Sum.inr e, a) (Sum.inl (Y.eqn e).2, !a) u v)

open Classical in
/-- The table system of the compiler. -/
noncomputable def tabs : TableSystem (Tab W C E) 3 where
  conflict := Conf Y
  dec := fun _ _ => Classical.dec _

/-! ### Values in the three sectors -/

lemma val_cases : ∀ r p n : Fin 3, p ≠ r + 2 → n ≠ r + 2 → p ≠ n →
    p = val r (decide (p ≠ r)) false ∧ n = val r (decide (p ≠ r)) true := by decide

lemma test_true : ∀ t : Fin 3, ∀ x a : Bool, val t x a = t ↔ x = a := by decide

lemma test_true' : ∀ t : Fin 3, ∀ x a : Bool, val t x (!a) = t + 1 ↔ x = a := by decide

lemma test_leak : ∀ t r : Fin 3, ∀ x y a c : Bool,
    val r x a = t → val r y (!c) = t + 1 → r = t ∧ x = a ∧ y = c := by decide

lemma val_ne_two : ∀ r : Fin 3, ∀ x a : Bool, val r x a ≠ r + 2 := by decide

lemma val_ne : ∀ r : Fin 3, ∀ x : Bool, val r x false ≠ val r x true := by decide

lemma sel_leak : ∀ r j i : Fin 3, ∀ x a : Bool, (x = a ↔ j = i) →
    ¬ (j + r = i ∧ val r x (!a) = 0) := by decide

lemma val_true_iff : ∀ r : Fin 3, ∀ x : Bool, (r = 0 ∧ val r x false = 1) ↔ (r = 0 ∧ x = true) := by
  decide

/-! ### From selections to trials -/

section Sound

variable {Y}
variable {φ : Tab W C E → Fin 3} (hφ : (tabs Y).Consistent φ)

/-- The truth value of a wire read from a selection. -/
def bit (φ : Tab W C E → Fin 3) (x : Wire W E) : Bool := decide (φ (row x false) ≠ φ anchor)

include hφ

lemma no_conf {s t : Tab W C E} (hst : s ≠ t) : ¬ Conf Y (s, φ s) (t, φ t) := hφ s t hst

lemma row_val (x : Wire W E) (a : Bool) : φ (row x a) = val (φ anchor) (bit φ x) a := by
  have h1 : ∀ a, φ (row x a) ≠ φ anchor + 2 := fun a h =>
    no_conf hφ (s := anchor) (t := row x a) (by simp) (Or.inl ⟨x, a, φ anchor, rfl, by rw [h]⟩)
  have h2 : φ (row x false) ≠ φ (row x true) := fun h =>
    no_conf hφ (s := row x false) (t := row x true) (by simp)
      (Or.inr (Or.inl ⟨x, φ (row x false), rfl, by rw [h]⟩))
  have := val_cases _ _ _ (h1 false) (h1 true) h2
  cases a
  · exact this.1
  · exact this.2

/-- A forbidden pair of literals does not hold in its sector. -/
lemma forbid_sound {t : Fin 3} {l m : Wire W E × Bool} (hr : φ anchor = t)
    (hc : ∀ u v, Forbid t l m u v → Conf Y u v) : ¬ (bit φ l.1 = l.2 ∧ bit φ m.1 = m.2) := by
  rintro ⟨h1, h2⟩
  have e1 : φ (row l.1 l.2) = t := by rw [row_val hφ, hr]; exact (test_true _ _ _).2 h1
  have e2 : φ (row m.1 (!m.2)) = t + 1 := by rw [row_val hφ, hr]; exact (test_true' _ _ _).2 h2
  by_cases hs : (row l.1 l.2 : Tab W C E) = row m.1 (!m.2)
  · rw [hs, e2] at e1
    exact (by decide : ∀ t : Fin 3, t + 1 ≠ t) t e1
  · exact no_conf hφ hs (hc _ _ ⟨by rw [e1], by rw [e2]⟩)

omit hφ in
lemma eq_not_of_not {x a : Bool} (h : ¬ x = a) : x = !a := by
  revert h; cases x <;> cases a <;> simp

/-- In sector zero every triple has exactly one true literal. -/
lemma ok_sound (hr : φ anchor = 0) : Y.Ok (fun w => bit φ (Sum.inl w)) := by
  intro c
  refine ⟨φ (sel c), ?_, fun i hi => ?_⟩
  · by_contra h
    have hb : bit φ (Sum.inl (Y.lit c (φ (sel c))).1) = !(Y.lit c (φ (sel c))).2 := by
      exact eq_not_of_not h
    have hv : φ (row (Sum.inl (Y.lit c (φ (sel c))).1) (!(Y.lit c (φ (sel c))).2)) = 0 := by
      rw [row_val hφ, hr]; exact (test_true _ _ _).2 hb
    exact no_conf hφ (s := sel c) (t := row (Sum.inl (Y.lit c (φ (sel c))).1) _) (by simp)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, φ (sel c), rfl, by rw [hv]⟩))))
  · by_contra hne
    have hs : Holds (fun w => bit φ (Sum.inl w)) (Y.lit c (φ (sel c))) := by
      by_contra h
      have hb : bit φ (Sum.inl (Y.lit c (φ (sel c))).1) = !(Y.lit c (φ (sel c))).2 := by
        exact eq_not_of_not h
      have hv : φ (row (Sum.inl (Y.lit c (φ (sel c))).1) (!(Y.lit c (φ (sel c))).2)) = 0 := by
        rw [row_val hφ, hr]; exact (test_true _ _ _).2 hb
      exact no_conf hφ (s := sel c) (t := row (Sum.inl (Y.lit c (φ (sel c))).1) _) (by simp)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, φ (sel c), rfl, by rw [hv]⟩))))
    exact forbid_sound hφ (l := up (Y.lit c i)) (m := up (Y.lit c (φ (sel c)))) hr
      (fun u v h => Or.inr (Or.inr (Or.inl ⟨c, i, _, hne, h⟩))) ⟨hi, hs⟩

lemma eq_one (e : E) (hr : φ anchor = 1) : bit φ (Sum.inl (Y.eqn e).1) = bit φ (Sum.inr e) := by
  by_contra h
  refine forbid_sound hφ (l := (Sum.inl (Y.eqn e).1, bit φ (Sum.inl (Y.eqn e).1)))
    (m := (Sum.inr e, !(bit φ (Sum.inl (Y.eqn e).1)))) hr
    (fun u v hf => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, _, hf⟩))))) ⟨rfl, ?_⟩
  exact eq_not_of_not fun h' => h h'.symm

lemma eq_two (e : E) (hr : φ anchor = 2) : bit φ (Sum.inr e) = bit φ (Sum.inl (Y.eqn e).2) := by
  by_contra h
  refine forbid_sound hφ (l := (Sum.inr e, bit φ (Sum.inr e)))
    (m := (Sum.inl (Y.eqn e).2, !(bit φ (Sum.inr e)))) hr
    (fun u v hf => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, _, hf⟩))))) ⟨rfl, ?_⟩
  exact eq_not_of_not fun h' => h h'.symm

end Sound

/-! ### Counts -/

section Count

variable {Y}
variable {μ : (Tab W C E → Fin 3) → ℝ} (hμ : (tabs Y).Balanced μ)

/-- The mass on which a wire is true in sector `r`. -/
def mass (μ : (Tab W C E → Fin 3) → ℝ) (x : Wire W E) (r : Fin 3) : ℝ :=
  ∑ φ, if φ anchor = r ∧ bit φ x = true then μ φ else 0

include hμ

/-- Balance of a row passes the mass of a wire from one sector to the next. -/
lemma mass_step (x : Wire W E) (r : Fin 3) : mass μ x (r + 2) = mass μ x r := by
  have h1 := hμ.marginal anchor r
  have h2 := hμ.marginal (row x false) r
  rw [Finset.sum_filter] at h1 h2
  have key : ∀ φ : Tab W C E → Fin 3, (if φ (row x false) = r then μ φ else 0) =
      (if φ anchor = r then μ φ else 0) - (if φ anchor = r ∧ bit φ x = true then μ φ else 0)
        + (if φ anchor = r + 2 ∧ bit φ x = true then μ φ else 0) := by
    intro φ
    by_cases h0 : μ φ = 0
    · simp [h0]
    have hc : (tabs Y).Consistent φ := by
      by_contra h; exact h0 (hμ.consistent φ h)
    have hv : ∀ q r : Fin 3, ∀ y : Bool, ∀ m : ℝ, (if val q y false = r then m else 0) =
        (if q = r then m else 0) - (if q = r ∧ y = true then m else 0)
          + (if q = r + 2 ∧ y = true then m else 0) := by
      intro q r y m
      fin_cases q <;> fin_cases r <;> cases y <;> simp [val]
    rw [row_val hc]
    exact hv _ _ _ _
  rw [Finset.sum_congr rfl fun φ _ => key φ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h1] at h2
  unfold mass
  linarith

lemma mass_eq (x : Wire W E) (r : Fin 3) : mass μ x r = mass μ x 0 := by
  have h0 := mass_step hμ x 0
  have h1 := mass_step hμ x 1
  have e0 : (0 : Fin 3) + 2 = 2 := rfl
  have e1 : (1 : Fin 3) + 2 = 0 := rfl
  rw [e0] at h0; rw [e1] at h1
  fin_cases r
  · rfl
  · exact h1.symm
  · exact h0

/-- An equality passes through sectors one and two. -/
lemma mass_eqn (e : E) : mass μ (Sum.inl (Y.eqn e).1) 0 = mass μ (Sum.inl (Y.eqn e).2) 0 := by
  have hc : ∀ φ, μ φ ≠ 0 → (tabs Y).Consistent φ := fun φ h0 => by
    by_contra h; exact h0 (hμ.consistent φ h)
  have a : mass μ (Sum.inl (Y.eqn e).1) 1 = mass μ (Sum.inr e) 1 := by
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h0 : μ φ = 0
    · simp [h0]
    by_cases hr : φ anchor = 1
    · rw [eq_one (hc φ h0) e hr]
    · simp [hr]
  have b : mass μ (Sum.inr e) 2 = mass μ (Sum.inl (Y.eqn e).2) 2 := by
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h0 : μ φ = 0
    · simp [h0]
    by_cases hr : φ anchor = 2
    · rw [eq_two (hc φ h0) e hr]
    · simp [hr]
  rw [← mass_eq hμ _ 1, a, mass_eq hμ, ← mass_eq hμ _ 2, b, mass_eq hμ]

/-- **Soundness.**  The sector zero part of a balanced distribution, scaled by three, is a
distribution on trials satisfying the system; the marked events are its wire probabilities. -/
theorem sound : ∃ (p : (Tab W C E → Fin 3) → ℝ) (σ : (Tab W C E → Fin 3) → W → Bool),
    Y.Meets p σ ∧ ∀ w, TableSystem.eventProb μ anchor (row (Sum.inl w) false) {0} {1} =
      (∑ o ∈ univ.filter (fun o => σ o w = true), p o) / 3 := by
  have hsum : ∀ w, ∑ o ∈ univ.filter (fun o : Tab W C E → Fin 3 => bit o (Sum.inl w) = true),
      (if o anchor = 0 then 3 * μ o else 0) = 3 * mass μ (Sum.inl w) 0 := by
    intro w
    unfold mass
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h1 : φ anchor = 0 <;> by_cases h2 : bit φ (Sum.inl w) = true <;> simp [h1, h2]
  refine ⟨fun φ => if φ anchor = 0 then 3 * μ φ else 0, fun φ w => bit φ (Sum.inl w),
    ⟨fun φ => ?_, ?_, fun φ h => ?_, fun e => ?_⟩, fun w => ?_⟩
  · split_ifs
    · exact mul_nonneg (by norm_num) (hμ.nonneg φ)
    · exact le_rfl
  · have := hμ.marginal anchor 0
    rw [← Finset.sum_filter, ← Finset.mul_sum, this]; norm_num
  · have h1 : φ anchor = 0 := by by_contra h1; exact h (by simp [h1])
    have h2 : μ φ ≠ 0 := fun h2 => h (by simp [h2])
    exact ok_sound (by by_contra hc; exact h2 (hμ.consistent φ hc)) h1
  · rw [hsum, hsum, mass_eqn hμ]
  · rw [hsum]
    unfold TableSystem.eventProb mass
    rw [Finset.sum_filter, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h0 : μ φ = 0
    · simp [h0]
    have hc : (tabs Y).Consistent φ := by
      by_contra h; exact h0 (hμ.consistent φ h)
    have := val_true_iff (φ anchor) (bit φ (Sum.inl w))
    simp only [Finset.mem_singleton, row_val hc, this]

end Count

/-! ### From trials to selections -/

section Complete

open Classical in
/-- The index of the true literal. -/
noncomputable def idx (τ : W → Bool) (c : C) : Fin 3 :=
  if h : ∃ j, Holds τ (Y.lit c j) then h.choose else 0

lemma idx_iff {τ : W → Bool} (h : Y.Ok τ) (c : C) (j : Fin 3) :
    Holds τ (Y.lit c j) ↔ idx Y τ c = j := by
  have hex : ∃ j, Holds τ (Y.lit c j) := (h c).exists
  have hs : Holds τ (Y.lit c (idx Y τ c)) := by
    unfold idx; rw [dite_eq_left hex]; exact hex.choose_spec
  exact ⟨fun hj => (h c).unique hs hj, fun hj => hj ▸ hs⟩

/-- The truth values used in sector `r`: a fresh wire copies the first wire of its equality in
sectors zero and one and the second wire in sector two. -/
def bits (τ : W → Bool) (r : Fin 3) : Wire W E → Bool
  | Sum.inl w => τ w
  | Sum.inr e => if r = 2 then τ (Y.eqn e).2 else τ (Y.eqn e).1

/-- The selection of a trial in sector `r`. -/
noncomputable def lift (τ : W → Bool) (r : Fin 3) : Tab W C E → Fin 3
  | Sum.inl _ => r
  | Sum.inr (Sum.inl (x, a)) => val r (bits Y τ r x) a
  | Sum.inr (Sum.inr c) => idx Y τ c + r

lemma forbid_lift {τ : W → Bool} {r t : Fin 3} {l m : Wire W E × Bool}
    {u v : Tab W C E} (h : Forbid t l m (u, lift Y τ r u) (v, lift Y τ r v)) :
    r = t ∧ bits Y τ r l.1 = l.2 ∧ bits Y τ r m.1 = m.2 := by
  obtain ⟨h1, h2⟩ := h
  rw [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  exact test_leak _ _ _ _ _ _ h1 h2

lemma lift_consistent {τ : W → Bool} (h : Y.Ok τ) (r : Fin 3) :
    (tabs Y).Consistent (lift Y τ r) := by
  intro s t _ hc
  rcases hc with ⟨x, a, q, h1, h2⟩ | ⟨x, q, h1, h2⟩ | ⟨c, i, j, hij, hf⟩ | ⟨c, j, h1, h2⟩ |
    ⟨e, a, hf⟩ | ⟨e, a, hf⟩
  · rw [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    subst h1
    exact val_ne_two _ _ _ h2
  · rw [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    exact val_ne _ _ (h1.trans h2.symm)
  · obtain ⟨-, h1, h2⟩ := forbid_lift Y hf
    exact hij (((idx_iff Y h c i).1 h1).symm.trans ((idx_iff Y h c j).1 h2))
  · rw [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    exact sel_leak r (idx Y τ c) j _ _ (idx_iff Y h c j) ⟨h1, h2⟩
  · obtain ⟨rfl, h1, h2⟩ := forbid_lift Y hf
    have h1' : τ (Y.eqn e).1 = a := h1
    have h2' : τ (Y.eqn e).1 = !a := h2
    rw [h1'] at h2'; cases a <;> simp at h2'
  · obtain ⟨rfl, h1, h2⟩ := forbid_lift Y hf
    have h1' : τ (Y.eqn e).2 = a := h1
    have h2' : τ (Y.eqn e).2 = !a := h2
    rw [h1'] at h2'; cases a <;> simp at h2'

variable {Ω : Type} [Fintype Ω]

/-- Over the three sectors every entry of every table receives the full mass. -/
lemma lift_hit (p : Ω → ℝ) (σ : Ω → W → Bool)
    (hc : ∀ e, ∑ o ∈ univ.filter (fun o => σ o (Y.eqn e).1 = true), p o =
      ∑ o ∈ univ.filter (fun o => σ o (Y.eqn e).2 = true), p o) (t : Tab W C E) (i : Fin 3) :
    ∑ q ∈ univ.filter (fun q : Ω × Fin 3 => lift Y (σ q.1) q.2 t = i), p q.1 = ∑ o, p o := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  have rot : ∀ j i : Fin 3, ∀ m : ℝ, (if j + 0 = i then m else 0) + (if j + 1 = i then m else 0)
      + (if j + 2 = i then m else 0) = m := by
    intro j i m; fin_cases j <;> fin_cases i <;> simp
  rcases t with _ | ⟨x | e, a⟩ | c
  · refine Finset.sum_congr rfl fun o _ => ?_
    have h : ∀ i : Fin 3, ∀ m : ℝ, (if (0 : Fin 3) = i then m else 0)
        + (if (1 : Fin 3) = i then m else 0) + (if (2 : Fin 3) = i then m else 0) = m := by
      intro i m; fin_cases i <;> simp
    exact h i (p o)
  · refine Finset.sum_congr rfl fun o _ => ?_
    have : ∀ y a : Bool, ∀ i : Fin 3, ∀ m : ℝ, (if val 0 y a = i then m else 0)
        + (if val 1 y a = i then m else 0) + (if val 2 y a = i then m else 0) = m := by
      intro y a i m; cases y <;> cases a <;> fin_cases i <;> simp [val]
    exact this _ _ _ _
  · have hv : ∀ x y a : Bool, ∀ i : Fin 3, ∀ m : ℝ, (if val 0 x a = i then m else 0)
        + (if val 1 x a = i then m else 0) + (if val 2 y a = i then m else 0) =
        m + ((if val 2 true a = i then 1 else 0) - (if val 2 false a = i then 1 else 0)) *
          ((if y = true then m else 0) - (if x = true then m else 0)) := by
      intro x y a i m
      cases x <;> cases y <;> cases a <;> fin_cases i <;> simp [val]
    have hl : ∀ o, (if lift Y (σ o) 0 (Sum.inr (Sum.inl (Sum.inr e, a))) = i then p o else 0)
        + (if lift Y (σ o) 1 (Sum.inr (Sum.inl (Sum.inr e, a))) = i then p o else 0)
        + (if lift Y (σ o) 2 (Sum.inr (Sum.inl (Sum.inr e, a))) = i then p o else 0) =
        p o + ((if val 2 true a = i then 1 else 0) - (if val 2 false a = i then 1 else 0)) *
          ((if σ o (Y.eqn e).2 = true then p o else 0)
            - (if σ o (Y.eqn e).1 = true then p o else 0)) := fun o => hv _ _ _ _ _
    rw [Finset.sum_congr rfl fun o _ => hl o, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hc e]
    ring
  · exact Finset.sum_congr rfl fun o _ => rot _ _ _

/-- The marked event collects the mass on which the wire is true. -/
lemma lift_event (p : Ω → ℝ) (σ : Ω → W → Bool) (w : W) :
    ∑ q ∈ univ.filter (fun q : Ω × Fin 3 => lift Y (σ q.1) q.2 anchor ∈ ({0} : Finset (Fin 3)) ∧
      lift Y (σ q.1) q.2 (row (Sum.inl w) false) ∈ ({1} : Finset (Fin 3))), p q.1 =
      ∑ o ∈ univ.filter (fun o => σ o w = true), p o := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [Fin.sum_univ_three, Finset.mem_singleton]
  have : ∀ y : Bool, ∀ m : ℝ, (if (0 : Fin 3) = 0 ∧ val 0 y false = 1 then m else 0)
      + (if (1 : Fin 3) = 0 ∧ val 1 y false = 1 then m else 0)
      + (if (2 : Fin 3) = 0 ∧ val 2 y false = 1 then m else 0) = if y = true then m else 0 := by
    intro y m; cases y <;> simp [val]
  exact this _ _

/-- **Completeness over the reals.** -/
theorem complete {p : Ω → ℝ} {σ : Ω → W → Bool} (hm : Y.Meets p σ) :
    ∃ μ, (tabs Y).Balanced μ ∧ ∀ w,
      TableSystem.eventProb μ anchor (row (Sum.inl w) false) {0} {1} =
        (∑ o ∈ univ.filter (fun o => σ o w = true), p o) / 3 := by
  classical
  let F : Ω × Fin 3 → Tab W C E → Fin 3 := fun q => lift Y (σ q.1) q.2
  have push : ∀ (P : (Tab W C E → Fin 3) → Prop) [DecidablePred P],
      ∑ φ ∈ univ.filter P, ∑ q ∈ univ.filter (fun q => F q = φ), p q.1 / 3 =
        (∑ q ∈ univ.filter (fun q => P (F q)), p q.1) / 3 := by
    intro P _
    rw [Finset.sum_div, ← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun q => P (F q))
      (t := univ.filter P) (g := F) (fun q hq => by simpa using hq)]
    refine Finset.sum_congr rfl fun φ hφ => Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    constructor
    · rintro rfl; exact ⟨hφ, rfl⟩
    · exact fun h => h.2
  refine ⟨fun φ => ∑ q ∈ univ.filter (fun q => F q = φ), p q.1 / 3, ⟨fun φ => ?_, fun φ hφ => ?_,
    ?_, fun t i => ?_⟩, fun w => ?_⟩
  · exact Finset.sum_nonneg fun q _ => div_nonneg (hm.nonneg _) (by norm_num)
  · refine Finset.sum_eq_zero fun q hq => ?_
    by_contra h
    have : p q.1 ≠ 0 := fun h0 => h (by simp [h0])
    exact hφ ((Finset.mem_filter.1 hq).2 ▸ lift_consistent Y (hm.ok _ this) q.2)
  · have := push (fun φ => φ anchor = 0 ∨ ¬ φ anchor = 0)
    simp only [em, Finset.filter_true] at this
    rw [this, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hm.total]; norm_num
  · rw [push (fun φ => φ t = i), lift_hit Y p σ hm.count t i, hm.total]; norm_num
  · unfold TableSystem.eventProb
    rw [push (fun φ => φ anchor ∈ ({0} : Finset (Fin 3)) ∧
      φ (row (Sum.inl w) false) ∈ ({1} : Finset (Fin 3))), lift_event Y p σ w]

end Complete

/-! ### The graph -/

/-- The graph of a system, before degree reduction. -/
noncomputable abbrev graph : SimpleGraph (Tab W C E × Fin 3) := (tabs Y).graph

/-- The common mark: entry zero of the anchor. -/
abbrev markA : Finset (Tab W C E × Fin 3) := TableSystem.mark anchor {0}

/-- The mark of a wire: entry one of its first row. -/
abbrev markB (w : W) : Finset (Tab W C E × Fin 3) := TableSystem.mark (row (Sum.inl w) false) {1}

/-- **Transfer of counts, real form.**  The event vectors of the colorings of weight three are
exactly the wire probabilities of the distributions satisfying the system. -/
theorem transfer_real (x : W → ℝ) :
    (∃ f : FracColoring (graph Y), f.weight = 3 ∧ ∀ w, eventMass f.w markA (markB w) = x w) ↔
      ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ ∧
        ∀ w, ∑ o ∈ univ.filter (fun o => σ o w = true), p o = x w := by
  constructor
  · rintro ⟨f, hf, hx⟩
    have hf' : f.weight = ((3 : ℕ) : ℝ) := by rw [hf]; norm_num
    obtain ⟨p, σ, hm, he⟩ := sound ((tabs Y).balanced_of_optimal (by norm_num) f hf')
    refine ⟨_, inferInstance, p, σ, hm, fun w => ?_⟩
    rw [← hx w, (tabs Y).eventMass_eq_of_optimal (by norm_num) f hf', he w]
    push_cast; ring
  · rintro ⟨Ω, _, p, σ, hm, hx⟩
    obtain ⟨μ, hμ, he⟩ := complete Y hm
    refine ⟨(tabs Y).coloringOf hμ (by norm_num), ?_, fun w => ?_⟩
    · rw [TableSystem.coloringOf_weight]; norm_num
    · rw [TableSystem.coloringOf_eventMass, he w, hx w]; push_cast; ring

/-- A satisfiable system has `χ_f = 3`. -/
theorem chi_eq {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → W → Bool} (hm : Y.Meets p σ) :
    fracChromaticNumber (graph Y) = 3 := by
  obtain ⟨μ, hμ, -⟩ := complete Y hm
  have := (tabs Y).fracChromaticNumber_eq hμ (by norm_num)
  rw [this]; norm_num

/-- **Transfer of counts, integral form.**  A list of `s` trials satisfying the system gives an
integral coloring at the same scale `s`, with the same counts. -/
theorem transfer_int {s : ℕ} (σ : Fin s → W → Bool) (hok : ∀ k, Y.Ok (σ k))
    (hc : ∀ e, (univ.filter fun k => σ k (Y.eqn e).1 = true).card =
      (univ.filter fun k => σ k (Y.eqn e).2 = true).card) :
    ∃ l : IntColoring (graph Y) 3 s, ∀ w,
      intEvent l.w markA (markB w) = (univ.filter fun k => σ k w = true).card := by
  have hit := lift_hit Y (fun _ : Fin s => (1 : ℝ)) σ (fun e => by simp [hc e])
  have hev := lift_event Y (fun _ : Fin s => (1 : ℝ)) σ
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    at hit hev
  obtain ⟨l, hl⟩ := (tabs Y).intColoring_of_family (s := s)
    (fun q : Fin s × Fin 3 => lift Y (σ q.1) q.2)
    (fun q => lift_consistent Y (hok q.1) q.2) (fun t i => by exact_mod_cast hit t i)
    (by simp [mul_comm])
  exact ⟨l, fun w => by rw [hl]; exact_mod_cast hev w⟩

/-- The graph has three vertices per table: linear in the size of the system. -/
theorem card_vertices : Fintype.card (Tab W C E × Fin 3) =
    3 + 6 * Fintype.card W + 6 * Fintype.card E + 3 * Fintype.card C := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool,
    Fintype.card_fin]
  ring

end FracDenom.Sectors
