/-
A circuit with half-quotas realizing a count program.

Every count variable `v` is a masked input `X v = cap ∧ in v`, where the cap has quota
`1/2`; so on `2s` trials `X v` counts at most `s`.  An equality of two signals uses the two
quota-`1/2` outputs `(S₁ ∧ ¬S₂) ∨ ((S₁ = S₂) ∧ n)` and `(S₂ ∧ ¬S₁) ∨ ((S₁ = S₂) ∧ n)` with a
free neutral bit `n` (paper, proof of Theorem `markuniversal`).  An addition
`u a + u b = u c` uses local copies `XA, XB` of `a, b`, a quota-`0` output `XA ∧ XB`, and
equates `XA ∨ XB` with `c`.  A pinned variable uses the quota-`0` output `cap ∧ ¬X v`
(full) or `X v` (zero).

* `circ_sound`: for any nonnegative weights on gate-consistent assignments meeting the
  quotas at scale `S`, the weighted counts of the `X v` solve the program at scale `S`.
* `circ_complete`: every natural solution at scale `s` is the vector of counts of `2s`
  gate-consistent assignments meeting the quotas at scale `s`.
-/
import FracDenom.Count
import FracDenom.Circuit
import FracDenom.RowDevice

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Count

variable {V : Type} [Fintype V] [DecidableEq V] (P : Prog V)

/-- Equality devices: the program's equalities and three per addition. -/
abbrev ED := Fin P.eqs.length ⊕ (Fin P.adds.length × Fin 3)

/-- Circuit variables. -/
abbrev CV := Unit ⊕ (V × Fin 2) ⊕ (Fin P.adds.length × Fin 6) ⊕ (ED P × Fin 7) ⊕
  Fin P.fulls.length

instance decED : DecidableEq (ED P) := instDecidableEqSum
instance finED : Fintype (ED P) := instFintypeSum _ _
instance decCV : DecidableEq (CV P) :=
  @instDecidableEqSum _ _ _ (@instDecidableEqSum _ _ _ (@instDecidableEqSum _ _ _
    (@instDecidableEqSum _ _ _ _)))
instance finCV : Fintype (CV P) := instFintypeSum _ _

variable {P}

/-- The cap. -/
def cap : CV P := Sum.inl ()
/-- The raw input of `v`. -/
def inp (v : V) : CV P := Sum.inr (Sum.inl (v, 0))
/-- The masked input of `v`. -/
def X (v : V) : CV P := Sum.inr (Sum.inl (v, 1))
/-- Addition variables: `0, 1` raw local inputs, `2, 3` masked copies, `4` union,
`5` intersection. -/
def aV (a : Fin P.adds.length) (k : Fin 6) : CV P := Sum.inr (Sum.inr (Sum.inl (a, k)))
/-- Equality-device variables: `0` neutral input, `1, 2` the differences, `3` agreement,
`4` neutral agreement, `5, 6` the outputs. -/
def dV (d : ED P) (k : Fin 7) : CV P := Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, k))))
/-- The full test of a pinned variable. -/
def fo (k : Fin P.fulls.length) : CV P := Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))

variable (P)

/-- The two signals compared by an equality device. -/
def sig : ED P → CV P × CV P
  | Sum.inl e => (X (P.eqs.get e).1, X (P.eqs.get e).2)
  | Sum.inr (a, k) =>
    if k = 0 then (X (P.adds.get a).1, aV a 2)
    else if k = 1 then (X (P.adds.get a).2.1, aV a 3)
    else (aV a 4, X (P.adds.get a).2.2)

/-- `a ∧ ¬b`. -/
def andn (a b : Bool) : Bool := a && !b

/-- The gates. -/
def gate : CV P → Option ((Bool → Bool → Bool) × CV P × CV P)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl (v, k)) => if k = 0 then none else some (and, cap, inp v)
  | Sum.inr (Sum.inr (Sum.inl (a, k))) =>
    if k = 2 then some (and, cap, aV a 0)
    else if k = 3 then some (and, cap, aV a 1)
    else if k = 4 then some (or, aV a 2, aV a 3)
    else if k = 5 then some (and, aV a 2, aV a 3)
    else none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, k)))) =>
    if k = 1 then some (andn, (sig P d).1, (sig P d).2)
    else if k = 2 then some (andn, (sig P d).2, (sig P d).1)
    else if k = 3 then some (fun a b => a == b, (sig P d).1, (sig P d).2)
    else if k = 4 then some (and, dV d 3, dV d 0)
    else if k = 5 then some (or, dV d 1, dV d 4)
    else if k = 6 then some (or, dV d 2, dV d 4)
    else none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => some (andn, cap, X (P.fulls.get k))

/-- Ranks. -/
def rank : CV P → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (_, k)) => k.val
  | Sum.inr (Sum.inr (Sum.inl (_, k))) => if k.val < 2 then 0 else if k.val < 4 then 1 else 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, k)))) =>
    if k.val = 0 then 0 else if k.val < 4 then 3 else if k.val = 4 then 4 else 5
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 2

lemma rank_sig (d : ED P) : rank P (sig P d).1 ≤ 2 ∧ rank P (sig P d).2 ≤ 2 := by
  rcases d with e | ⟨a, k⟩
  · simp [sig, rank, X]
  · simp only [sig]
    split_ifs <;> simp [rank, X, aV]

/-- **The circuit.** -/
def circ : Circuit (CV P) where
  gate := gate P
  rank := rank P
  rank_lt := by
    intro v g a b hv
    have key : ∀ {x y : CV P} {f : Bool → Bool → Bool}, some (f, x, y) = some (g, a, b) →
        a = x ∧ b = y := by
      intro x y f h
      have e := Option.some.inj h
      exact ⟨(congrArg (fun t => t.2.1) e).symm, (congrArg (fun t => t.2.2) e).symm⟩
    rcases v with _ | ⟨w, k⟩ | ⟨ad, k⟩ | ⟨d, k⟩ | k
    · simp [gate] at hv
    · simp only [gate] at hv
      split_ifs at hv with hk
      obtain ⟨rfl, rfl⟩ := key hv
      have : k.val = 1 := by have := k.isLt; have : k.val ≠ 0 := fun h => hk (Fin.ext h); omega
      simp [rank, cap, inp, this]
    · simp only [gate] at hv
      split_ifs at hv with h2 h3 h4 h5 <;> obtain ⟨rfl, rfl⟩ := key hv <;> subst_vars <;>
        simp [rank, cap, aV]
    · simp only [gate] at hv
      have hs := rank_sig P d
      obtain ⟨hs1, hs2⟩ := hs
      split_ifs at hv with h1 h2 h3 h4 h5 h6 <;> obtain ⟨rfl, rfl⟩ := key hv <;> subst_vars <;>
        generalize rank P (sig P d).1 = r1 at hs1 ⊢ <;>
        generalize rank P (sig P d).2 = r2 at hs2 ⊢ <;>
        simp [rank, dV] <;> omega
    · simp only [gate] at hv
      obtain ⟨rfl, rfl⟩ := key hv
      simp [rank, cap, X]

/-! ### Quota outputs -/

/-- Quota outputs: the cap, two per equality device, the intersections, the full tests and
the zero variables. -/
abbrev QJ := Unit ⊕ (ED P × Bool) ⊕ Fin P.adds.length ⊕ Fin P.fulls.length ⊕ Fin P.zeros.length

instance decQJ : DecidableEq (QJ P) :=
  @instDecidableEqSum _ _ _ (@instDecidableEqSum _ _ _ (@instDecidableEqSum _ _ _
    (@instDecidableEqSum _ _ _ _)))
instance finQJ : Fintype (QJ P) := instFintypeSum _ _

/-- The output wire of each quota. -/
def qout : QJ P → CV P
  | Sum.inl _ => cap
  | Sum.inr (Sum.inl (d, β)) => dV d (if β then 5 else 6)
  | Sum.inr (Sum.inr (Sum.inl a)) => aV a 5
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => fo k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => X (P.zeros.get k)

/-- Quotas out of two. -/
def qh : QJ P → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

/-! ### Soundness -/

/-- **Soundness of the count circuit.**  Nonnegative weights on gate-consistent assignments
meeting every quota at scale `S` (`∑ w · [out j] = qh j · S`) give a solution at scale
`S`. -/
theorem circ_sound {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (σ : Ω → CV P → Bool) (S : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (heq : ∀ ω, w ω ≠ 0 → (circ P).Eqns (σ ω))
    (hq : ∀ j, ∑ ω, w ω * ind (σ ω (qout P j)) = qh P j * S) :
    P.Sol S (fun v => ∑ ω, w ω * ind (σ ω (X v))) := by
  classical
  -- pointwise transfer
  have tr : ∀ f g : Ω → ℝ, (∀ ω, w ω ≠ 0 → f ω = g ω) →
      ∑ ω, w ω * f ω = ∑ ω, w ω * g ω := by
    intro f g h
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : w ω = 0
    · simp [h0]
    · rw [h ω h0]
  have gt : ∀ ω, w ω ≠ 0 → ∀ (x : CV P) g a b, gate P x = some (g, a, b) →
      σ ω x = g (σ ω a) (σ ω b) := fun ω h x g a b hx => heq ω h x g a b hx
  have hX : ∀ ω, w ω ≠ 0 → ∀ v, σ ω (X v) = (σ ω cap && σ ω (inp v)) :=
    fun ω h v => gt ω h (X v) and cap (inp v) (by simp [gate, X])
  have hcap : ∑ ω, w ω * ind (σ ω cap) = S := by
    have := hq (Sum.inl ()); simpa [qout, qh] using this
  -- equality devices
  have hdev : ∀ d : ED P, ∑ ω, w ω * ind (σ ω (sig P d).1) =
      ∑ ω, w ω * ind (σ ω (sig P d).2) := by
    intro d
    have h1 := hq (Sum.inr (Sum.inl (d, true)))
    have h2 := hq (Sum.inr (Sum.inl (d, false)))
    simp only [qout, qh, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    -- the device is the row device of `S₁ ∧ ¬S₂`, `S₂ ∧ ¬S₁` (`RowDevice.lean`)
    let a := fun ω => σ ω (sig P d).1
    let b := fun ω => σ ω (sig P d).2
    have ho : ∀ ω, w ω ≠ 0 → σ ω (dV d 5) = out1 (a ω && !b ω) (b ω && !a ω) (σ ω (dV d 0)) ∧
        σ ω (dV d 6) = out2 (a ω && !b ω) (b ω && !a ω) (σ ω (dV d 0)) := by
      intro ω h
      have e1 := gt ω h (dV d 1) andn (sig P d).1 (sig P d).2 (by simp [gate, dV])
      have e2 := gt ω h (dV d 2) andn (sig P d).2 (sig P d).1 (by simp [gate, dV])
      have e3 := gt ω h (dV d 3) (fun a b => a == b) (sig P d).1 (sig P d).2 (by simp [gate, dV])
      have e4 := gt ω h (dV d 4) and (dV d 3) (dV d 0) (by simp [gate, dV])
      have e5 := gt ω h (dV d 5) or (dV d 1) (dV d 4) (by simp [gate, dV])
      have e6 := gt ω h (dV d 6) or (dV d 2) (dV d 4) (by simp [gate, dV])
      rw [e5, e6, e4, e1, e2, e3]
      simp only [andn, a, b]
      exact ⟨cmp_out1 _ _ _, cmp_out2 _ _ _⟩
    have hrow := row_eq' w _ _ (fun ω => σ ω (dV d 0)) _ _ (fun ω h => (ho ω h).1)
      (fun ω h => (ho ω h).2) (h1.trans h2.symm)
    have hc : ∀ ω, ind (a ω && !b ω) - ind (b ω && !a ω) = ind (a ω) - ind (b ω) :=
      fun ω => ind_cmp _ _
    have := tr (fun ω => ind (a ω && !b ω) - ind (b ω && !a ω)) (fun ω => ind (a ω) - ind (b ω))
      (fun ω _ => hc ω)
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith
  -- bounds
  have hle : ∀ ω, w ω ≠ 0 → ∀ v, ind (σ ω (X v)) ≤ ind (σ ω cap) := by
    intro ω h v; rw [hX ω h v]
    cases σ ω cap <;> cases σ ω (inp v) <;> simp [ind]
  have hbound : ∀ v, 0 ≤ ∑ ω, w ω * ind (σ ω (X v)) ∧ ∑ ω, w ω * ind (σ ω (X v)) ≤ S := by
    intro v
    refine ⟨Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (by unfold ind; split_ifs <;> norm_num),
      ?_⟩
    rw [← hcap]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h0 : w ω = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hle ω h0 v) (hw ω)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hbound⟩
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
    have := hdev (Sum.inl i)
    simpa [sig] using this
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
    have d0 := hdev (Sum.inr (i, 0))
    have d1 := hdev (Sum.inr (i, 1))
    have d2 := hdev (Sum.inr (i, 2))
    simp only [sig, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false] at d0 d1 d2
    have hd := hq (Sum.inr (Sum.inr (Sum.inl i)))
    simp only [qout, qh, Nat.cast_zero, zero_mul] at hd
    have hp : ∀ ω, w ω ≠ 0 → ind (σ ω (aV i 4)) =
        ind (σ ω (aV i 2)) + ind (σ ω (aV i 3)) - ind (σ ω (aV i 5)) := by
      intro ω h
      have e4 := gt ω h (aV i 4) or (aV i 2) (aV i 3) (by simp [gate, aV])
      have e5 := gt ω h (aV i 5) and (aV i 2) (aV i 3) (by simp [gate, aV])
      rw [e4, e5]
      cases σ ω (aV i 2) <;> cases σ ω (aV i 3) <;> simp [ind]
    have := tr _ _ hp
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
    show ∑ ω, w ω * ind (σ ω (X (P.adds.get i).1)) + ∑ ω, w ω * ind (σ ω (X (P.adds.get i).2.1)) =
      ∑ ω, w ω * ind (σ ω (X (P.adds.get i).2.2))
    linarith
  · intro v hv
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hv
    have hf := hq (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    simp only [qout, qh, Nat.cast_zero, zero_mul] at hf
    have hp : ∀ ω, w ω ≠ 0 → ind (σ ω cap) =
        ind (σ ω (X (P.fulls.get k))) + ind (σ ω (fo k)) := by
      intro ω h
      have ef := gt ω h (fo k) andn cap (X (P.fulls.get k)) (by simp [gate, fo])
      rw [ef, hX ω h]
      cases σ ω cap <;> cases σ ω (inp (P.fulls.get k)) <;> simp [ind, andn]
    have := tr _ _ hp
    simp only [mul_add, Finset.sum_add_distrib] at this
    show ∑ ω, w ω * ind (σ ω (X (P.fulls.get k))) = S
    linarith
  · intro v hv
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hv
    have hz := hq (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))
    simpa [qout, qh] using hz

/-! ### Completeness -/

lemma card_lt {n t : ℕ} (ht : t ≤ n) : (univ.filter fun k : Fin n => k.val < t).card = t := by
  have : (univ.filter fun k : Fin n => k.val < t) = (Finset.range t).attachFin
      (fun k hk => by simp at hk; omega) := by
    ext k; simp
  rw [this, Finset.card_attachFin, Finset.card_range]

lemma card_ico {n a t : ℕ} (ht : a + t ≤ n) :
    (univ.filter fun k : Fin n => a ≤ k.val ∧ k.val < a + t).card = t := by
  have h1 := card_lt (n := n) (t := a + t) ht
  have h2 := card_lt (n := n) (t := a) (by omega)
  have : (univ.filter fun k : Fin n => k.val < a + t) =
      (univ.filter fun k : Fin n => k.val < a) ∪
        (univ.filter fun k : Fin n => a ≤ k.val ∧ k.val < a + t) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  rw [this, Finset.card_union_of_disjoint] at h1
  · omega
  · rw [Finset.disjoint_left]; intro k h h'; simp at h h'; omega

/-- Neutral bits for an equality device on `2s` trials. -/
lemma neutral {s : ℕ} (S1 S2 : Fin (2 * s) → Bool)
    (h : (univ.filter fun k => S1 k).card = (univ.filter fun k => S2 k).card) :
    ∃ N : Finset (Fin (2 * s)),
      (univ.filter fun k => (andn (S1 k) (S2 k) || ((S1 k == S2 k) && decide (k ∈ N)))).card = s ∧
      (univ.filter fun k => (andn (S2 k) (S1 k) || ((S1 k == S2 k) && decide (k ∈ N)))).card = s := by
  classical
  let D1 := univ.filter fun k => S1 k = true ∧ S2 k = false
  let D2 := univ.filter fun k => S2 k = true ∧ S1 k = false
  let B := univ.filter fun k => S1 k = true ∧ S2 k = true
  let E := univ.filter fun k => S1 k = S2 k
  have hS1 : (univ.filter fun k => S1 k = true) = D1 ∪ B := by
    ext k; simp only [D1, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases S1 k <;> cases S2 k <;> simp
  have hS2 : (univ.filter fun k => S2 k = true) = D2 ∪ B := by
    ext k; simp only [D2, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases S1 k <;> cases S2 k <;> simp
  have dj1 : Disjoint D1 B := by
    rw [Finset.disjoint_left]; intro k h h'; simp [D1, B] at h h'; rw [h.2] at h'; simp at h'
  have dj2 : Disjoint D2 B := by
    rw [Finset.disjoint_left]; intro k h h'; simp [D2, B] at h h'; rw [h.2] at h'; simp at h'
  have hD : D1.card = D2.card := by
    have := h
    rw [hS1, hS2, Finset.card_union_of_disjoint dj1, Finset.card_union_of_disjoint dj2] at this
    omega
  have hall : (univ : Finset (Fin (2 * s))) = D1 ∪ D2 ∪ E := by
    ext k; simp only [D1, D2, E, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, true_iff]; cases S1 k <;> cases S2 k <;> simp
  have hcard : D1.card + D2.card + E.card = 2 * s := by
    have h2 : (D1 ∪ D2 ∪ E).card = 2 * s := by rw [← hall]; simp
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] at h2
    · exact h2
    · rw [Finset.disjoint_left]; intro k h h'; simp [D1, D2] at h h'; rw [h.1] at h'; simp at h'
    · rw [Finset.disjoint_left]; intro k h h'
      simp only [Finset.mem_union, D1, D2, E, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      rcases h with h | h <;> rw [h.1, h.2] at h' <;> simp at h'
  obtain ⟨N, hNE, hN⟩ := Finset.exists_subset_card_eq (s := E) (n := s - D1.card) (by omega)
  refine ⟨N, ?_, ?_⟩
  · have : (univ.filter fun k => (andn (S1 k) (S2 k) || ((S1 k == S2 k) && decide (k ∈ N))) =
        true) = D1 ∪ N := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, D1]
      constructor
      · intro hk
        cases h1 : S1 k <;> cases h2 : S2 k <;> simp_all [andn]
      · rintro (hk | hk)
        · simp [andn, hk.1, hk.2]
        · have := hNE hk; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [this, hk]
    rw [this, Finset.card_union_of_disjoint, hN]
    · omega
    · rw [Finset.disjoint_left]; intro k h h'
      have := hNE h'; simp [D1, E] at h this; rw [h.1, h.2] at this; simp at this
  · have : (univ.filter fun k => (andn (S2 k) (S1 k) || ((S1 k == S2 k) && decide (k ∈ N))) =
        true) = D2 ∪ N := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, D2]
      constructor
      · intro hk
        cases h1 : S1 k <;> cases h2 : S2 k <;> simp_all [andn]
      · rintro (hk | hk)
        · simp [andn, hk.1, hk.2]
        · have := hNE hk; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [this, hk]
    rw [this, Finset.card_union_of_disjoint, hN]
    · omega
    · rw [Finset.disjoint_left]; intro k h h'
      have := hNE h'; simp [D2, E] at h this; rw [h.1, h.2] at this; simp at this

variable {P}

/-- Values of the non-device variables on trial `k`, from a solution `u`. -/
def bv (u : V → ℕ) (s : ℕ) (k : ℕ) : CV P → Bool
  | Sum.inl _ => decide (k < s)
  | Sum.inr (Sum.inl (v, j)) => if j = 0 then decide (k < u v) else decide (k < s) && decide (k < u v)
  | Sum.inr (Sum.inr (Sum.inl (a, j))) =>
    let x := u (P.adds.get a).1
    let y := u (P.adds.get a).2.1
    let A := decide (k < x)
    let B := decide (x ≤ k ∧ k < x + y)
    if j = 0 then A else if j = 1 then B
    else if j = 2 then decide (k < s) && A else if j = 3 then decide (k < s) && B
    else if j = 4 then (decide (k < s) && A) || (decide (k < s) && B)
    else (decide (k < s) && A) && (decide (k < s) && B)
  | _ => false

/-- The trial assignments, given neutral sets `N`. -/
def tv (u : V → ℕ) (s : ℕ) (N : ED P → Finset (Fin (2 * s))) (k : Fin (2 * s)) : CV P → Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, j)))) =>
    let S1 := bv u s k (sig P d).1
    let S2 := bv u s k (sig P d).2
    let n := decide (k ∈ N d)
    if j = 0 then n else if j = 1 then andn S1 S2 else if j = 2 then andn S2 S1
    else if j = 3 then S1 == S2 else if j = 4 then (S1 == S2) && n
    else if j = 5 then andn S1 S2 || ((S1 == S2) && n)
    else andn S2 S1 || ((S1 == S2) && n)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
    andn (decide (k.val < s)) (bv (P := P) u s k (X (P := P) (P.fulls.get j)))
  | x => bv u s k x

lemma tv_sig (u : V → ℕ) (s : ℕ) (N : ED P → Finset (Fin (2 * s))) (k : Fin (2 * s))
    (d : ED P) : tv u s N k (sig P d).1 = bv u s k (sig P d).1 ∧
      tv u s N k (sig P d).2 = bv u s k (sig P d).2 := by
  rcases d with e | ⟨a, j⟩
  · simp [sig, tv, X]
  · simp only [sig]; split_ifs <;> simp [tv, X, aV]

lemma tv_eqns (u : V → ℕ) (s : ℕ) (N : ED P → Finset (Fin (2 * s))) (k : Fin (2 * s)) :
    (circ P).Eqns (tv u s N k) := by
  intro x g a b hx
  change gate P x = _ at hx
  rcases x with _ | ⟨v, j⟩ | ⟨ad, j⟩ | ⟨d, j⟩ | j
  · simp [gate] at hx
  · simp only [gate] at hx
    split_ifs at hx with hj
    have e := Option.some.inj hx
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    simp [tv, bv, cap, inp, hj]
  · simp only [gate] at hx
    split_ifs at hx with h2 h3 h4 h5 <;>
      (have e := Option.some.inj hx; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e) <;>
      subst_vars <;> simp [tv, bv, cap, aV]
  · simp only [gate] at hx
    obtain ⟨t1, t2⟩ := tv_sig u s N k d
    split_ifs at hx with h1 h2 h3 h4 h5 h6 <;>
      (have e := Option.some.inj hx; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e) <;>
      subst_vars <;> (try rw [t1]) <;> (try rw [t2]) <;> simp [tv, dV]
  · simp only [gate] at hx
    have e := Option.some.inj hx; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    simp [tv, cap, X, bv]

/-- **Completeness of the count circuit.**  Every natural solution at scale `s` is the count
vector of `2s` gate-consistent trials meeting every quota at scale `s`. -/
theorem circ_complete {s : ℕ} {u : V → ℕ} (hu : P.Sol s u) :
    ∃ τ : Fin (2 * s) → CV P → Bool, (∀ k, (circ P).Eqns (τ k)) ∧
      (∀ j, (univ.filter fun k => τ k (qout P j) = true).card = qh P j * s) ∧
      ∀ v, (univ.filter fun k => τ k (X v) = true).card = u v := by
  classical
  obtain ⟨⟨he, ha, hf, hz⟩, hb⟩ := hu
  have cX : ∀ v, (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (X v) = true).card
      = u v := by
    intro v
    have : (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (X v) = true) =
        univ.filter fun k : Fin (2 * s) => k.val < u v := by
      ext k; simp only [bv, X, Finset.mem_filter, Finset.mem_univ, true_and,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, Bool.and_eq_true, decide_eq_true_eq]
      have := (hb v).2; omega
    rw [this, card_lt (by have := (hb v).2; omega)]
  have cA : ∀ a : Fin P.adds.length,
      (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (aV a 2) = true).card =
        u (P.adds.get a).1 ∧
      (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (aV a 3) = true).card =
        u (P.adds.get a).2.1 ∧
      (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (aV a 4) = true).card =
        u (P.adds.get a).2.2 := by
    intro a
    have hsum := ha _ (List.mem_iff_get.2 ⟨a, rfl⟩)
    have hzb := (hb (P.adds.get a).2.2).2
    have hxb := (hb (P.adds.get a).1).2
    refine ⟨?_, ?_, ?_⟩
    · have : (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (aV a 2) = true) =
          univ.filter fun k : Fin (2 * s) => k.val < u (P.adds.get a).1 := by
        ext k; simp only [bv, aV, Finset.mem_filter, Finset.mem_univ, true_and]
        simp at hsum hzb hxb ⊢; omega
      rw [this, card_lt (by omega)]
    · have : (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (aV a 3) = true) =
          univ.filter fun k : Fin (2 * s) => u (P.adds.get a).1 ≤ k.val ∧
            k.val < u (P.adds.get a).1 + u (P.adds.get a).2.1 := by
        ext k; simp only [bv, aV, Finset.mem_filter, Finset.mem_univ, true_and]
        simp at hsum hzb hxb ⊢; omega
      rw [this, card_ico (by omega)]
    · have : (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (aV a 4) = true) =
          univ.filter fun k : Fin (2 * s) => k.val < u (P.adds.get a).2.2 := by
        ext k; simp only [bv, aV, Finset.mem_filter, Finset.mem_univ, true_and]
        simp at hsum hzb hxb ⊢; omega
      rw [this, card_lt (by omega)]
  have hdev : ∀ d : ED P,
      (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (sig P d).1 = true).card =
      (univ.filter fun k : Fin (2 * s) => bv (P := P) u s k (sig P d).2 = true).card := by
    rintro (e | ⟨a, j⟩)
    · have := (cX (P.eqs.get e).1).trans ((he _ (List.mem_iff_get.2 ⟨e, rfl⟩)).trans
        (cX (P.eqs.get e).2).symm)
      convert this using 3 <;> simp [sig]
    · obtain ⟨c2, c3, c4⟩ := cA a
      by_cases h0 : j = 0
      · have := (cX (P.adds.get a).1).trans c2.symm
        convert this using 3 <;> simp [sig, h0]
      · by_cases h1 : j = 1
        · have := (cX (P.adds.get a).2.1).trans c3.symm
          convert this using 3 <;> simp [sig, h1]
        · have := c4.trans (cX (P.adds.get a).2.2).symm
          convert this using 3 <;> simp [sig, h0, h1]
  choose N hN using fun d => neutral (fun k => bv (P := P) u s k (sig P d).1)
    (fun k => bv (P := P) u s k (sig P d).2) (hdev d)
  refine ⟨tv u s N, tv_eqns u s N, ?_, fun v => by
    rw [← cX v]; congr 1⟩
  rintro (_ | ⟨d, β⟩ | a | j | j)
  · simp only [qout, qh, one_mul, cap, tv, bv]
    simpa using card_lt (n := 2 * s) (t := s) (by omega)
  · cases β
    · simpa [qout, qh, tv, dV] using (hN d).2
    · simpa [qout, qh, tv, dV] using (hN d).1
  · rw [show qh P (Sum.inr (Sum.inr (Sum.inl a))) = 0 from rfl, zero_mul, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro k _
    simp [qout, tv, bv, aV]; omega
  · rw [show qh P (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = 0 from rfl, zero_mul,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    have := hf _ (List.mem_iff_get.2 ⟨j, rfl⟩)
    simp only [List.get_eq_getElem] at this
    simp [qout, tv, fo, bv, X, andn, this]
  · simp only [qout, qh, zero_mul]
    have := hz _ (List.mem_iff_get.2 ⟨j, rfl⟩)
    rw [← this, ← cX]; congr 1

end FracDenom.Count
