/-
Degree reduction by paths of copies (paper: proof of Lemma `boundedpalette`, "give each
incidence of each variable a separate variable table and link the copies in a path by
equality").

Here the step is generic.  Given a labeled table system `L` and a set `Lk` of ordered
pairs of tables containing every pair that carries a conflict, `split L Lk` replaces each
table `t` by a path of copies, one per link of `t`.  Consecutive copies must carry equal
labels, and each original link is moved to one copy at each end.  Then

* feasible label distributions of `L` and of `split L Lk` correspond, with the same marked
  probabilities (`feasible_split`, `feasible_unsplit`);
* `split L Lk` has at most `card T + card Lk` tables (`card_splitT_le`);
* an entry of copy `i` of `t` has at most `locDeg` neighbours (`neighbor_split_le`): `b - 1`
  inside its table, the entries with another label in each neighbouring copy, and the
  entries of the partner table in conflict with it.  In particular the degree is at most
  `4b - 3` (`degree_split_le`).
-/
import FracDenom.Labeled

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

/-- A degree bound for a graph on a finite type. -/
def DegLE {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop := ∀ x, (G.neighborSet x).ncard ≤ D

lemma ncard_le_finset {α : Type*} {s : Set α} {S : Finset α} (h : s ⊆ ↑S) : s.ncard ≤ S.card :=
  (Set.ncard_le_ncard h (Finset.finite_toSet S)).trans (Set.ncard_coe_finset S).le

lemma DegLE.mono {V : Type*} [Finite V] {G G' : SimpleGraph V} {D : ℕ} (h : G ≤ G')
    (hG' : DegLE G' D) : DegLE G D := fun x =>
  (Set.ncard_le_ncard (fun _ hy => h hy) (Set.toFinite _)).trans (hG' x)

lemma DegLE.of_le {V : Type*} {G : SimpleGraph V} {D D' : ℕ} (h : D ≤ D')
    (hG : DegLE G D) : DegLE G D' := fun x => (hG x).trans h

lemma DegLE.map {V W : Type*} [Finite V] {G : SimpleGraph V} {D : ℕ}
    (e : V ↪ W) (hG : DegLE G D) : DegLE (G.map e) D := by
  intro x
  by_cases hx : ∃ v, e v = x
  · obtain ⟨v, rfl⟩ := hx
    have : (G.map e).neighborSet (e v) ⊆ e '' G.neighborSet v := by
      intro y hy
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj] at hy
      obtain ⟨a, b, hab, ha, rfl⟩ := hy
      rw [e.injective ha] at hab
      exact ⟨b, hab, rfl⟩
    exact (Set.ncard_le_ncard this (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (hG v))
  · push Not at hx
    have : (G.map e).neighborSet x = ∅ := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨a, b, -, ha, -⟩
      exact hx a ha
    rw [this, Set.ncard_empty]; exact Nat.zero_le _

/-- Joining two vertex sets raises the maximum degree by at most the larger size. -/
lemma DegLE.join {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : ℕ}
    {A B : Finset V} (hAB : Disjoint A B) (hG : DegLE G D) :
    DegLE (FracDenom.joinAB G A B) (D + max A.card B.card) := by
  classical
  intro x
  have hsub : (FracDenom.joinAB G A B).neighborSet x ⊆
      G.neighborSet x ∪ ↑(if x ∈ A then B else ∅) ∪ ↑(if x ∈ B then A else ∅) := by
    intro y hy
    simp only [SimpleGraph.mem_neighborSet, joinAB_adj] at hy
    rcases hy with hy | ⟨-, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · left; left; exact hy
    · left; right; simp [hx, hy]
    · right; simp [hx, hy]
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  have u1 := Set.ncard_union_le (G.neighborSet x ∪ ↑(if x ∈ A then B else ∅))
    (↑(if x ∈ B then A else ∅) : Set V)
  have u2 := Set.ncard_union_le (G.neighborSet x) (↑(if x ∈ A then B else ∅) : Set V)
  rw [Set.ncard_coe_finset] at u1 u2
  have h1 := hG x
  have hm1 := le_max_left A.card B.card
  have hm2 := le_max_right A.card B.card
  by_cases hA : x ∈ A
  · have hB : x ∉ B := Finset.disjoint_left.1 hAB hA
    simp only [hA, hB, ite_true, ite_false, Finset.card_empty] at u1 u2 ⊢; omega
  · by_cases hB : x ∈ B <;> simp only [hA, hB, ite_true, ite_false, Finset.card_empty] at u1 u2 ⊢ <;>
      omega

namespace LabeledSystem

variable {T : Type} [Fintype T] [DecidableEq T] {b : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable (L : LabeledSystem T b Λ) (Lk : Finset (T × T))

/-- The tables linked to `t`. -/
def nb (t : T) : Finset T := (Lk.filter fun p => p.1 = t).image Prod.snd

/-- Number of copies of `t`. -/
def nCopies (t : T) : ℕ := max (nb Lk t).card 1

lemma nCopies_pos (t : T) : 0 < nCopies Lk t := by unfold nCopies; omega

/-- Tables of the split system: copies of the original tables. -/
abbrev SplitT := Σ t : T, Fin (nCopies Lk t)

instance : DecidableEq (SplitT Lk) := fun a b => instDecidableEqSigma a b

instance : Fintype (SplitT Lk) := Sigma.instFintype

/-- The copy of `t` that carries no link (or the first link). -/
def base (t : T) : SplitT Lk := ⟨t, ⟨0, nCopies_pos Lk t⟩⟩

/-- The table linked to copy `i` of `t`. -/
noncomputable def partner (t : T) (i : ℕ) : Option T :=
  if h : i < (nb Lk t).card then some ((nb Lk t).equivFin.symm ⟨i, h⟩ : T) else none

/-- The copy of `t` carrying the link to `s`. -/
noncomputable def port (t s : T) : ℕ :=
  if h : s ∈ nb Lk t then ((nb Lk t).equivFin ⟨s, h⟩).val else 0

lemma port_lt {t s : T} (h : s ∈ nb Lk t) : port Lk t s < nCopies Lk t := by
  unfold port nCopies; rw [dite_eq_left h]
  exact lt_of_lt_of_le ((nb Lk t).equivFin ⟨s, h⟩).isLt (le_max_left _ _)

lemma partner_port {t s : T} (h : s ∈ nb Lk t) : partner Lk t (port Lk t s) = some s := by
  unfold partner port
  rw [dite_eq_left h, dite_eq_left (((nb Lk t).equivFin ⟨s, h⟩).isLt)]
  simp

lemma of_partner {t s : T} {i : ℕ} (h : partner Lk t i = some s) :
    s ∈ nb Lk t ∧ port Lk t s = i := by
  unfold partner at h
  split_ifs at h with hi
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨Finset.coe_mem _, ?_⟩
  unfold port
  rw [dite_eq_left (Finset.coe_mem _)]
  simp

lemma mem_nb_of_mem {t s : T} (h : (t, s) ∈ Lk) : s ∈ nb Lk t := by
  unfold nb; exact Finset.mem_image.2 ⟨(t, s), by simp [h], rfl⟩

open Classical in
/-- **The split system.** -/
noncomputable def split : LabeledSystem (SplitT Lk) b Λ where
  lab x e := L.lab x.1 e
  bad x l y m :=
    (x.1 = y.1 ∧ (y.2.val = x.2.val + 1 ∨ x.2.val = y.2.val + 1) ∧ l ≠ m) ∨
      (x.1 ≠ y.1 ∧ partner Lk x.1 x.2 = some y.1 ∧ partner Lk y.1 y.2 = some x.1 ∧
        L.bad x.1 l y.1 m)
  dec _ _ _ _ := Classical.dec _

@[simp] lemma split_lab (x : SplitT Lk) (e : Fin b) : (L.split Lk).lab x e = L.lab x.1 e := rfl

/-- Duplicate a label assignment to all copies. -/
def dup (ℓ : T → Λ) : SplitT Lk → Λ := fun x => ℓ x.1

/-- Read a label assignment off the base copies. -/
def proj (ℓ' : SplitT Lk → Λ) : T → Λ := fun t => ℓ' (base Lk t)

variable {L Lk}

lemma copies_eq {ℓ' : SplitT Lk → Λ} (h : (L.split Lk).Consistent ℓ') (x : SplitT Lk) :
    ℓ' x = ℓ' (base Lk x.1) := by
  obtain ⟨t, i, hi⟩ := x
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    by_contra hne
    have hneq : (⟨t, ⟨k, by omega⟩⟩ : SplitT Lk) ≠ ⟨t, ⟨k + 1, hi⟩⟩ := by
      intro heq; simp [Fin.ext_iff] at heq
    exact h _ _ hneq (Or.inl ⟨rfl, Or.inl rfl, fun e => hne e.symm⟩)

lemma consistent_proj (hcov : ∀ s l t m, s ≠ t → L.bad s l t m → (s, t) ∈ Lk ∧ (t, s) ∈ Lk)
    {ℓ' : SplitT Lk → Λ} (h : (L.split Lk).Consistent ℓ') : L.Consistent (proj Lk ℓ') := by
  intro s t hst hbad
  obtain ⟨h1, h2⟩ := hcov s _ t _ hst hbad
  have hs := mem_nb_of_mem Lk h1
  have ht := mem_nb_of_mem Lk h2
  let x : SplitT Lk := ⟨s, ⟨port Lk s t, port_lt Lk hs⟩⟩
  let y : SplitT Lk := ⟨t, ⟨port Lk t s, port_lt Lk ht⟩⟩
  have hx : ℓ' x = proj Lk ℓ' s := copies_eq h x
  have hy : ℓ' y = proj Lk ℓ' t := copies_eq h y
  have hxy : x ≠ y := fun e => hst (congrArg Sigma.fst e)
  apply h x y hxy
  right
  refine ⟨hst, partner_port Lk hs, partner_port Lk ht, ?_⟩
  rw [hx, hy]; exact hbad

lemma consistent_dup {ℓ : T → Λ} (h : L.Consistent ℓ) : (L.split Lk).Consistent (dup Lk ℓ) := by
  intro x y hxy hbad
  rcases hbad with ⟨he, -, hne⟩ | ⟨hne, -, -, hb⟩
  · exact hne (by simp [dup, he])
  · exact h _ _ hne hb

/-! ### Transfer of feasible distributions -/

lemma sum_push {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) (ρ : α → ℝ)
    (g : β → ℝ) : ∑ y, (∑ x, if f x = y then ρ x else 0) * g y = ∑ x, ρ x * g (f x) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

lemma sum_filter_eq_sum_ind {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (ρ : α → ℝ) : ∑ x ∈ univ.filter P, ρ x = ∑ x, ρ x * (if P x then 1 else 0) := by
  rw [Finset.sum_filter]; simp

lemma mult_split (x : SplitT Lk) (l : Λ) : (L.split Lk).mult x l = L.mult x.1 l := rfl

/-- **Splitting preserves feasibility.** -/
theorem feasible_split {ρ : (T → Λ) → ℝ} (hρ : L.Feasible ρ) :
    (L.split Lk).Feasible (fun ℓ' => ∑ ℓ, if dup Lk ℓ = ℓ' then ρ ℓ else 0) := by
  classical
  refine ⟨fun ℓ' => Finset.sum_nonneg fun ℓ _ => ?_, fun ℓ' hℓ' => ?_, ?_, fun x l => ?_⟩
  · split_ifs
    · exact hρ.nonneg ℓ
    · exact le_refl _
  · refine Finset.sum_eq_zero fun ℓ _ => ?_
    split_ifs with he
    · by_contra h0
      exact hℓ' (he ▸ consistent_dup (by by_contra hc; exact h0 (hρ.consistent ℓ hc)))
    · rfl
  · have := sum_push (dup Lk) ρ (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hρ.total]
  · rw [sum_filter_eq_sum_ind, sum_push (dup Lk) ρ (fun ℓ' => if ℓ' x = l then 1 else 0),
      mult_split, ← hρ.marginal x.1 l, sum_filter_eq_sum_ind]
    rfl

/-- **Feasible distributions of the split system come from the original.** -/
theorem feasible_unsplit
    (hcov : ∀ s l t m, s ≠ t → L.bad s l t m → (s, t) ∈ Lk ∧ (t, s) ∈ Lk)
    {ρ' : (SplitT Lk → Λ) → ℝ} (hρ' : (L.split Lk).Feasible ρ') :
    L.Feasible (fun ℓ => ∑ ℓ', if proj Lk ℓ' = ℓ then ρ' ℓ' else 0) := by
  classical
  refine ⟨fun ℓ => Finset.sum_nonneg fun ℓ' _ => ?_, fun ℓ hℓ => ?_, ?_, fun t l => ?_⟩
  · split_ifs
    · exact hρ'.nonneg ℓ'
    · exact le_refl _
  · refine Finset.sum_eq_zero fun ℓ' _ => ?_
    split_ifs with he
    · by_contra h0
      exact hℓ (he ▸ consistent_proj hcov (by by_contra hc; exact h0 (hρ'.consistent ℓ' hc)))
    · rfl
  · have := sum_push (proj Lk) ρ' (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hρ'.total]
  · rw [sum_filter_eq_sum_ind, sum_push (proj Lk) ρ' (fun ℓ => if ℓ t = l then 1 else 0)]
    have := hρ'.marginal (base Lk t) l
    rw [sum_filter_eq_sum_ind, mult_split] at this
    exact this

lemma labelProb_split {ρ : (T → Λ) → ℝ} (tA tB : T) (SA SB : Finset Λ) :
    labelProb (fun ℓ' => ∑ ℓ, if dup Lk ℓ = ℓ' then ρ ℓ else 0) (base Lk tA) (base Lk tB) SA SB =
      labelProb ρ tA tB SA SB := by
  classical
  unfold labelProb
  rw [sum_filter_eq_sum_ind, sum_push (dup Lk) ρ
    (fun ℓ' => if ℓ' (base Lk tA) ∈ SA ∧ ℓ' (base Lk tB) ∈ SB then 1 else 0),
    sum_filter_eq_sum_ind]
  rfl

lemma labelProb_unsplit {ρ' : (SplitT Lk → Λ) → ℝ} (tA tB : T) (SA SB : Finset Λ) :
    labelProb (fun ℓ => ∑ ℓ', if proj Lk ℓ' = ℓ then ρ' ℓ' else 0) tA tB SA SB =
      labelProb ρ' (base Lk tA) (base Lk tB) SA SB := by
  classical
  unfold labelProb
  rw [sum_filter_eq_sum_ind, sum_push (proj Lk) ρ'
    (fun ℓ => if ℓ tA ∈ SA ∧ ℓ tB ∈ SB then 1 else 0), sum_filter_eq_sum_ind]
  rfl

/-! ### Size -/

variable (Lk)

theorem card_splitT_le : Fintype.card (SplitT Lk) ≤ Fintype.card T + Lk.card := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : ∀ t, nCopies Lk t ≤ 1 + (nb Lk t).card := fun t => by unfold nCopies; omega
  refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  gcongr
  calc ∑ t, (nb Lk t).card ≤ ∑ t, (Lk.filter fun p => p.1 = t).card :=
        Finset.sum_le_sum fun t _ => Finset.card_image_le
    _ = Lk.card := (Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)).symm

/-! ### Degree -/

variable (L)


/-- Number of entries of `t` whose label differs from that of `e`. -/
def dif (t : T) (e : Fin b) : ℕ := (univ.filter fun e' => L.lab t e' ≠ L.lab t e).card

open Classical in
/-- Number of entries of `s` in conflict (either way round) with entry `e` of `t`. -/
noncomputable def badCount (t : T) (e : Fin b) (s : T) : ℕ :=
  (univ.filter fun e' => L.bad t (L.lab t e) s (L.lab s e') ∨
    L.bad s (L.lab s e') t (L.lab t e)).card

/-- Number of neighbouring copies of copy `i` of `t`. -/
def eqNb (t : T) (i : ℕ) : ℕ :=
  (if i + 1 < nCopies Lk t then 1 else 0) + (if 0 < i then 1 else 0)

/-- The degree count of entry `e` of copy `i` of `t`: `b - 1` inside the table, the entries
with another label in each neighbouring copy, and the conflicting entries of the partner. -/
noncomputable def locDeg (t : T) (i : ℕ) (e : Fin b) : ℕ :=
  (b - 1) + eqNb Lk t i * L.dif t e +
    (match partner Lk t i with
     | none => 0
     | some s => L.badCount t e s)

/-- **Per-entry degree bound** for the split system. -/
theorem neighbor_split_le (x : SplitT Lk × Fin b) :
    ((L.split Lk).toTables.graph.neighborSet x).ncard ≤ L.locDeg Lk x.1.1 x.1.2.val x.2 := by
  classical
  obtain ⟨⟨t, i⟩, e⟩ := x
  let G := (L.split Lk).toTables.graph
  change (G.neighborSet _).ncard ≤ _
  let S1 : Finset (SplitT Lk × Fin b) := (univ.erase e).image fun e' => (⟨t, i⟩, e')
  let D : Finset (Fin b) := univ.filter fun e' => L.lab t e' ≠ L.lab t e
  let Sup : Finset (SplitT Lk × Fin b) :=
    if hk : i.val + 1 < nCopies Lk t then D.image fun e' => (⟨t, ⟨i.val + 1, hk⟩⟩, e') else ∅
  let Sdn : Finset (SplitT Lk × Fin b) :=
    if hk : 0 < i.val then D.image fun e' => (⟨t, ⟨i.val - 1, by omega⟩⟩, e') else ∅
  let S4 : Finset (SplitT Lk × Fin b) :=
    match partner Lk t i with
    | none => ∅
    | some s =>
      if hp : port Lk s t < nCopies Lk s then
        (univ.filter fun e' => L.bad t (L.lab t e) s (L.lab s e') ∨
          L.bad s (L.lab s e') t (L.lab t e)).image fun e' => (⟨s, ⟨port Lk s t, hp⟩⟩, e')
      else ∅
  have hsub : G.neighborSet (⟨t, i⟩, e) ⊆ ↑(S1 ∪ Sup ∪ Sdn ∪ S4) := by
    rintro ⟨⟨s, j⟩, e'⟩ hy
    simp only [SimpleGraph.mem_neighborSet, G, TableSystem.graph, SimpleGraph.fromRel_adj,
      toTables] at hy
    obtain ⟨hne, hrel⟩ := hy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    by_cases hst : (⟨t, i⟩ : SplitT Lk) = ⟨s, j⟩
    · left; left; left
      rw [← hst]
      refine Finset.mem_image.2 ⟨e', Finset.mem_erase.2 ⟨fun h => hne ?_, Finset.mem_univ _⟩, rfl⟩
      rw [h, hst]
    have key : (t = s ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1) ∧ L.lab t e ≠ L.lab s e') ∨
        (t ≠ s ∧ partner Lk t i = some s ∧ partner Lk s j = some t ∧
          (L.bad t (L.lab t e) s (L.lab s e') ∨ L.bad s (L.lab s e') t (L.lab t e))) := by
      rcases hrel with (h | ⟨-, h⟩) | (h | ⟨-, h⟩)
      · exact absurd h hst
      · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3, Or.inl h4⟩
      · exact absurd h.symm hst
      · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h1.symm, h2.symm, fun e => h3 e.symm⟩
        · exact Or.inr ⟨fun e => h1 e.symm, h3, h2, Or.inr h4⟩
    rcases key with ⟨rfl, hj, hl⟩ | ⟨-, hp1, hp2, hb⟩
    · rcases hj with hj | hj
      · left; left; right
        have hk : i.val + 1 < nCopies Lk t := by rw [← hj]; exact j.isLt
        simp only [Sup, dite_eq_left hk]
        exact Finset.mem_image.2 ⟨e', by simp [D, Ne.symm hl], by
          congr 2; exact Fin.ext hj.symm⟩
      · left; right
        have hk : 0 < i.val := by omega
        simp only [Sdn, dite_eq_left hk]
        exact Finset.mem_image.2 ⟨e', by simp [D, Ne.symm hl], by
          congr 2; exact Fin.ext (by simp only; omega)⟩
    · right
      obtain ⟨-, hport⟩ := of_partner Lk hp2
      have hk : port Lk s t < nCopies Lk s := by rw [hport]; exact j.isLt
      simp only [S4, hp1, dite_eq_left hk]
      exact Finset.mem_image.2 ⟨e', by simpa using hb, by congr 2; exact Fin.ext hport⟩
  have hS1 : S1.card ≤ b - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hSup : Sup.card ≤ (if i.val + 1 < nCopies Lk t then 1 else 0) * L.dif t e := by
    simp only [Sup]
    split_ifs
    · exact Finset.card_image_le.trans (by simp [dif, D])
    · simp
  have hSdn : Sdn.card ≤ (if 0 < i.val then 1 else 0) * L.dif t e := by
    simp only [Sdn]
    split_ifs
    · exact Finset.card_image_le.trans (by simp [dif, D])
    · simp
  have hS4 : S4.card ≤ (match partner Lk t i with
      | none => 0
      | some s => L.badCount t e s) := by
    simp only [S4]
    split
    · simp
    · split_ifs
      · refine Finset.card_image_le.trans ?_
        simp only [badCount]
        exact le_of_eq (by congr 1)
      · simp
  refine (ncard_le_finset hsub).trans ?_
  have u1 := Finset.card_union_le (S1 ∪ Sup ∪ Sdn) S4
  have u2 := Finset.card_union_le (S1 ∪ Sup) Sdn
  have u3 := Finset.card_union_le S1 Sup
  simp only [locDeg, eqNb, add_mul]
  omega

/-- A degree bound from per-entry counts. -/
theorem degree_split_of (D : ℕ)
    (hD : ∀ (t : T) (i : Fin (nCopies Lk t)) (e : Fin b), L.locDeg Lk t i.val e ≤ D) :
    DegLE (L.split Lk).toTables.graph D := fun x =>
  (L.neighbor_split_le Lk x).trans (hD _ _ _)


lemma dif_le (t : T) (e : Fin b) : L.dif t e ≤ b - 1 := by
  classical
  have : (univ.filter fun e' => L.lab t e' ≠ L.lab t e) ⊆ univ.erase e := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    exact Finset.mem_erase.2 ⟨fun h => he' (by rw [h]), Finset.mem_univ _⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma badCount_le (t : T) (e : Fin b) (s : T) : L.badCount t e s ≤ b := by
  classical
  unfold badCount
  exact (Finset.card_le_univ _).trans (by simp)

lemma eqNb_le (t : T) (i : ℕ) : eqNb Lk t i ≤ 2 := by unfold eqNb; split_ifs <;> omega

lemma eqNb_zero (t : T) : eqNb Lk t 0 ≤ 1 := by unfold eqNb; split_ifs <;> omega

/-- **Generic degree bound**: at most `4b - 3` (`b - 1` inside the table, at most `b - 1` in
each of two neighbouring copies, at most `b` in the partner). -/
theorem degree_split_le (hb : 0 < b) : DegLE (L.split Lk).toTables.graph (4 * b - 3) := by
  refine L.degree_split_of Lk _ fun t i e => ?_
  have h1 := L.dif_le t e
  have h2 := eqNb_le Lk t i.val
  have h3 : eqNb Lk t i.val * L.dif t e ≤ 2 * (b - 1) := Nat.mul_le_mul h2 h1
  unfold locDeg
  split
  · omega
  · have := L.badCount_le t e ‹_›; omega

end LabeledSystem

/-- Per-vertex form of `DegLE.join`. -/
lemma ncard_joinAB_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (x : V) :
    ((FracDenom.joinAB G A B).neighborSet x).ncard ≤
      (G.neighborSet x).ncard + (if x ∈ A then B.card else 0) + (if x ∈ B then A.card else 0) := by
  classical
  have hsub : (FracDenom.joinAB G A B).neighborSet x ⊆
      G.neighborSet x ∪ ↑(if x ∈ A then B else ∅) ∪ ↑(if x ∈ B then A else ∅) := by
    intro y hy
    simp only [SimpleGraph.mem_neighborSet, joinAB_adj] at hy
    rcases hy with hy | ⟨-, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · left; left; exact hy
    · left; right; simp [hx, hy]
    · right; simp [hx, hy]
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  have u1 := Set.ncard_union_le (G.neighborSet x ∪ ↑(if x ∈ A then B else ∅))
    (↑(if x ∈ B then A else ∅) : Set V)
  have u2 := Set.ncard_union_le (G.neighborSet x) (↑(if x ∈ A then B else ∅) : Set V)
  rw [Set.ncard_coe_finset] at u1 u2
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp only [hA, hB, ite_true, ite_false, Finset.card_empty, Finset.coe_empty]
      at u1 u2 ⊢ <;> omega

end FracDenom
