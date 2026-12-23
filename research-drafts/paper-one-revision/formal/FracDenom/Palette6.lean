/-
A bounded-palette lemma with six entries per table.

This uses the signal graph of `Signal.lean`.  Because conflicts may join any two tables, vertex tables
are linked to each other directly and never see a pair of colors.  So the three colors
need only be scrambled by the three *rotations* `c ↦ c + k`, not by all six permutations.
The rotation is then read off the color of the palette vertex `T`, so no palette table
is needed, and quotas in halves suffice.  Tables have six entries:

* vertex tables: each color twice;
* quota tables: label `(k, β)`, with `h` true and `2 - h` false entries per rotation `k`.

Conflicts: adjacent vertices with equal colors, including `D` and `T`; a quota table whose
rotation is not the color of `T`; a quota table whose output vertex is not colored `k`
(true) or is colored `k` (false).  Conditioning on `T` colored `0` gives a distribution on
satisfying assignments in which `out j` is true with probability `hq j / 2`; uniform
rotations go back.  The marked event is `T` colored `0` and the observation colored `0`.
-/
import FracDenom.Signal

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Palette6

open Signal

/-! ### Labels -/

/-- Labels: a color (or rotation) and a Boolean. -/
abbrev Λ6 := Fin 3 × Bool

/-- Vertex tables: each color twice. -/
def vlab6 (e : Fin 6) : Λ6 := (⟨e.val % 3, Nat.mod_lt _ (by norm_num)⟩, false)

/-- Quota tables of quota `h / 2`. -/
def qlab6 (h : ℕ) (e : Fin 6) : Λ6 := (⟨e.val / 2, by omega⟩, decide (e.val % 2 < h))

lemma card_vlab6_color : ∀ c : Fin 3, (univ.filter fun e => (vlab6 e).1 = c).card = 2 := by
  decide

lemma card_vlab6 : ∀ l : Λ6, (univ.filter fun e => vlab6 e = l).card =
    if l.2 = false then 2 else 0 := by decide

lemma card_qlab6_zero : ∀ h ≤ 2,
    (univ.filter fun e => (qlab6 h e).1 = 0 ∧ (qlab6 h e).2 = true).card = h := by
  intro h hh; interval_cases h <;> decide

lemma card_qlab6 : ∀ h ≤ 2, ∀ l : Λ6, (univ.filter fun e => qlab6 h e = l).card =
    if l.2 then h else 2 - h := by
  intro h hh; interval_cases h <;> decide

/-- One-time pad by rotations: every color is sent to every color by exactly one rotation. -/
lemma card_rot : ∀ c d : Fin 3, (univ.filter fun k : Fin 3 => c + k = d).card = 1 := by decide

lemma add_right_injective3 (k : Fin 3) : Function.Injective (fun c : Fin 3 => c + k) :=
  fun a b h => by simpa using h

/-! ### The system -/

section Construction

variable {Var Cl Cl₂ J : Type} [Fintype Var] [DecidableEq Var] [Fintype Cl] [DecidableEq Cl]
  [Fintype Cl₂] [DecidableEq Cl₂] [Fintype J] [DecidableEq J]
variable (lit : Cl → Fin 3 → Var × Bool) (lit₂ : Cl₂ → Fin 2 → Var × Bool) (out : J → Var)
  (hq : J → ℕ) (obs : Var)

/-- Edges of the signal graph, with the extra edge `D T`. -/
def E6 (x y : U Var Cl Cl₂) : Prop := E lit lit₂ x y ∨ (x = pal 2 ∧ y = pal 0)

lemma E6_ne {x y : U Var Cl Cl₂} (h : E6 lit lit₂ x y) : x ≠ y := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact E_ne lit lit₂ h
  · simp

/-- Tables: one per vertex and one per quota output. -/
abbrev Tab6 (Var Cl Cl₂ J : Type) := U Var Cl Cl₂ ⊕ J

instance : DecidableEq (Tab6 Var Cl Cl₂ J) := instDecidableEqSum

instance : Fintype (Tab6 Var Cl Cl₂ J) := instFintypeSum _ _

instance : Fintype (Tab6 Var Cl Cl₂ J → Λ6) := Pi.instFintype

open Classical in
/-- **The six-entry labeled system.** -/
noncomputable def system6 : LabeledSystem (Tab6 Var Cl Cl₂ J) 6 Λ6 where
  lab
    | Sum.inl _, e => vlab6 e
    | Sum.inr j, e => qlab6 (hq j) e
  bad
    | Sum.inl x, l, Sum.inl y, m => E6 lit lit₂ x y ∧ l.1 = m.1
    | Sum.inr j, l, Sum.inl x, m =>
        (x = pal 0 ∧ m.1 ≠ l.1) ∨
          (x = litV (out j, true) ∧ (if l.2 then m.1 ≠ l.1 else m.1 = l.1))
    | Sum.inr _, _, Sum.inr _, _ => False
    | Sum.inl _, _, Sum.inr _, _ => False
  dec _ _ _ _ := Classical.dec _

lemma system6_lab_inl (x : U Var Cl Cl₂) (e : Fin 6) :
    (system6 lit lit₂ out hq).lab (Sum.inl x) e = vlab6 e := rfl

lemma system6_lab_inr (j : J) (e : Fin 6) :
    (system6 lit lit₂ out hq).lab (Sum.inr j) e = qlab6 (hq j) e := rfl

/-- The marked label set: color (or rotation) `0`. -/
def S0 : Finset Λ6 := univ.filter fun l => l.1 = 0

/-- The palette vertex `T`. -/
abbrev tA6 : Tab6 Var Cl Cl₂ J := Sum.inl (pal 0)

/-- The observation vertex. -/
abbrev tB6 : Tab6 Var Cl Cl₂ J := Sum.inl (litV (obs, true))

/-! ### From feasible label distributions to trials -/

/-- The decoded assignment (meaningful when `T` is colored `0`). -/
def σ6 (ℓ : Tab6 Var Cl Cl₂ J → Λ6) (v : Var) : Bool := decide ((ℓ (Sum.inl (litV (v, true)))).1 = 0)

/-- The swap of colors `1` and `2`. -/
def sw : Fin 3 → Fin 3 := ![0, 2, 1]

lemma sw_injective : Function.Injective sw := by decide

variable {lit lit₂ out hq}

lemma decode6 {ℓ : Tab6 Var Cl Cl₂ J → Λ6} (hℓ : (system6 lit lit₂ out hq).Consistent ℓ)
    (hT : (ℓ (Sum.inl (pal 0))).1 = 0) :
    Sat lit lit₂ (σ6 ℓ) ∧ ∀ j, (ℓ (Sum.inr j)).1 = 0 ∧ σ6 ℓ (out j) = (ℓ (Sum.inr j)).2 := by
  set col : U Var Cl Cl₂ → Fin 3 := fun x => (ℓ (Sum.inl x)).1 with hcol
  have hE : ∀ x y, E6 lit lit₂ x y → col x ≠ col y := by
    intro x y hxy heq
    exact hℓ (Sum.inl x) (Sum.inl y) (by simpa using E6_ne lit lit₂ hxy) ⟨hxy, heq⟩
  have hD : col (pal 2) ≠ 0 := fun h => hE _ _ (Or.inr ⟨rfl, rfl⟩) (by rw [h]; exact hT.symm)
  -- normalize the palette
  let col' : U Var Cl Cl₂ → Fin 3 := fun x => if col (pal 2) = 2 then col x else sw (col x)
  have hinj : Function.Injective (fun c : Fin 3 => if col (pal 2) = 2 then c else sw c) := by
    split_ifs
    · exact fun a b h => h
    · exact sw_injective
  let col'' : U Var Cl Cl₂ → Fin 3 := Function.update col' (pal 1) 1
  have hp : Proper lit lit₂ col'' := by
    intro x y hxy heq
    obtain ⟨hx, hy⟩ := pal1_not_E lit lit₂ hxy
    simp only [col'', Function.update_of_ne hx, Function.update_of_ne hy] at heq
    exact hE x y (Or.inl hxy) (hinj heq)
  have hfix0 : col'' (pal 0) = 0 := by
    simp only [col'', col']
    rw [Function.update_of_ne (by simp)]
    have h0 : col (pal 0) = 0 := hT
    split_ifs <;> simp [h0, sw]
  have hfix1 : col'' (pal 1) = 1 := by simp [col'']
  have hfix2 : col'' (pal 2) = 2 := by
    simp only [col'', col']
    rw [Function.update_of_ne (by simp)]
    have : col (pal 2) = 1 ∨ col (pal 2) = 2 := by
      generalize col (pal 2) = c at hD ⊢; fin_cases c <;> simp_all
    rcases this with h1 | h2
    · rw [ite_eq_right (by rw [h1]; decide), h1]; rfl
    · rw [ite_eq_left h2, h2]
  have hfix : ∀ k, col'' (pal k) = k := by
    intro k
    fin_cases k
    · exact hfix0
    · exact hfix1
    · exact hfix2
  have hσ : ∀ v, σ6 ℓ v = decide (col'' (litV (v, true)) = 0) := by
    intro v
    have e : col'' (litV (v, true)) = col' (litV (v, true)) := Function.update_of_ne (by simp) _ _
    simp only [e, σ6, col']
    split_ifs
    · rfl
    · show decide (col (litV (v, true)) = 0) = decide (sw (col (litV (v, true))) = 0)
      generalize col (litV (v, true)) = c; fin_cases c <;> rfl
  have hsat : Sat lit lit₂ (σ6 ℓ) := by
    have := (sat_of_proper lit lit₂ hp hfix).1
    convert this using 1
    funext v; exact hσ v
  refine ⟨hsat, fun j => ?_⟩
  have hk : (ℓ (Sum.inr j)).1 = 0 := by
    by_contra hne
    exact hℓ (Sum.inr j) (Sum.inl (pal 0)) (by simp) (Or.inl ⟨rfl, by rw [hT]; exact Ne.symm hne⟩)
  refine ⟨hk, ?_⟩
  have hout := hℓ (Sum.inr j) (Sum.inl (litV (out j, true))) (by simp)
  simp only [σ6]
  cases hβ : (ℓ (Sum.inr j)).2
  · -- false: the output is not colored `k = 0`
    by_contra hc
    simp only [decide_eq_false_iff_not, not_not] at hc
    exact hout (Or.inr ⟨rfl, by rw [hβ, hk]; simpa using hc⟩)
  · by_contra hc
    simp only [decide_eq_true_eq] at hc
    exact hout (Or.inr ⟨rfl, by rw [hβ, hk]; simpa using hc⟩)

variable (lit lit₂ out hq)

/-- **Positivity direction (six entries).** -/
theorem trials6_of_feasible (hh : ∀ j, hq j ≤ 2) {ρ : (Tab6 Var Cl Cl₂ J → Λ6) → ℝ}
    (hρ : (system6 lit lit₂ out hq).Feasible ρ) :
    ∃ p : (Tab6 Var Cl Cl₂ J → Λ6) → ℝ, ∃ σ : (Tab6 Var Cl Cl₂ J → Λ6) → Var → Bool,
      (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ (∀ ω, p ω ≠ 0 → Sat lit lit₂ (σ ω)) ∧
      (∀ j, ∑ ω, p ω * ind (σ ω (out j)) = hq j / 2) ∧
      ∀ o : Var, ∑ ω, p ω * ind (σ ω o) = 3 * LabeledSystem.labelProb ρ tA6 (tB6 o) S0 S0 := by
  classical
  let p : (Tab6 Var Cl Cl₂ J → Λ6) → ℝ := fun ℓ => if (ℓ (Sum.inl (pal 0))).1 = 0 then 3 * ρ ℓ else 0
  have hcons : ∀ ℓ, ρ ℓ ≠ 0 → (system6 lit lit₂ out hq).Consistent ℓ := fun ℓ h => by
    by_contra hc; exact h (hρ.consistent ℓ hc)
  refine ⟨p, σ6, fun ℓ => ?_, ?_, fun ℓ hℓ => ?_, fun j => ?_, ?_⟩
  · simp only [p]; split_ifs
    · exact mul_nonneg (by norm_num) (hρ.nonneg ℓ)
    · exact le_refl _
  · have h : (∑ ℓ : Tab6 Var Cl Cl₂ J → Λ6, if (ℓ (Sum.inl (pal 0))).1 = 0 then ρ ℓ else 0) =
        ((univ.filter fun e => (vlab6 e).1 = 0).card : ℝ) / (6 : ℕ) :=
      sum_pred (system6 lit lit₂ out hq) hρ (Sum.inl (pal 0)) (fun l => l.1 = 0)
    rw [card_vlab6_color 0] at h
    have : ∑ ℓ, p ℓ = 3 * ∑ ℓ : Tab6 Var Cl Cl₂ J → Λ6,
        (if (ℓ (Sum.inl (pal 0))).1 = 0 then ρ ℓ else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hc : (ℓ (Sum.inl (pal 0))).1 = 0 <;> simp [p, hc]
    rw [this, h]; norm_num
  · have h0 : ρ ℓ ≠ 0 := fun h0 => hℓ (by simp [p, h0])
    have hT : (ℓ (Sum.inl (pal 0))).1 = 0 := by
      by_contra hc; exact hℓ (by simp [p, hc])
    exact (decode6 (hcons ℓ h0) hT).1
  · have h : (∑ ℓ : Tab6 Var Cl Cl₂ J → Λ6,
          if (ℓ (Sum.inr j)).1 = 0 ∧ (ℓ (Sum.inr j)).2 = true then ρ ℓ else 0) =
        ((univ.filter fun e => (qlab6 (hq j) e).1 = 0 ∧ (qlab6 (hq j) e).2 = true).card : ℝ) /
          (6 : ℕ) :=
      sum_pred (system6 lit lit₂ out hq) hρ (Sum.inr j) (fun l => l.1 = 0 ∧ l.2 = true)
    rw [card_qlab6_zero _ (hh j)] at h
    have : ∑ ℓ, p ℓ * ind (σ6 ℓ (out j)) = 3 * ∑ ℓ : Tab6 Var Cl Cl₂ J → Λ6,
        (if (ℓ (Sum.inr j)).1 = 0 ∧ (ℓ (Sum.inr j)).2 = true then ρ ℓ else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h0 : ρ ℓ = 0
      · simp [p, h0]
      · by_cases hT : (ℓ (Sum.inl (pal 0))).1 = 0
        · obtain ⟨-, hj⟩ := decode6 (hcons ℓ h0) hT
          obtain ⟨h1, h2⟩ := hj j
          simp only [p, ind, hT, h1, h2, ite_true, true_and]
          split_ifs <;> simp_all
        · have hk : (ℓ (Sum.inr j)).1 ≠ 0 := by
            intro hk
            exact hcons ℓ h0 (Sum.inr j) (Sum.inl (pal 0)) (by simp)
              (Or.inl ⟨rfl, by rw [hk]; exact hT⟩)
          simp [p, hT, hk]
    rw [this, h]; ring
  · intro obs
    unfold LabeledSystem.labelProb
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [p, ind, σ6, S0, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hT : (ℓ (Sum.inl (pal 0))).1 = 0
    · simp only [hT, ite_true, true_and]
      split_ifs <;> simp_all
    · simp [hT]

/-! ### From trials to feasible label distributions -/

section Encode

variable {Ω : Type} [Fintype Ω] (σ : Ω → Var → Bool)

/-- The label assignment of trial `ω` under rotation `k`. -/
def ℓOf6 (ω : Ω) (k : Fin 3) : Tab6 Var Cl Cl₂ J → Λ6
  | Sum.inl x => (colOf lit lit₂ (σ ω) x + k, false)
  | Sum.inr j => (k, σ ω (out j))

lemma consistent_ℓOf6 {ω : Ω} (hω : Sat lit lit₂ (σ ω)) (k : Fin 3) :
    (system6 lit lit₂ out hq).Consistent (ℓOf6 lit lit₂ out σ ω k) := by
  intro s t hst hbad
  rcases s with x | j <;> rcases t with y | j'
  · obtain ⟨hxy, heq⟩ := hbad
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact colOf_proper lit lit₂ hω x y hxy (add_right_injective3 k heq)
    · have : (2 : Fin 3) + k = 0 + k := heq
      exact absurd (add_right_injective3 k this) (by decide)
  · exact hbad
  · rcases hbad with ⟨rfl, hne⟩ | ⟨rfl, hc⟩
    · exact hne (by show (0 : Fin 3) + k = k; simp)
    · simp only [ℓOf6, colOf_litV] at hc
      cases hβ : σ ω (out j) <;> simp only [hβ] at hc <;> revert hc <;> fin_cases k <;> decide
  · exact hbad

end Encode

/-- **Existence direction (six entries).** -/
theorem feasible6_of_trials (hh : ∀ j, hq j ≤ 2) {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (σ : Ω → Var → Bool) (hp : ∀ ω, 0 ≤ p ω) (htot : ∑ ω, p ω = 1)
    (hsat : ∀ ω, p ω ≠ 0 → Sat lit lit₂ (σ ω))
    (hquota : ∀ j, ∑ ω, p ω * ind (σ ω (out j)) = hq j / 2) :
    ∃ ρ, (system6 lit lit₂ out hq).Feasible ρ ∧ ∀ obs : Var,
      3 * LabeledSystem.labelProb ρ tA6 (tB6 obs) S0 S0 = ∑ ω, p ω * ind (σ ω obs) := by
  classical
  let ρ : (Tab6 Var Cl Cl₂ J → Λ6) → ℝ := fun ℓ =>
    ∑ ω, ∑ k : Fin 3, if ℓ = ℓOf6 lit lit₂ out σ ω k then p ω / 3 else 0
  have hmix : ∀ g : (Tab6 Var Cl Cl₂ J → Λ6) → ℝ,
      ∑ ℓ, ρ ℓ * g ℓ = ∑ ω, ∑ k : Fin 3, p ω / 3 * g (ℓOf6 lit lit₂ out σ ω k) := by
    intro g
    simp only [ρ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp
  have hfilt : ∀ (P : (Tab6 Var Cl Cl₂ J → Λ6) → Prop) [DecidablePred P],
      ∑ ℓ ∈ univ.filter P, ρ ℓ = ∑ ω, ∑ k : Fin 3,
        p ω / 3 * (if P (ℓOf6 lit lit₂ out σ ω k) then 1 else 0) := by
    intro P _
    have := hmix (fun ℓ => if P ℓ then 1 else 0)
    rw [Finset.sum_filter, ← this]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp [mul_ite]
  have hsum3 : ∀ ω, ∑ k : Fin 3, p ω / 3 = p ω := fun ω => by simp; ring
  refine ⟨ρ, ⟨fun ℓ => ?_, fun ℓ hℓ => ?_, ?_, fun t l => ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact div_nonneg (hp ω) (by norm_num)
      · exact le_refl _
  · refine Finset.sum_eq_zero fun ω _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with he
    · by_contra hne
      have hpω : p ω ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
      exact hℓ (he ▸ consistent_ℓOf6 lit lit₂ out hq σ (hsat ω hpω) k)
    · rfl
  · have := hmix (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp_rw [hsum3]; exact htot
  · rw [hfilt (fun ℓ => ℓ t = l)]
    rcases t with x | j
    · have hk : ∀ ω, ∑ k : Fin 3, p ω / 3 * (if ℓOf6 lit lit₂ out σ ω k (Sum.inl x) = l then 1 else 0)
          = p ω / 3 * (if l.2 = false then 1 else 0) := by
        intro ω
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_boole]
        split_ifs with hl
        · have : (univ.filter fun k : Fin 3 => ℓOf6 lit lit₂ out σ ω k (Sum.inl x) = l) =
              univ.filter fun k => colOf lit lit₂ (σ ω) x + k = l.1 := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓOf6]
            obtain ⟨l1, l2⟩ := l
            simp only at hl; subst hl
            simp
          rw [this, card_rot]; norm_num
        · simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ h; apply hl; rw [← h]; rfl
      simp_rw [hk]
      rw [← Finset.sum_mul, ← Finset.sum_div, htot]
      have hm : (system6 lit lit₂ out hq).mult (Sum.inl x) l = if l.2 = false then 2 else 0 :=
        card_vlab6 l
      rw [hm]
      split_ifs <;> norm_num
    · have hk : ∀ ω, ∑ k : Fin 3, p ω / 3 * (if ℓOf6 lit lit₂ out σ ω k (Sum.inr j) = l then 1 else 0)
          = p ω / 3 * (if σ ω (out j) = l.2 then 1 else 0) := by
        intro ω
        rw [← Finset.mul_sum]
        congr 1
        obtain ⟨l1, l2⟩ := l
        simp only [ℓOf6, Prod.mk.injEq]
        rw [Finset.sum_eq_single l1]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      simp_rw [hk]
      have hm : (system6 lit lit₂ out hq).mult (Sum.inr j) l = if l.2 then hq j else 2 - hq j :=
        card_qlab6 _ (hh j) l
      rw [hm]
      have hj := hquota j
      by_cases hb : l.2 = true
      · simp only [hb, ite_true]
        have : ∑ ω, p ω / 3 * (if σ ω (out j) = true then 1 else 0) =
            (∑ ω, p ω * ind (σ ω (out j))) / 3 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [ind]; split_ifs <;> ring
        rw [this, hj]; ring
      · have hb' : l.2 = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ite_false]
        have : ∑ ω, p ω / 3 * (if σ ω (out j) = false then 1 else 0) =
            (∑ ω, p ω - ∑ ω, p ω * ind (σ ω (out j))) / 3 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [ind]; cases σ ω (out j) <;> simp
        rw [this, hj, htot, Nat.cast_sub (hh j)]; push_cast; ring
  · intro obs
    unfold LabeledSystem.labelProb
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single 0]
    · simp only [ℓOf6, S0, Finset.mem_filter, Finset.mem_univ, true_and, colOf_litV, ind,
        add_zero]
      cases σ ω obs <;> simp [colOf]
      ring
    · intro k _ hk
      have : ¬ ((colOf lit lit₂ (σ ω) (pal 0) + k) = 0) := by
        show ¬ ((0 : Fin 3) + k = 0); simpa using hk
      simp [ℓOf6, S0, this]
    · simp

/-! ### Links -/

/-- Index of the quota links. -/
abbrev QIdx6 (J : Type) := J ⊕ J

/-- The quota links: each quota table to `T` and to its output vertex. -/
def qlinkOf6 : QIdx6 J → Tab6 Var Cl Cl₂ J × Tab6 Var Cl Cl₂ J
  | Sum.inl j => (Sum.inr j, Sum.inl (pal 0))
  | Sum.inr j => (Sum.inr j, Sum.inl (litV (out j, true)))

/-- The links in one orientation. -/
noncomputable def linksBase6 : Finset (Tab6 Var Cl Cl₂ J × Tab6 Var Cl Cl₂ J) :=
  (edgesU lit lit₂).image (fun p => (Sum.inl p.1, Sum.inl p.2)) ∪ {(Sum.inl (pal 2), Sum.inl (pal 0))} ∪
    univ.image (qlinkOf6 (Var := Var) (Cl := Cl) (Cl₂ := Cl₂) out)

/-- All links, in both orientations. -/
noncomputable def links6 : Finset (Tab6 Var Cl Cl₂ J × Tab6 Var Cl Cl₂ J) :=
  linksBase6 lit lit₂ out ∪ (linksBase6 lit lit₂ out).image Prod.swap

lemma links6_cover : ∀ s l t m, s ≠ t → (system6 lit lit₂ out hq).bad s l t m →
    (s, t) ∈ links6 lit lit₂ out ∧ (t, s) ∈ links6 lit lit₂ out := by
  intro s l t m hst hbad
  suffices hb : (s, t) ∈ linksBase6 lit lit₂ out by
    unfold links6
    exact ⟨Finset.mem_union_left _ hb,
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, t), hb, rfl⟩)⟩
  rcases s with x | j <;> rcases t with y | j'
  · obtain ⟨hxy, -⟩ := hbad
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(x, y), mem_edgesU lit lit₂ hxy, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · exact absurd hbad id
  · apply Finset.mem_union_right
    rcases hbad with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Finset.mem_image.2 ⟨Sum.inl j, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨Sum.inr j, Finset.mem_univ _, rfl⟩
  · exact absurd hbad id

lemma card_links6 : (links6 lit lit₂ out).card ≤
    2 * (3 * Fintype.card Var + 11 * Fintype.card Cl + 5 * Fintype.card Cl₂ + 1 + 2 * Fintype.card J) := by
  have hb : (linksBase6 lit lit₂ out).card ≤
      3 * Fintype.card Var + 11 * Fintype.card Cl + 5 * Fintype.card Cl₂ + 1 + 2 * Fintype.card J := by
    unfold linksBase6
    refine (Finset.card_union_le _ _).trans ?_
    have e1 := (Finset.card_image_le (s := edgesU lit lit₂)
      (f := fun p => ((Sum.inl p.1 : Tab6 Var Cl Cl₂ J), (Sum.inl p.2 : Tab6 Var Cl Cl₂ J)))).trans
      (card_edgesU lit lit₂)
    have e2 : (univ.image (qlinkOf6 (Var := Var) (Cl := Cl) (Cl₂ := Cl₂) out)).card ≤ 2 * Fintype.card J := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      simp only [Finset.card_univ, Fintype.card_sum]; ring
    have e3 := Finset.card_union_le
      ((edgesU lit lit₂).image (fun p => ((Sum.inl p.1 : Tab6 Var Cl Cl₂ J), (Sum.inl p.2 : Tab6 Var Cl Cl₂ J))))
      {((Sum.inl (pal 2) : Tab6 Var Cl Cl₂ J), (Sum.inl (pal 0) : Tab6 Var Cl Cl₂ J))}
    rw [Finset.card_singleton] at e3
    omega
  unfold links6
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_image_le (s := linksBase6 lit lit₂ out) (f := Prod.swap)
  omega

end Construction

end FracDenom.Palette6
