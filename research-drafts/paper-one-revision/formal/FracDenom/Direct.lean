/-
Direct count equalities. Only the middle sector copies a class representative.
Thus the number of vertices before spreading is independent of the equality list.
-/
import FracDenom.Sectors

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors

variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
  [Fintype E] [DecidableEq E] (Y : Sys W C E)

def relation (x y : W) : Prop := ∃ e, Y.eqn e = (x,y)

/-- One representative per connected class of the equality relation. -/
noncomputable def rep (w : W) := (Quot.mk (relation Y) w).out

lemma rep_pair (e : E) : rep Y (Y.eqn e).1 = rep Y (Y.eqn e).2 :=
  congrArg Quot.out (Quot.sound (r := relation Y) ⟨e,rfl⟩)

lemma rep_idem (w : W) : rep Y (rep Y w) = rep Y w :=
  congrArg Quot.out (Quot.out_eq (Quot.mk (relation Y) w))

lemma rep_value {α : Type*} (f : W → α) (hf : ∀ e, f (Y.eqn e).1 = f (Y.eqn e).2)
    (w : W) : f (rep Y w) = f w := by
  have hd : ∀ a b, relation Y a b → f a = f b := by
    rintro a b ⟨e,h⟩
    simpa [h] using hf e
  exact congrArg (Quot.lift f hd) (Quot.out_eq (Quot.mk (relation Y) w))

/-- Retain the tables for wires and triples only. -/
def base : Sys W C Empty := ⟨Y.lit, Empty.elim⟩
abbrev T (W C : Type) := Tab W C Empty
abbrev V (W C : Type) := T W C × Fin 3

def extra (u v : V W C) : Prop :=
  ∃ x a, Forbid 1 (Sum.inl x, a) (Sum.inl (rep Y x), !a) u v

open Classical in
noncomputable def system : TableSystem (T W C) 3 where
  conflict u v := Conf (base Y) u v ∨ extra Y u v
  dec := fun _ _ => Classical.dec _

noncomputable abbrev graph := (system Y).graph

abbrev alpha : V W C := (anchor,0)
abbrev beta (w : W) : V W C := (row (Sum.inl w) false,1)

theorem card_vertices : Fintype.card (V W C) =
    3 + 6 * Fintype.card W + 3 * Fintype.card C := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_empty]
  ring

section Sound
variable {Y} {φ : T W C → Fin 3} {μ : (T W C → Fin 3) → ℝ}

lemma base_consistent (h : (system Y).Consistent φ) : (tabs (base Y)).Consistent φ :=
  fun s t hst hc => h s t hst (Or.inl hc)

lemma base_balanced (h : (system Y).Balanced μ) : (tabs (base Y)).Balanced μ :=
  ⟨h.nonneg, fun _ hn => h.consistent _ (fun hc => hn (base_consistent hc)), h.total,
    h.marginal⟩

lemma middle (h : (system Y).Consistent φ) (hr : φ anchor = 1) (w : W) :
    bit φ (Sum.inl w) = bit φ (Sum.inl (rep Y w)) := by
  by_contra hne
  let a := bit φ (Sum.inl w)
  have hb : bit φ (Sum.inl (rep Y w)) = !a := eq_not_of_not (Ne.symm hne)
  have hrow := row_val (base_consistent h)
  have h1 : φ (row (Sum.inl w) a) = 1 := by
    rw [hrow, hr]; exact (test_true _ _ _).2 rfl
  have h2 : φ (row (Sum.inl (rep Y w)) (!(!a))) = 1 + 1 := by
    rw [hrow, hr]; exact (test_true' _ _ _).2 hb
  have ht : (row (Sum.inl w) a : T W C) ≠ row (Sum.inl (rep Y w)) (!(!a)) := by
    intro he
    rw [he,h2] at h1
    exact (by decide : (1 : Fin 3) + 1 ≠ 1) h1
  exact h _ _ ht (Or.inr ⟨w,a,⟨Prod.ext rfl h1,Prod.ext rfl h2⟩⟩)

lemma mass_rep (h : (system Y).Balanced μ) (w : W) :
    mass μ (Sum.inl w) 0 = mass μ (Sum.inl (rep Y w)) 0 := by
  have h0 := base_balanced h
  rw [← mass_eq h0 _ 1, ← mass_eq h0 (Sum.inl (rep Y w)) 1]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hn : μ φ = 0
  · simp [hn]
  have hc : (system Y).Consistent φ := by
    by_contra hc; exact hn (h.consistent φ hc)
  by_cases hr : φ anchor = 1
  · rw [middle hc hr w]
  · simp [hr]

noncomputable def prob (μ : (T W C → Fin 3) → ℝ) (φ : T W C → Fin 3) : ℝ :=
  if φ anchor = 0 then 3 * μ φ else 0

def trial (φ : T W C → Fin 3) (w : W) := bit φ (Sum.inl w)

/-- Decode the anchor-zero rows, keeping their original multiplicities. -/
theorem sound (h : (system Y).Balanced μ) :
    Y.Meets (prob μ) trial ∧ ∀ w, TableSystem.eventProb μ anchor (row (Sum.inl w) false) {0} {1} =
      (∑ o ∈ univ.filter (fun o => trial o w = true), prob μ o) / 3 := by
  let p := fun φ : T W C → Fin 3 => if φ anchor = 0 then 3 * μ φ else 0
  let σ := fun (φ : T W C → Fin 3) (w : W) => bit φ (Sum.inl w)
  have hsum (w : W) : ∑ o ∈ univ.filter (fun o => σ o w = true), p o =
      3 * mass μ (Sum.inl w) 0 := by
    unfold mass
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h1 : φ anchor = 0 <;> by_cases h2 : bit φ (Sum.inl w) = true <;>
      simp [p,σ,h1,h2]
  change Y.Meets p σ ∧ ∀ w, TableSystem.eventProb μ anchor (row (Sum.inl w) false) {0} {1} =
      (∑ o ∈ univ.filter (fun o => σ o w = true), p o) / 3
  refine ⟨⟨fun φ => ?_, ?_, fun φ hn => ?_, fun e => ?_⟩, fun w => ?_⟩
  · unfold p; split_ifs
    · exact mul_nonneg (by norm_num) (h.nonneg φ)
    · exact le_rfl
  · unfold p
    rw [← Finset.sum_filter, ← Finset.mul_sum, h.marginal]; norm_num
  · have hr : φ anchor = 0 := by by_contra h1; exact hn (by simp [p,h1])
    have hn' : μ φ ≠ 0 := fun h2 => hn (by simp [p,h2])
    have hc : (system Y).Consistent φ := by by_contra h2; exact hn' (h.consistent φ h2)
    exact ok_sound (base_consistent hc) hr
  · rw [hsum, hsum, mass_rep h (Y.eqn e).1, mass_rep h (Y.eqn e).2, rep_pair]
  · rw [hsum]
    unfold TableSystem.eventProb mass
    rw [Finset.sum_filter, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h0 : μ φ = 0
    · simp [h0]
    have hc : (system Y).Consistent φ := by
      by_contra hc; exact h0 (h.consistent φ hc)
    have := val_true_iff (φ anchor) (bit φ (Sum.inl w))
    simp only [Finset.mem_singleton, row_val (base_consistent hc), this]
end Sound

section Complete

/-- Only sector one reads the class representative in a separate assignment. The selector always refers
to the original trial, including in that sector. -/
noncomputable def readBit (τ mid : W → Bool) (r : Fin 3) (w : W) :=
  if r = 1 then mid (rep Y w) else τ w

noncomputable def orient (τ mid : W → Bool) (r : Fin 3) : T W C → Fin 3
  | .inl _ => r
  | .inr (.inl (.inl w, a)) => val r (readBit Y τ mid r w) a
  | .inr (.inl (.inr e, _)) => Empty.elim e
  | .inr (.inr c) => idx Y τ c + r

lemma orient_forbid {τ mid : W → Bool} {r t : Fin 3} {l m : W × Bool}
    {u v : T W C} (h : Forbid t (up l) (up m) (u, orient Y τ mid r u) (v, orient Y τ mid r v)) :
    r = t ∧ readBit Y τ mid r l.1 = l.2 ∧ readBit Y τ mid r m.1 = m.2 := by
  obtain ⟨h1,h2⟩ := h
  rw [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl,h1⟩ := h1
  obtain ⟨rfl,h2⟩ := h2
  exact test_leak _ _ _ _ _ _ h1 h2

lemma orient_consistent {τ : W → Bool} (h : Y.Ok τ) (mid : W → Bool) (r : Fin 3) :
    (system Y).Consistent (orient Y τ mid r) := by
  intro s t _ hc
  rcases hc with hc | ⟨w,a,hf⟩
  · rcases hc with ⟨x,a,q,h1,h2⟩ | ⟨x,q,h1,h2⟩ | ⟨c,i,j,hij,hf⟩ |
      ⟨c,j,h1,h2⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · rcases x with w | e
      · rw [Prod.mk.injEq] at h1 h2
        obtain ⟨rfl,h1⟩ := h1
        obtain ⟨rfl,h2⟩ := h2
        subst h1
        exact val_ne_two _ _ _ h2
      · exact e.elim
    · rcases x with w | e
      · rw [Prod.mk.injEq] at h1 h2
        obtain ⟨rfl,h1⟩ := h1
        obtain ⟨rfl,h2⟩ := h2
        exact val_ne _ _ (h1.trans h2.symm)
      · exact e.elim
    · obtain ⟨rfl,h1,h2⟩ := orient_forbid Y hf
      exact hij (((idx_iff Y h c i).1 h1).symm.trans ((idx_iff Y h c j).1 h2))
    · rw [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl,h1⟩ := h1
      obtain ⟨rfl,h2⟩ := h2
      by_cases hr : r = 1
      · subst r
        exact (by decide : ∀ x a : Bool, val 1 x a ≠ 0) _ _ h2
      · change val r (readBit Y τ mid r (Y.lit c j).1) (!(Y.lit c j).2) = 0 at h2
        simp only [readBit,hr,↓reduceIte] at h2
        exact sel_leak r (idx Y τ c) j _ _ (idx_iff Y h c j) ⟨h1,h2⟩
    · exact e.elim
    · exact e.elim
  · obtain ⟨rfl,h1,h2⟩ := orient_forbid Y (l := (w,a)) (m := (rep Y w,!a)) hf
    have h1' : mid (rep Y w) = a := h1
    have h2' : mid (rep Y (rep Y w)) = !a := h2
    rw [rep_idem,h1'] at h2'
    cases a <;> simp at h2'

noncomputable abbrev lift (τ : W → Bool) := orient Y τ τ

lemma lift_consistent {τ : W → Bool} (h : Y.Ok τ) (r : Fin 3) :
    (system Y).Consistent (lift Y τ r) := orient_consistent Y h τ r

variable {Ω : Type} [Fintype Ω]

lemma lift_hit (p : Ω → ℝ) (σ : Ω → W → Bool)
    (hc : ∀ e, ∑ o ∈ univ.filter (fun o => σ o (Y.eqn e).1 = true), p o =
      ∑ o ∈ univ.filter (fun o => σ o (Y.eqn e).2 = true), p o) (t : T W C) (i : Fin 3) :
    ∑ q ∈ univ.filter (fun q : Ω × Fin 3 => lift Y (σ q.1) q.2 t = i), p q.1 = ∑ o, p o := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  have rot : ∀ j i : Fin 3, ∀ m : ℝ, (if j + 0 = i then m else 0) + (if j + 1 = i then m else 0)
      + (if j + 2 = i then m else 0) = m := by
    intro j i m; fin_cases j <;> fin_cases i <;> simp
  rcases t with _ | ⟨w | e, a⟩ | c
  · refine Finset.sum_congr rfl fun o _ => ?_
    have h : ∀ i : Fin 3, ∀ m : ℝ, (if (0 : Fin 3) = i then m else 0)
        + (if (1 : Fin 3) = i then m else 0) + (if (2 : Fin 3) = i then m else 0) = m := by
      intro i m; fin_cases i <;> simp
    exact h i (p o)
  · have hv : ∀ x y a : Bool, ∀ i : Fin 3, ∀ m : ℝ, (if val 0 x a = i then m else 0)
        + (if val 1 y a = i then m else 0) + (if val 2 x a = i then m else 0) =
        m + ((if val 1 true a = i then 1 else 0) - (if val 1 false a = i then 1 else 0)) *
          ((if y = true then m else 0) - (if x = true then m else 0)) := by
      intro x y a i m
      cases x <;> cases y <;> cases a <;> fin_cases i <;> simp [Sectors.val]
    have hl (o : Ω) :
        (if lift Y (σ o) 0 (row (Sum.inl w) a) = i then p o else 0)
        + (if lift Y (σ o) 1 (row (Sum.inl w) a) = i then p o else 0)
        + (if lift Y (σ o) 2 (row (Sum.inl w) a) = i then p o else 0) =
        p o + ((if val 1 true a = i then 1 else 0) - (if val 1 false a = i then 1 else 0)) *
          ((if σ o (rep Y w) = true then p o else 0)
            - (if σ o w = true then p o else 0)) := hv _ _ _ _ _
    have he := rep_value Y (fun v => ∑ o ∈ univ.filter (fun o => σ o v = true), p o) hc w
    rw [Finset.sum_congr rfl fun o _ => hl o, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, he]
    ring
  · exact e.elim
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
    intro y m; cases y <;> simp [Sectors.val]
  exact this _ _

/-- **Completeness over the reals.** -/
theorem complete {p : Ω → ℝ} {σ : Ω → W → Bool} (hm : Y.Meets p σ) :
    ∃ μ, (system Y).Balanced μ ∧ ∀ w,
      TableSystem.eventProb μ anchor (row (Sum.inl w) false) {0} {1} =
        (∑ o ∈ univ.filter (fun o => σ o w = true), p o) / 3 := by
  classical
  let F : Ω × Fin 3 → T W C → Fin 3 := fun q => lift Y (σ q.1) q.2
  have push : ∀ (P : (T W C → Fin 3) → Prop) [DecidablePred P],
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

/-- **Transfer of counts, real form.**  The event vectors of the colorings of weight three are
exactly the wire probabilities of the distributions satisfying the system. -/
theorem transfer_real (x : W → ℝ) :
    (∃ f : FracColoring (graph Y), f.weight = 3 ∧ ∀ w, eventMass f.w markA (markB w) = x w) ↔
      ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ ∧
        ∀ w, ∑ o ∈ univ.filter (fun o => σ o w = true), p o = x w := by
  constructor
  · rintro ⟨f, hf, hx⟩
    have hf' : f.weight = ((3 : ℕ) : ℝ) := by rw [hf]; norm_num
    obtain ⟨hm, he⟩ := sound ((system Y).balanced_of_optimal (by norm_num) f hf')
    refine ⟨(T W C → Fin 3), inferInstance, _, _, hm, fun w => ?_⟩
    rw [← hx w, (system Y).eventMass_eq_of_optimal (by norm_num) f hf', he w]
    push_cast; ring
  · rintro ⟨Ω, _, p, σ, hm, hx⟩
    obtain ⟨μ, hμ, he⟩ := complete Y hm
    refine ⟨(system Y).coloringOf hμ (by norm_num), ?_, fun w => ?_⟩
    · rw [TableSystem.coloringOf_weight]; norm_num
    · rw [TableSystem.coloringOf_eventMass, he w, hx w]; push_cast; ring

/-- A satisfiable system has `χ_f = 3`. -/
theorem chi_eq {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → W → Bool} (hm : Y.Meets p σ) :
    fracChromaticNumber (graph Y) = 3 := by
  obtain ⟨μ, hμ, -⟩ := complete Y hm
  have := (system Y).fracChromaticNumber_eq hμ (by norm_num)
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
  obtain ⟨l, hl⟩ := (system Y).intColoring_of_family (s := s)
    (fun q : Fin s × Fin 3 => lift Y (σ q.1) q.2)
    (fun q => lift_consistent Y (hok q.1) q.2) (fun t i => by exact_mod_cast hit t i)
    (by simp [mul_comm])
  exact ⟨l, fun w => by rw [hl]; exact_mod_cast hev w⟩

end FracDenom.Direct
