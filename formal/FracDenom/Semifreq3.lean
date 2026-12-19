/-
The monoid corollary at base three.

The generator argument works with either singleton or paired marks.
The polytope of the
generators (`gA`, `gc`, `mem_gen_iff`, `int_gen_iff`) is the one of `Semifreq.lean`.
-/
import FracDenom.DirectPolytope
import FracDenom.Semifreq

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Base3

/-! ### The monoid of an integral coloring problem -/

section ColorMonoid

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (A₀ : Finset V)
  (B : Fin m → Finset V)

/-- Coordinates: the scale, the multiplicity of each vertex subset, and a slack per vertex. -/
abbrev CI (V : Type) := Unit ⊕ Finset V ⊕ V

/-- The linear conditions. -/
def CQ (y : CI V → ℕ) : Prop :=
  (∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → y (Sum.inr (Sum.inl I)) = 0) ∧
  ∑ I : Finset V, y (Sum.inr (Sum.inl I)) = 3 * y (Sum.inl ()) ∧
  ∀ v, ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), y (Sum.inr (Sum.inl I)) =
    y (Sum.inl ()) + y (Sum.inr (Sum.inr v))

lemma CQ_zero : CQ G 0 := by simp [CQ]

lemma CQ_add (x y : CI V → ℕ) (hx : CQ G x) (hy : CQ G y) : CQ G (x + y) := by
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hy
  refine ⟨fun I hI => by simp [a1 I hI, b1 I hI], ?_, fun v => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, a2, b2]; ring
  · simp only [Pi.add_apply, Finset.sum_add_distrib, a3, b3]; ring

lemma CQ_sub (x y : CI V → ℕ) (hx : CQ G x) (hy : CQ G y) (hle : y ≤ x) : CQ G (x - y) := by
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hy
  refine ⟨fun I hI => by simp [a1 I hI, b1 I hI], ?_, fun v => ?_⟩
  · simp only [Pi.sub_apply]
    rw [Finset.sum_tsub_distrib univ (f := fun I => x (Sum.inr (Sum.inl I)))
      (g := fun I => y (Sum.inr (Sum.inl I))) (fun I _ => hle _), a2, b2, Nat.mul_sub]
  · simp only [Pi.sub_apply]
    rw [Finset.sum_tsub_distrib _ (f := fun I => x (Sum.inr (Sum.inl I)))
      (g := fun I => y (Sum.inr (Sum.inl I))) (fun I _ => hle _), a3, b3]
    have h1 : y (Sum.inl ()) ≤ x (Sum.inl ()) := hle _
    have h2 : y (Sum.inr (Sum.inr v)) ≤ x (Sum.inr (Sum.inr v)) := hle _
    omega

/-- The degree-and-count map. -/
def cmap : (CI V → ℕ) →+ ℕ × (Fin m → ℕ) where
  toFun y := (y (Sum.inl ()), fun i =>
    ∑ I ∈ univ.filter (MeetsBoth A₀ (B i)), y (Sum.inr (Sum.inl I)))
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · rfl
    · simp [Finset.sum_add_distrib]

/-- **The monoid of degree-and-count vectors.** -/
def colorMonoid : AddSubmonoid (ℕ × (Fin m → ℕ)) :=
  (solMonoid (CQ G) (CQ_zero G) (CQ_add G)).map (cmap A₀ B)

theorem colorMonoid_fg : (colorMonoid G A₀ B).FG :=
  (solMonoid_fg _ _ _ (CQ_sub G)).map _

theorem mem_colorMonoid (p : ℕ × (Fin m → ℕ)) : p ∈ colorMonoid G A₀ B ↔
    ∃ lam : IntColoring G 3 p.1, ∀ i, intEvent lam.w A₀ (B i) = p.2 i := by
  classical
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (hy : CQ G y)
    refine ⟨⟨fun I => y (Sum.inr (Sum.inl I)), fun I hI => ?_, h2, fun v => ?_⟩, fun i => rfl⟩
    · by_contra h; exact hI (h1 I h)
    · simp only [cmap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [h3 v]; omega
  · rintro ⟨lam, hlam⟩
    let y : CI V → ℕ
      | Sum.inl _ => p.1
      | Sum.inr (Sum.inl I) => lam.w I
      | Sum.inr (Sum.inr v) => ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), lam.w I - p.1
    refine ⟨y, ⟨fun I hI => ?_, lam.total, fun v => ?_⟩, ?_⟩
    · by_contra h; exact hI (lam.indep I h)
    · have := lam.cover v; simp only [y]; omega
    · ext
      · rfl
      · simp only [cmap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, y]; exact hlam _

end ColorMonoid

/-! ### Corollary `semifreq` -/

section Zero

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The empty integral coloring at scale `0`. -/
def IntColoring.zero (G : SimpleGraph V) : IntColoring G 3 0 :=
  ⟨fun _ => 0, fun _ h => absurd rfl h, by simp, fun _ => Nat.zero_le _⟩

lemma IntColoring.w_zero (lam : IntColoring G 3 0) (I : Finset V) : lam.w I = 0 := by
  have h := lam.total
  rw [mul_zero] at h
  exact (Finset.sum_eq_zero_iff.1 h) I (Finset.mem_univ _)

lemma intEvent_zero (lam : IntColoring G 3 0) (A₀ B₀ : Finset V) : intEvent lam.w A₀ B₀ = 0 := by
  unfold intEvent; simp [IntColoring.w_zero]

end Zero

/-- A nonempty, positive-degree presentation of a graded count monoid. -/
structure Generators {m k : ℕ} (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (gen : Fin k → ℕ × (Fin m → ℕ)) : Prop where
  nonempty : Nonempty (Fin k)
  positive : ∀ j, 1 ≤ (gen j).1
  bounded : ∀ j i, (gen j).2 i ≤ (gen j).1
  mem : ∀ j, gen j ∈ S
  span : ∀ p, p ∈ S ↔ ∃ n : Fin k → ℕ, p = ∑ j, n j • gen j

theorem generators_of_fg {m : ℕ} (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (hbound : ∀ p ∈ S, ∀ i, p.2 i ≤ p.1) (hnz : ∃ p ∈ S, p ≠ 0) (hfg : S.FG) :
    ∃ (k : ℕ) (gen : Fin k → ℕ × (Fin m → ℕ)), Generators S gen := by
  classical
  obtain ⟨Sg, hcl, hfin⟩ := (AddSubmonoid.fg_iff S).1 hfg
  let F : Finset (ℕ × (Fin m → ℕ)) := hfin.toFinset.filter fun g => g.1 ≠ 0
  let k := F.card
  let gen : Fin k → ℕ × (Fin m → ℕ) := fun j => (F.equivFin.symm j).1
  have hgF : ∀ j, gen j ∈ F := fun j => (F.equivFin.symm j).2
  have hgS : ∀ j, gen j ∈ S := fun j => by
    have := hgF j
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset] at this
    rw [← hcl]; exact AddSubmonoid.subset_closure this.1
  have hd : ∀ j, 1 ≤ (gen j).1 := fun j => by
    have := hgF j
    simp only [F, Finset.mem_filter] at this
    omega
  have hu : ∀ j i, (gen j).2 i ≤ (gen j).1 := fun j i => hbound _ (hgS j) i
  -- members of `S` are combinations of the generators of positive degree
  have hchar : ∀ p, p ∈ S ↔ ∃ n : Fin k → ℕ, p = ∑ j, n j • gen j := by
    intro p
    constructor
    · intro hp
      rw [← hcl] at hp
      induction hp using AddSubmonoid.closure_induction with
      | mem g hg =>
        by_cases h0 : g.1 = 0
        · have hgS' : g ∈ S := by rw [← hcl]; exact AddSubmonoid.subset_closure hg
          have : g = 0 := by
            refine Prod.ext h0 (funext fun i => ?_)
            have := hbound g hgS' i
            simp only [Prod.snd_zero, Pi.zero_apply]; omega
          exact ⟨0, by simp [this]⟩
        · have hmem : g ∈ F := by
            simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hg, h0⟩
          refine ⟨Pi.single (F.equivFin ⟨g, hmem⟩) 1, ?_⟩
          rw [Finset.sum_eq_single (F.equivFin ⟨g, hmem⟩)]
          · simp [gen]
          · intro j _ hj; simp [hj]
          · simp
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨n, rfl⟩ := hx
        obtain ⟨n', rfl⟩ := hy
        exact ⟨n + n', by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro ⟨n, rfl⟩
      exact AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ (hgS j) _
  -- some generator has positive degree
  obtain ⟨j0⟩ : Nonempty (Fin k) := by
    obtain ⟨p, hp, hp0⟩ := hnz
    obtain ⟨n, rfl⟩ := (hchar p).1 hp
    by_contra h
    rw [not_nonempty_iff] at h
    exact hp0 (by simp)
  exact ⟨k,gen,⟨j0⟩,hd,hu,hgS,hchar⟩

namespace Generators
variable {m k : ℕ} {S : AddSubmonoid (ℕ × (Fin m → ℕ))}
    {gen : Fin k → ℕ × (Fin m → ℕ)}

theorem polytope (h : Generators S gen) :
    (∃ x, Poly.Mem (gA gen) gc x) ∧
    (∀ x, Poly.Mem (gA gen) gc x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) := by
  obtain ⟨⟨j0⟩,hd,hu,_,_⟩ := h
  -- the polytope
  have hbox : ∀ x, Poly.Mem (gA gen) gc x → ∀ col, 0 ≤ x col ∧ x col ≤ 1 := by
    intro x hx col
    obtain ⟨h1, h2, h3⟩ := (mem_gen_iff gen x).1 hx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) col
    · rw [h3 i]
      refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (h1 j), ?_⟩
      rw [← h2]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (h1 j)
      exact_mod_cast hu j i
    · refine ⟨h1 j, ?_⟩
      rw [← h2]
      calc x (Fin.natAdd m j) ≤ ((gen j).1 : ℝ) * x (Fin.natAdd m j) := by
            have : (1 : ℝ) ≤ (gen j).1 := by exact_mod_cast hd j
            nlinarith [h1 j]
        _ ≤ ∑ j, ((gen j).1 : ℝ) * x (Fin.natAdd m j) :=
            Finset.single_le_sum (f := fun j => ((gen j).1 : ℝ) * x (Fin.natAdd m j))
              (fun j _ => mul_nonneg (by positivity) (h1 j)) (Finset.mem_univ j)
  have hne : ∃ x, Poly.Mem (gA gen) gc x := by
    have hd0 : (0 : ℝ) < (gen j0).1 := by exact_mod_cast hd j0
    refine ⟨Fin.addCases (fun i => ((gen j0).2 i : ℝ) / (gen j0).1)
      (fun j => if j = j0 then 1 / ((gen j0).1 : ℝ) else 0), ?_⟩
    rw [mem_gen_iff]
    refine ⟨fun j => ?_, ?_, fun i => ?_⟩
    · simp only [Fin.addCases_right]; split_ifs <;> positivity
    · simp only [Fin.addCases_right, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]; field_simp
    · simp only [Fin.addCases_left, Fin.addCases_right, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]; field_simp
  exact ⟨hne,hbox⟩

/-- Forget the auxiliary generator counts, simultaneously at every fold. -/
theorem projection (h : Generators S gen)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A₀ : Finset V}
    {B : Fin (m+k) → Finset V} (hE : Exact (gA gen) gc G A₀ B)
    (p : ℕ × (Fin m → ℕ)) :
    p ∈ S ↔ ∃ lam : IntColoring G 3 p.1, ∀ i,
      intEvent lam.w A₀ (B (Fin.castAdd k i)) = p.2 i := by
  obtain ⟨_,hd,_,_,hchar⟩ := h
  have hint := hE.int
  rw [hchar p]
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hs : (∑ j, n j • gen j).1 = 0
    · rw [hs]
      refine ⟨IntColoring.zero G, fun i => ?_⟩
      rw [intEvent_zero, sum_smul_snd]
      rw [sum_smul_fst, Finset.sum_eq_zero_iff] at hs
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hs j (Finset.mem_univ _)
      have hj := hd j
      have : n j = 0 := by
        rcases Nat.eq_zero_or_pos (n j) with h | h
        · exact h
        · exfalso; have := Nat.mul_le_mul h hj; omega
      simp [this]
    · have hs1 : 1 ≤ (∑ j, n j • gen j).1 := by omega
      let z : Fin (m + k) → ℤ := Fin.addCases (fun i => ((∑ j, n j • gen j).2 i : ℤ))
        (fun j => (n j : ℤ))
      have hz1 : ∀ j, 0 ≤ z (Fin.natAdd m j) := fun j => by simp [z]
      have hz2 : ∑ j, ((gen j).1 : ℤ) * z (Fin.natAdd m j) = ((∑ j, n j • gen j).1 : ℕ) := by
        simp only [z, Fin.addCases_right]
        rw [sum_smul_fst]; push_cast
        exact Finset.sum_congr rfl fun j _ => by ring
      have hz3 : ∀ i, z (Fin.castAdd k i) = ∑ j, ((gen j).2 i : ℤ) * z (Fin.natAdd m j) := by
        intro i
        simp only [z, Fin.addCases_left, Fin.addCases_right]
        rw [sum_smul_snd]; push_cast
        exact Finset.sum_congr rfl fun j _ => by ring
      obtain ⟨lam, hlam⟩ := (hint _ hs1 z).2 ((int_gen_iff gen _ z).2 ⟨hz1, hz2, hz3⟩)
      refine ⟨lam, fun i => ?_⟩
      have := hlam (Fin.castAdd k i)
      simp only [z, Fin.addCases_left] at this
      exact_mod_cast this
  · rintro ⟨lam, hlam⟩
    rcases Nat.eq_zero_or_pos p.1 with hs | hs
    · -- scale zero
      refine ⟨0, ?_⟩
      have h0 : ∀ i, p.2 i = 0 := fun i => by
        rw [← hlam i]
        revert lam; rw [hs]; intro lam _; exact intEvent_zero lam _ _
      exact Prod.ext (by simp [hs]) (funext fun i => by simp [h0])
    · let z : Fin (m + k) → ℤ := fun col => (intEvent lam.w A₀ (B col) : ℤ)
      have hz := (int_gen_iff gen _ z).1 ((hint _ hs z).1 ⟨lam, fun _ => rfl⟩)
      obtain ⟨h1, h2, h3⟩ := hz
      refine ⟨fun j => (z (Fin.natAdd m j)).toNat, ?_⟩
      have hnat : ∀ j, (((z (Fin.natAdd m j)).toNat : ℕ) : ℤ) = z (Fin.natAdd m j) :=
        fun j => Int.toNat_of_nonneg (h1 j)
      refine Prod.ext ?_ (funext fun i => ?_)
      · rw [sum_smul_fst]
        have : ((∑ j, (z (Fin.natAdd m j)).toNat * (gen j).1 : ℕ) : ℤ) = p.1 := by
          push_cast; rw [← h2]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hnat j]; ring
        exact_mod_cast this.symm
      · rw [sum_smul_snd]
        have : ((∑ j, (z (Fin.natAdd m j)).toNat * (gen j).2 i : ℕ) : ℤ) = p.2 i := by
          push_cast
          rw [← hlam i]
          change _ = z (Fin.castAdd k i)
          rw [h3]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hnat j]; ring
        exact_mod_cast this.symm

end Generators

/-- Uniform availability of polytope models with a given mark size. -/
def Models (d : ℕ) : Prop :=
  ∀ {n : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin n → ℤ) (c : R → ℤ),
    (∃ x, Poly.Mem A c x) → (∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (a : Finset V)
      (b : Fin n → Finset V), Exact A c G a b ∧ DegLE G 4 ∧ a.card = d ∧
      ∀ i, (b i).card = d ∧ DegLE (joinAB G a (b i)) 4

/-- **The monoid corollary at base three.**  A monoid of vectors `(s, x)` with `x_i ≤ s` and a
nonzero element is finitely generated if and only if it is the set of degree-and-count vectors
of the integral optimal colorings of some graph with `χ_f = 3`, at every scale. -/
theorem semifreq_of_models {d : ℕ} (build : Models d) {m : ℕ} (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (hbound : ∀ p ∈ S, ∀ i, p.2 i ≤ p.1) (hnz : ∃ p ∈ S, p ≠ 0) :
    S.FG ↔ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin m → Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A₀.card = d ∧
      (∀ i, Disjoint A₀ (B i) ∧ (B i).card = d ∧ DegLE (joinAB G A₀ (B i)) 4) ∧
      ∀ p : ℕ × (Fin m → ℕ), p ∈ S ↔
        ∃ lam : IntColoring G 3 p.1, ∀ i, intEvent lam.w A₀ (B i) = p.2 i := by
  classical
  constructor
  swap
  · rintro ⟨V, _, _, G, A₀, B, -, -, -, -, hS⟩
    have : S = colorMonoid G A₀ B := by
      ext p; rw [hS p, mem_colorMonoid]
    rw [this]; exact colorMonoid_fg G A₀ B
  intro hfg
  obtain ⟨k,gen,hg⟩ := generators_of_fg S hbound hnz hfg
  obtain ⟨hne,hbox⟩ := hg.polytope
  obtain ⟨V, _, _, G, A₀, B, hE, hdeg, hAcard, hB⟩ := build (gA gen) gc hne hbox
  exact ⟨V, inferInstance, inferInstance, G, A₀, fun i => B (Fin.castAdd k i), hE.chi, hdeg, hAcard,
    fun i => ⟨hE.disj _, (hB _).1, (hB _).2⟩,hg.projection hE⟩

/-- Paired marks. -/
theorem semifreq3_degree4 {m : ℕ} (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (hbound : ∀ p ∈ S, ∀ i, p.2 i ≤ p.1) (hnz : ∃ p ∈ S, p ≠ 0) :
    S.FG ↔ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin m → Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A₀.card = 2 ∧
      (∀ i, Disjoint A₀ (B i) ∧ (B i).card = 2 ∧ DegLE (joinAB G A₀ (B i)) 4) ∧
      ∀ p : ℕ × (Fin m → ℕ), p ∈ S ↔
        ∃ lam : IntColoring G 3 p.1, ∀ i, intEvent lam.w A₀ (B i) = p.2 i := by
  refine semifreq_of_models ?_ S hbound hnz
  intro n R _ _ A c hne hbox
  obtain ⟨V,j,k,G,a,b,h,hd,ha,hb,-⟩ := polytope3_sparse4 A c hne hbox
  exact ⟨V,j,k,G,a,b,h,hd,ha,hb⟩

/-- Singleton marks. This includes the scale-zero fiber. -/
theorem semifreq3_singleton {m : ℕ} (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (hbound : ∀ p ∈ S, ∀ i, p.2 i ≤ p.1) (hnz : ∃ p ∈ S, p ≠ 0) :
    S.FG ↔ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin m → Finset V),
      fracChromaticNumber G = 3 ∧ DegLE G 4 ∧ A₀.card = 1 ∧
      (∀ i, Disjoint A₀ (B i) ∧ (B i).card = 1 ∧ DegLE (joinAB G A₀ (B i)) 4) ∧
      ∀ p : ℕ × (Fin m → ℕ), p ∈ S ↔
        ∃ lam : IntColoring G 3 p.1, ∀ i, intEvent lam.w A₀ (B i) = p.2 i := by
  refine semifreq_of_models ?_ S hbound hnz
  intro n R _ _ A c hne hbox
  obtain ⟨V,j,k,G,a,b,h,-⟩ := Direct.polytope3_carrySave4 A c hne hbox
  exact ⟨V,j,k,G,{a},fun i => {b i},h.exact,h.degree,card_singleton _,
    fun i => ⟨card_singleton _,h.joined i⟩⟩

/-- The earlier statement is the immediate degree-free corollary. -/
theorem semifreq3 {m : ℕ} (S : AddSubmonoid (ℕ × (Fin m → ℕ)))
    (hbound : ∀ p ∈ S, ∀ i, p.2 i ≤ p.1) (hnz : ∃ p ∈ S, p ≠ 0) :
    S.FG ↔ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin m → Finset V),
      fracChromaticNumber G = 3 ∧ (∀ i, Disjoint A₀ (B i)) ∧
      ∀ p : ℕ × (Fin m → ℕ), p ∈ S ↔
        ∃ lam : IntColoring G 3 p.1, ∀ i, intEvent lam.w A₀ (B i) = p.2 i := by
  constructor
  · intro h
    obtain ⟨V,i1,i2,G,A₀,B,hchi,_,_,hB,hS⟩ := (semifreq3_degree4 S hbound hnz).1 h
    exact ⟨V,i1,i2,G,A₀,B,hchi,fun i => (hB i).1,hS⟩
  · rintro ⟨V,_,_,G,A₀,B,_,_,hS⟩
    have : S = colorMonoid G A₀ B := by
      ext p; rw [hS p, mem_colorMonoid]
    rw [this]; exact colorMonoid_fg G A₀ B

end FracDenom.Base3
