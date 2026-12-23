/-
Local weights on the bags of an elimination order are the marginals of a fractional coloring.

`Loc z` says that `z v`, a weight on the independent subsets of the bag of `v`, agrees with the
weight of its parent on the common part of the two bags, and covers `v`.  Restriction of a
fractional coloring gives such weights (`loc_restrict`).  Conversely the vertices are added in
order, each with the conditional distribution given the part of its bag already chosen
(`exists_coloring`).
-/
import FracDenom.Basic
import FracDenom.TreeDecomp

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Tree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum over the fibers of a map to sets. -/
lemma sum_fib {Ω : Type*} [Fintype Ω] (g : Ω → Finset V) (w : Ω → ℝ) (P : Finset V → Prop)
    [DecidablePred P] : ∑ S ∈ univ.filter P, ∑ o ∈ univ.filter (fun o => g o = S), w o =
      ∑ o ∈ univ.filter (fun o => P (g o)), w o := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun o => P (g o)) (t := univ.filter P)
    (g := g) (fun o ho => by simpa using ho)]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS := (Finset.mem_filter.1 hS).2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hS, h⟩, fun h => h.2⟩

variable (G : SimpleGraph V) (B : V → Finset V) (rk : V → ℕ) (par : V → V)

/-- The earlier part of a bag. -/
abbrev X (v : V) : Finset V := (B v).erase v

/-- Consistent local weights. -/
structure Loc (z : V → Finset V → ℝ) : Prop where
  nonneg : ∀ v S, 0 ≤ z v S
  supp : ∀ v S, z v S ≠ 0 → S ⊆ B v ∧ G.IsIndepSet (S : Set V)
  con : ∀ v, rk v ≠ 0 → ∀ U ⊆ X B v, ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), z v S =
    ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), z (par v) S
  cov : ∀ v, 1 ≤ ∑ S ∈ univ.filter (fun S => v ∈ S), z v S

variable {G B rk par}

/-- The marginals of a fractional coloring. -/
noncomputable def restrict (B : V → Finset V) (f : FracColoring G) (v : V) (S : Finset V) : ℝ :=
  ∑ I ∈ univ.filter (fun I => I ∩ B v = S), f.w I

lemma restrict_total (f : FracColoring G) (v : V) : ∑ S, restrict B f v S = f.weight := by
  have := sum_fib (fun I => I ∩ B v) f.w (fun _ => True)
  simpa [restrict, FracColoring.weight] using this

theorem loc_restrict (hmem : ∀ v, v ∈ B v) (hpar : ∀ v, rk v ≠ 0 → X B v ⊆ B (par v))
    (f : FracColoring G) : Loc G B rk par (restrict B f) := by
  refine ⟨fun v S => Finset.sum_nonneg fun I _ => f.nonneg I, fun v S h => ?_, fun v hv U _ => ?_,
    fun v => ?_⟩
  · obtain ⟨I, hI, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hI := (Finset.mem_filter.1 hI).2
    subst hI
    refine ⟨Finset.inter_subset_right, ?_⟩
    have hi : G.IsIndepSet (I : Set V) := by
      by_contra hc; exact hne (f.indep I hc)
    exact Set.Pairwise.mono (by simp) hi
  · unfold restrict
    rw [sum_fib (fun I => I ∩ B v) f.w (fun S => S ∩ X B v = U),
      sum_fib (fun I => I ∩ B (par v)) f.w (fun S => S ∩ X B v = U)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext I
    rw [Finset.mem_filter, Finset.mem_filter, Finset.inter_assoc, Finset.inter_assoc,
      Finset.inter_eq_right.2 (Finset.erase_subset v (B v)), Finset.inter_eq_right.2 (hpar v hv)]
  · unfold restrict
    rw [sum_fib (fun I => I ∩ B v) f.w (fun S => v ∈ S)]
    refine (f.cover v).trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
    ext I; simp [hmem v]

section Glue

variable {t : ℕ} (hE : Elim G t univ B rk)
include hE

/-- A set with given earlier part is that part, with or without the vertex. -/
lemma two_terms {z : V → Finset V → ℝ} (hz : Loc G B rk par z) (v : V) {U : Finset V}
    (hU : U ⊆ X B v) : ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), z v S =
      z v U + z v (insert v U) := by
  have hvU : v ∉ U := fun h => by simpa using hU h
  have hne : U ≠ insert v U := fun h => hvU (h ▸ Finset.mem_insert_self v U)
  rw [← Finset.sum_pair hne]
  symm
  refine Finset.sum_subset (fun S hS => ?_) fun S hS hnot => ?_
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.1 hS with rfl | hS
    · exact Finset.inter_eq_left.2 hU
    · rw [Finset.mem_singleton.1 hS, Finset.insert_inter_of_notMem (by simp),
        Finset.inter_eq_left.2 hU]
  · by_contra h0
    have hSB := (hz.supp v S h0).1
    have hS := (Finset.mem_filter.1 hS).2
    refine hnot ?_
    by_cases hv : v ∈ S
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_)
      rw [← hS]; ext x
      simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_erase]
      constructor
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hx, hxv, hSB hx⟩
      · rintro (rfl | hx); exacts [hv, hx.1]
    · refine Finset.mem_insert.2 (Or.inl ?_)
      rw [← hS]; ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun hx => ⟨hx, fun e => hv (e ▸ hx), hSB hx⟩, fun hx => hx.1⟩

/-- Random sets on the vertices of rank below `n` with the given marginals. -/
theorem glue {z : V → Finset V → ℝ} (hz : Loc G B rk par z)
    (hpar : ∀ v, rk v ≠ 0 → rk (par v) < rk v ∧ X B v ⊆ B (par v))
    {r : V} (hr : rk r = 0) : ∀ n, ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → Finset V),
      (∀ o, 0 ≤ p o) ∧ (∀ o, p o ≠ 0 → (∀ u ∈ σ o, rk u < n) ∧ G.IsIndepSet (σ o : Set V)) ∧
      (∀ w, rk w < n → ∀ S, ∑ o ∈ univ.filter (fun o => σ o ∩ B w = S), p o = z w S) ∧
      ∑ o, p o = ∑ S, z r S := by
  intro n
  induction n with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => ∑ S, z r S, fun _ => ∅,
      fun _ => Finset.sum_nonneg fun S _ => hz.nonneg r S, fun _ _ => ⟨by simp, by simp⟩,
      fun w hw => absurd hw (Nat.not_lt_zero _), by simp⟩
  | succ n ih =>
    obtain ⟨Ω, i1, p, σ, hp, hs, hm, ht⟩ := ih
    by_cases hex : ∃ v, rk v = n
    swap
    · have hlt : ∀ w, rk w < n + 1 → rk w < n := fun w hw => by
        have : rk w ≠ n := fun h => hex ⟨w, h⟩
        omega
      exact ⟨Ω, i1, p, σ, hp, fun o ho => ⟨fun u hu => Nat.lt_succ_of_lt ((hs o ho).1 u hu),
        (hs o ho).2⟩, fun w hw => hm w (hlt w hw), ht⟩
    obtain ⟨v, hv⟩ := hex
    let U : Ω → Finset V := fun o => σ o ∩ X B v
    let m : Finset V → ℝ := fun U => ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), z v S
    have hUX : ∀ o, U o ⊆ X B v := fun o => Finset.inter_subset_right
    -- the weight of each earlier part
    have hmU : ∀ U' ⊆ X B v, ∑ o ∈ univ.filter (fun o => U o = U'), p o = m U' := by
      intro U' hU'
      by_cases h0 : rk v = 0
      · have hX : X B v = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
          have := (hE.sub v (Finset.mem_univ _) u (Finset.mem_of_mem_erase hu)
            (Finset.ne_of_mem_erase hu)).2
          omega
        have hvr : v = r := hE.inj v (Finset.mem_univ _) r (Finset.mem_univ _) (h0.trans hr.symm)
        have hU0 : U' = ∅ := Finset.subset_empty.1 (hX ▸ hU')
        simp only [m, U, hX, hU0, Finset.inter_empty, Finset.filter_true]
        rw [ht, hvr]
      · obtain ⟨h1, h2⟩ := hpar v h0
        show _ = ∑ S ∈ univ.filter (fun S => S ∩ X B v = U'), z v S
        rw [hz.con v h0 U' hU', Finset.sum_congr rfl fun S _ => (hm (par v) (hv ▸ h1) S).symm,
          sum_fib (fun o => σ o ∩ B (par v)) p (fun S => S ∩ X B v = U')]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext o
        rw [Finset.mem_filter, Finset.mem_filter, Finset.inter_assoc,
          Finset.inter_eq_right.2 h2]
    have hm2 : ∀ U' ⊆ X B v, m U' = z v U' + z v (insert v U') := fun U' hU' =>
      two_terms hE hz v hU'
    have hp0 : ∀ o, m (U o) = 0 → p o = 0 := fun o h => by
      rw [← hmU _ (hUX o)] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun o _ => hp o).1 h o (by simp)
    let p' : Ω × Bool → ℝ := fun q =>
      p q.1 * (z v (if q.2 then insert v (U q.1) else U q.1) / m (U q.1))
    let σ' : Ω × Bool → Finset V := fun q => if q.2 then insert v (σ q.1) else σ q.1
    have hkey : ∀ o, p' (o, true) + p' (o, false) = p o := by
      intro o
      show p o * (z v (insert v (U o)) / m (U o)) + p o * (z v (U o) / m (U o)) = p o
      by_cases h : m (U o) = 0
      · rw [hp0 o h]; ring
      · rw [← mul_add, ← add_div, add_comm (z v (insert v (U o))), ← hm2 _ (hUX o), div_self h,
          mul_one]
    have hvσ : ∀ o, p o ≠ 0 → v ∉ σ o := fun o ho h => by
      have := (hs o ho).1 v h; omega
    have hnn : ∀ q, 0 ≤ p' q := fun q => mul_nonneg (hp _)
      (div_nonneg (hz.nonneg _ _) (Finset.sum_nonneg fun S _ => hz.nonneg _ _))
    have hXB : insert v (X B v) = B v := Finset.insert_erase (hE.mem v (Finset.mem_univ _))
    refine ⟨Ω × Bool, inferInstance, p', σ', hnn, ?_, ?_, ?_⟩
    · rintro ⟨o, b⟩ hq
      have hpo : p o ≠ 0 := left_ne_zero_of_mul hq
      have hzq := (div_ne_zero_iff.1 (right_ne_zero_of_mul hq)).1
      obtain ⟨h1, h2⟩ := hs o hpo
      cases b with
      | false => exact ⟨fun u hu => Nat.lt_succ_of_lt (h1 u hu), h2⟩
      | true =>
        refine ⟨fun u hu => ?_, ?_⟩
        · rcases Finset.mem_insert.1 (show u ∈ insert v (σ o) from hu) with rfl | hu
          · omega
          · exact Nat.lt_succ_of_lt (h1 u hu)
        · have hind := (hz.supp v _ hzq).2
          have hno : ∀ u ∈ σ o, ¬ G.Adj u v := by
            intro u hu huv
            have hlt : rk u < rk v := hv ▸ h1 u hu
            have huB := hE.adj u (Finset.mem_univ _) v (Finset.mem_univ _) huv hlt
            have huU : u ∈ U o := Finset.mem_inter.2 ⟨hu, Finset.mem_erase.2 ⟨huv.ne, huB⟩⟩
            exact hind (by simpa using Or.inr huU) (by simp) huv.ne huv
          show G.IsIndepSet ((insert v (σ o) : Finset V) : Set V)
          intro a ha0 b hb0 hab hadj
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha0) with rfl | ha
          · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb0) with rfl | hb
            · exact hab rfl
            · exact hno b hb hadj.symm
          · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb0) with rfl | hb
            · exact hno a ha hadj
            · exact h2 ha hb hab hadj
    · intro w hw S
      by_cases hwv : w = v
      · subst hwv
        -- the marginal of the new bag
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        have hcap : ∀ o, σ' (o, true) ∩ B w = insert w (U o) := fun o => by
          show insert w (σ o) ∩ B w = insert w (σ o ∩ X B w)
          conv_lhs => rw [← hXB]
          rw [← Finset.insert_inter_distrib]
        have hwU : ∀ o, w ∉ U o := fun o h => by simpa using hUX o h
        by_cases hSB : S ⊆ B w
        swap
        · have hz0 : z w S = 0 := by
            by_contra h; exact hSB (hz.supp w S h).1
          rw [hz0]
          refine Finset.sum_eq_zero fun o _ => ?_
          rw [ite_eq_right fun h => hSB (by rw [← h]; exact Finset.inter_subset_right),
            ite_eq_right fun h => hSB (by rw [← h]; exact Finset.inter_subset_right), add_zero]
        by_cases hwS : w ∈ S
        · have hT : S.erase w ⊆ X B w := Finset.erase_subset_erase w hSB
          have hterm : ∀ o, ((if σ' (o, true) ∩ B w = S then p' (o, true) else 0) +
              if σ' (o, false) ∩ B w = S then p' (o, false) else 0) =
              if U o = S.erase w then p o * (z w S / m (S.erase w)) else 0 := by
            intro o
            have h2 : (if σ' (o, false) ∩ B w = S then p' (o, false) else 0) = 0 := by
              split_ifs with h
              · have : w ∈ σ o := (Finset.mem_inter.1 (h ▸ hwS : w ∈ σ' (o, false) ∩ B w)).1
                have hp1 : p o = 0 := by by_contra hc; exact hvσ o hc this
                show p o * _ = 0
                rw [hp1, zero_mul]
              · rfl
            rw [h2, add_zero, hcap]
            by_cases h : U o = S.erase w
            · rw [ite_eq_left h, ite_eq_left (by rw [h, Finset.insert_erase hwS])]
              show p o * (z w (insert w (U o)) / m (U o)) = _
              rw [h, Finset.insert_erase hwS]
            · rw [ite_eq_right h, ite_eq_right fun h' => h (by
                rw [← h', Finset.erase_insert (hwU o)])]
          rw [Finset.sum_congr rfl fun o _ => hterm o, ← Finset.sum_filter, ← Finset.sum_mul,
            hmU _ hT]
          by_cases h0 : m (S.erase w) = 0
          · have h1 := hm2 _ hT
            rw [h0, Finset.insert_erase hwS] at h1
            have h2 := hz.nonneg w S
            have h3 := hz.nonneg w (S.erase w)
            rw [h0, zero_mul]; linarith
          · rw [mul_div_cancel₀ _ h0]
        · have hT : S ⊆ X B w := fun x hx => Finset.mem_erase.2 ⟨fun e => hwS (e ▸ hx), hSB hx⟩
          have hterm : ∀ o, ((if σ' (o, true) ∩ B w = S then p' (o, true) else 0) +
              if σ' (o, false) ∩ B w = S then p' (o, false) else 0) =
              if U o = S then p o * (z w S / m S) else 0 := by
            intro o
            rw [hcap, ite_eq_right fun h => hwS (by rw [← h]; exact Finset.mem_insert_self _ _), zero_add]
            by_cases hp1 : p o = 0
            · have : p' (o, false) = 0 := by show p o * _ = 0; rw [hp1, zero_mul]
              rw [this, hp1, zero_mul, ite_self, ite_self]
            · have hσ : σ' (o, false) ∩ B w = U o := by
                show σ o ∩ B w = σ o ∩ X B w
                conv_lhs => rw [← hXB, Finset.inter_insert_of_notMem (hvσ o hp1)]
              rw [hσ]
              by_cases h : U o = S
              · rw [ite_eq_left h, ite_eq_left h]
                show p o * (z w (U o) / m (U o)) = _
                rw [h]
              · rw [ite_eq_right h, ite_eq_right h]
          rw [Finset.sum_congr rfl fun o _ => hterm o, ← Finset.sum_filter, ← Finset.sum_mul,
            hmU _ hT]
          by_cases h0 : m S = 0
          · have h1 := hm2 _ hT
            rw [h0] at h1
            have h2 := hz.nonneg w S
            have h3 := hz.nonneg w (insert w S)
            rw [h0, zero_mul]; linarith
          · rw [mul_div_cancel₀ _ h0]
      · -- the older marginals are unchanged
        have hwn : rk w < n := by
          have : rk w ≠ n := fun h => hwv (hE.inj w (Finset.mem_univ _) v (Finset.mem_univ _)
            (h.trans hv.symm))
          omega
        have hvB : v ∉ B w := fun h => by
          have := (hE.sub w (Finset.mem_univ _) v h (Ne.symm hwv)).2
          omega
        rw [← hm w hwn S, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Fintype.sum_bool]
        have e1 : σ' (o, true) ∩ B w = σ o ∩ B w := Finset.insert_inter_of_notMem hvB
        have e2 : σ' (o, false) ∩ B w = σ o ∩ B w := rfl
        rw [e1, e2]
        by_cases h : σ o ∩ B w = S
        · simp only [ite_eq_left h]; exact hkey o
        · simp only [ite_eq_right h, add_zero]
    · rw [Fintype.sum_prod_type, ← ht]
      exact Finset.sum_congr rfl fun o _ => by rw [Fintype.sum_bool]; exact hkey o

/-- **Local weights extend to a fractional coloring** of weight the total at the first vertex. -/
theorem exists_coloring {z : V → Finset V → ℝ} (hz : Loc G B rk par z)
    (hpar : ∀ v, rk v ≠ 0 → rk (par v) < rk v ∧ X B v ⊆ B (par v))
    {r : V} (hr : rk r = 0) : ∃ f : FracColoring G, f.weight = ∑ S, z r S := by
  classical
  obtain ⟨Ω, _, p, σ, hp, hs, hm, ht⟩ := glue hE hz hpar hr (univ : Finset V).card
  refine ⟨⟨fun I => ∑ o ∈ univ.filter (fun o => σ o = I), p o,
    fun I => Finset.sum_nonneg fun o _ => hp o, fun I hI => ?_, fun v => ?_⟩, ?_⟩
  · refine Finset.sum_eq_zero fun o ho => ?_
    by_contra h
    exact hI ((Finset.mem_filter.1 ho).2 ▸ (hs o h).2)
  · rw [sum_fib σ p (fun I => v ∈ I)]
    refine (hz.cov v).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun S _ => (hm v (hE.rk_lt v (Finset.mem_univ _)) S).symm,
      sum_fib (fun o => σ o ∩ B v) p (fun S => v ∈ S)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext o; simp [hE.mem v (Finset.mem_univ _)]
  · have := sum_fib σ p (fun _ => True)
    rw [← ht]
    simpa [FracColoring.weight] using this

end Glue

end FracDenom.Tree
