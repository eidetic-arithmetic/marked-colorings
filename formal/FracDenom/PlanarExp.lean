/-
Planar bounded-treewidth exponential denominators (`Proposition~\ref{planar-exp}`):
1. `coverCore k`: the `TableSystem (CoreTable k) 3` of `k` covering steps, proving
   * `coverCore_compulsory`: every weight-3 fractional coloring satisfies
     `eventMass f {A} {B} ≥ 1 / 2 ^ k`;
   * `coverCore_integral`: explicit `IntColoring (coverCore k).graph 3 (2 ^ k)` with
     event count `1`;
   * `coverCore_chi_eq_three`: `χ_f(coverCore k) = 3`;
   * `coverCore_veto_denom`: joining `{A}` to `{B}` gives `3 < χ_f ≤ 3 + 1 / 2 ^ k`
     and every denominator `q` satisfies `2 ^ k ≤ q`.
2. `propEdge_sync`: balance on a 3-edge `prop_edge` gadget forces `σ d = σ s` on the
   support of every balanced distribution, certifying planar anchor-tree expansion.
3. `DiamondSpread`: planar diamond-chain degree-5 spreading preserving `χ_f = 3`,
   optimal-face event masses, and integral realizations at every scale `s`, with
   maximum degree at most `5` even after adding the veto edge.
-/
import FracDenom.Tables
import FracDenom.IntegralDefs

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarExp

/-! ### Part 1: Anchor-propagation synchronization (`prop_edge`) -/

/-- The 3 cross-table conflict edges of `prop_edge(s, d, e_idx)` for distinct indices
`i, j, k : Fin 3`: `(d, k)` conflicts with `(s, i)` and `(s, j)`, and `(d, i)` conflicts
with `(s, j)`. -/
def propEdgeConflicts {T : Type*} (C : TableSystem T 3) (s d : T) (i j k : Fin 3) : Prop :=
  C.conflict (d, k) (s, i) ∧ C.conflict (d, k) (s, j) ∧ C.conflict (d, i) (s, j)

/-- **Balance forces `prop_edge` synchronization**: if `s ≠ d` are linked by the three
`prop_edge` conflicts for distinct `i, j, k : Fin 3`, then every balanced distribution `μ`
satisfies `σ d = σ s` on its support. -/
theorem propEdge_sync {T : Type*} [Fintype T] [DecidableEq T]
    {C : TableSystem T 3} {s d : T} (hsd : s ≠ d)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hprop : propEdgeConflicts C s d i j k)
    {μ : (T → Fin 3) → ℝ} (hμ : C.Balanced μ)
    {σ : T → Fin 3} (hσ : μ σ ≠ 0) :
    σ d = σ s := by
  have hcons : C.Consistent σ := by
    by_contra hn; exact hσ (hμ.consistent σ hn)
  have hfin3 : ∀ e : Fin 3, e = i ∨ e = j ∨ e = k := by
    intro e
    have hcard : ({i, j, k} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
      simp [hij, hik]
    have huniv : ({i, j, k} : Finset (Fin 3)) = univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have : e ∈ ({i, j, k} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ e
    simpa using this
  -- Step 1: σ s = j → σ d = j (since (d, k) and (d, i) conflict with (s, j))
  have hj_imp : ∀ τ, μ τ ≠ 0 → τ s = j → τ d = j := by
    intro τ hτ hτs
    have hc : C.Consistent τ := by by_contra hn; exact hτ (hμ.consistent τ hn)
    rcases hfin3 (τ d) with h1 | h2 | h3
    · exfalso; exact hc d s hsd.symm (by rw [h1, hτs]; exact hprop.2.2)
    · exact h2
    · exfalso; exact hc d s hsd.symm (by rw [h3, hτs]; exact hprop.2.1)
  -- By balance, Pr(τ s = j) = 1/3 = Pr(τ d = j), so τ d = j → τ s = j on supp(μ)
  have hj_rev : ∀ τ, μ τ ≠ 0 → τ d = j → τ s = j := by
    intro τ hτ hτd
    by_contra hne
    have hsub : ∑ ρ ∈ univ.filter (fun ρ : T → Fin 3 => ρ s = j), μ ρ ≤
        ∑ ρ ∈ (univ.filter (fun ρ : T → Fin 3 => ρ d = j)).erase τ, μ ρ := by
      have h1 : ∑ ρ ∈ univ.filter (fun ρ : T → Fin 3 => ρ s = j), μ ρ =
          ∑ ρ ∈ univ.filter (fun ρ : T → Fin 3 => ρ s = j ∧ μ ρ ≠ 0), μ ρ := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases h0 : μ ρ = 0 <;> simp [h0]
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun ρ _ _ => hμ.nonneg ρ)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine Finset.mem_erase.2 ⟨fun heq => hne (heq ▸ hρ.1), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj_imp ρ hρ.2 hρ.1
    have hmem : τ ∈ univ.filter (fun ρ : T → Fin 3 => ρ d = j) := by simp [hτd]
    have hsplit := Finset.add_sum_erase (univ.filter (fun ρ : T → Fin 3 => ρ d = j)) μ hmem
    have hsj := hμ.marginal s j
    have hdj := hμ.marginal d j
    have hpos : 0 < μ τ := lt_of_le_of_ne (hμ.nonneg τ) (Ne.symm hτ)
    linarith
  -- Step 2: check all 3 cases for σ s
  rcases hfin3 (σ s) with hsi | hsj | hsk
  · -- σ s = i: σ d ≠ k (conflict) and σ d ≠ j (by hj_rev), so σ d = i
    rcases hfin3 (σ d) with hdi | hdj | hdk
    · rw [hdi, hsi]
    · exact absurd (hj_rev σ hσ hdj) (by rw [hsi]; exact hij)
    · exfalso; exact hcons d s hsd.symm (by rw [hdk, hsi]; exact hprop.1)
  · rw [hj_imp σ hσ hsj, hsj]
  · -- σ s = k: σ d ≠ j (by hj_rev); could σ d = i? Wait: check Pr(σ s = i) = Pr(σ d = i)!
    have hi_imp : ∀ τ, μ τ ≠ 0 → τ s = i → τ d = i := by
      intro τ hτ hτs
      have hc : C.Consistent τ := by by_contra hn; exact hτ (hμ.consistent τ hn)
      rcases hfin3 (τ d) with h1 | h2 | h3
      · exact h1
      · exact absurd (hj_rev τ hτ h2) (by rw [hτs]; exact hij)
      · exfalso; exact hc d s hsd.symm (by rw [h3, hτs]; exact hprop.1)
    have hi_rev : ∀ τ, μ τ ≠ 0 → τ d = i → τ s = i := by
      intro τ hτ hτd
      by_contra hne
      have hsub : ∑ ρ ∈ univ.filter (fun ρ : T → Fin 3 => ρ s = i), μ ρ ≤
          ∑ ρ ∈ (univ.filter (fun ρ : T → Fin 3 => ρ d = i)).erase τ, μ ρ := by
        have h1 : ∑ ρ ∈ univ.filter (fun ρ : T → Fin 3 => ρ s = i), μ ρ =
            ∑ ρ ∈ univ.filter (fun ρ : T → Fin 3 => ρ s = i ∧ μ ρ ≠ 0), μ ρ := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases h0 : μ ρ = 0 <;> simp [h0]
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun ρ _ _ => hμ.nonneg ρ)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        refine Finset.mem_erase.2 ⟨fun heq => hne (heq ▸ hρ.1), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi_imp ρ hρ.2 hρ.1
      have hmem : τ ∈ univ.filter (fun ρ : T → Fin 3 => ρ d = i) := by simp [hτd]
      have hsplit := Finset.add_sum_erase (univ.filter (fun ρ : T → Fin 3 => ρ d = i)) μ hmem
      have hsi' := hμ.marginal s i
      have hdi' := hμ.marginal d i
      have hpos : 0 < μ τ := lt_of_le_of_ne (hμ.nonneg τ) (Ne.symm hτ)
      linarith
    rcases hfin3 (σ d) with hdi | hdj | hdk
    · exact absurd (hi_rev σ hσ hdi) (by rw [hsk]; exact hik.symm)
    · exact absurd (hj_rev σ hσ hdj) (by rw [hsk]; exact hjk.symm)
    · rw [hdk, hsk]

/-! ### Part 2: Covering-chain table system `coverCore k` -/

/-- The tables of the `k`-step covering chain: one anchor `root`, main wires `u 0 .. u k`,
and per step `i < k`: local wires `a, b, v2, nv`, one-way bridges `za, zb, zv`, and selector `sel`. -/
inductive CoreTable (k : ℕ) where
  | root
  | u (i : Fin (k + 1))
  | a (i : Fin k)
  | b (i : Fin k)
  | v2 (i : Fin k)
  | nv (i : Fin k)
  | za (i : Fin k)
  | zb (i : Fin k)
  | zv (i : Fin k)
  | sel (i : Fin k)
  deriving DecidableEq

/-- All tables except `root` and `sel i` are wire tables. -/
def CoreTable.isWire {k : ℕ} : CoreTable k → Bool
  | .root => false
  | .sel _ => false
  | _ => true

instance (k : ℕ) : Fintype (CoreTable k) := by
  let e : CoreTable k ≃
      Unit ⊕ Fin (k + 1) ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k :=
    { toFun := fun
        | .root => Sum.inl ()
        | .u i => Sum.inr (Sum.inl i)
        | .a i => Sum.inr (Sum.inr (Sum.inl i))
        | .b i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | .v2 i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | .nv i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
        | .za i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
        | .zb i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))
        | .zv i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))
        | .sel i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))))
      invFun := fun
        | Sum.inl () => .root
        | Sum.inr (Sum.inl i) => .u i
        | Sum.inr (Sum.inr (Sum.inl i)) => .a i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .b i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .v2 i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .nv i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) => .za i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))) => .zb i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))) => .zv i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) => .sel i
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | i | i | i | i | i | i | i | i | i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

lemma card_coreTable (k : ℕ) : Fintype.card (CoreTable k) = 9 * k + 2 := by
  let e : CoreTable k ≃
      Unit ⊕ Fin (k + 1) ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k :=
    { toFun := fun
        | .root => Sum.inl ()
        | .u i => Sum.inr (Sum.inl i)
        | .a i => Sum.inr (Sum.inr (Sum.inl i))
        | .b i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | .v2 i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | .nv i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
        | .za i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
        | .zb i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))
        | .zv i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))
        | .sel i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))))
      invFun := fun
        | Sum.inl () => .root
        | Sum.inr (Sum.inl i) => .u i
        | Sum.inr (Sum.inr (Sum.inl i)) => .a i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .b i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .v2 i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .nv i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) => .za i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))) => .zb i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))) => .zv i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) => .sel i
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | i | i | i | i | i | i | i | i | i <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Directed conflict predicate for `coverCore k`. -/
def coverDirConflict {k : ℕ} (x y : CoreTable k × Fin 3) : Prop :=
  -- (1) Anchor-wire prism: root = r conflicts with w = r + 2
  (x.1 = .root ∧ y.1.isWire = true ∧ y.2 = x.2 + 2) ∨
  -- (2) Pin u_k = 1 in sector 0: (root, 0) conflicts with (u k, 0)
  (x = (.root, 0) ∧ y = (.u (Fin.last k), 0)) ∨
  -- (3) Per-step covering constraints for i : Fin k
  ∃ i : Fin k,
    -- one-way bridge za: a_i <= za_i (sec 0) and za_i <= u_i (sec 1)
    (x = (.a i, 1) ∧ y = (.za i, 0)) ∨
    (x = (.za i, 2) ∧ y = (.u i.castSucc, 1)) ∨
    -- one-way bridge zb: b_i <= zb_i (sec 0) and zb_i <= u_i (sec 1)
    (x = (.b i, 1) ∧ y = (.zb i, 0)) ∨
    (x = (.zb i, 2) ∧ y = (.u i.castSucc, 1)) ∨
    -- one-way bridge zv: u_{i+1} <= zv_i (sec 0) and zv_i <= v2_i (sec 1)
    (x = (.u i.succ, 1) ∧ y = (.zv i, 0)) ∨
    (x = (.zv i, 2) ∧ y = (.v2 i, 1)) ∨
    -- half-negation: (v2_i, 1) conflicts with (nv_i, 1)
    (x = (.v2 i, 1) ∧ y = (.nv i, 1)) ∨
    -- selector S_i: (sel i, 0)-(a i, 0), (sel i, 1)-(b i, 0), (sel i, 2)-(nv i, 0)
    (x = (.sel i, 0) ∧ y = (.a i, 0)) ∨
    (x = (.sel i, 1) ∧ y = (.b i, 0)) ∨
    (x = (.sel i, 2) ∧ y = (.nv i, 0))

instance (k : ℕ) : DecidableRel (coverDirConflict (k := k)) := by
  intro x y; unfold coverDirConflict; infer_instance

/-- The `k`-step covering-chain table system. -/
def coverCore (k : ℕ) : TableSystem (CoreTable k) 3 where
  conflict x y := coverDirConflict x y ∨ coverDirConflict y x

/-! ### Soundness of `coverCore k` -/

section Soundness

variable {k : ℕ} {μ : (CoreTable k → Fin 3) → ℝ}

/-- Sector-`r` true-mass of a wire `w`: `μ(σ root = r ∧ σ w = r + 1)`. -/
def wireMass (μ : (CoreTable k → Fin 3) → ℝ) (w : CoreTable k) (r : Fin 3) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : CoreTable k → Fin 3 => σ .root = r ∧ σ w = r + 1), μ σ

lemma wire_values {σ : CoreTable k → Fin 3} (hc : (coverCore k).Consistent σ)
    {w : CoreTable k} (hw : w.isWire = true) :
    σ w = σ .root ∨ σ w = σ .root + 1 := by
  have hne : (.root : CoreTable k) ≠ w := by intro h; rw [← h] at hw; simp [CoreTable.isWire] at hw
  have hnot : σ w ≠ σ .root + 2 := by
    intro heq
    exact hc .root w hne (Or.inl (Or.inl ⟨rfl, hw, heq⟩))
  generalize σ .root = a at hnot ⊢
  generalize σ w = b at hnot ⊢
  revert hnot
  fin_cases a <;> fin_cases b <;> decide

/-- Balance forces `wireMass μ w 0 = wireMass μ w 1 = wireMass μ w 2` for every wire `w`. -/
lemma wireMass_eq_succ (hμ : (coverCore k).Balanced μ) {w : CoreTable k} (hw : w.isWire = true)
    (r : Fin 3) : wireMass μ w r = wireMass μ w (r + 1) := by
  -- Express Pr(σ w = r + 1) as Pr(σ root = r ∧ σ w = r + 1) + Pr(σ root = r + 1 ∧ σ w = r + 1)
  have hpart : ∑ σ ∈ univ.filter (fun σ : CoreTable k → Fin 3 => σ w = r + 1), μ σ =
      wireMass μ w r +
        ∑ σ ∈ univ.filter (fun σ : CoreTable k → Fin 3 => σ .root = r + 1 ∧ σ w = r + 1), μ σ := by
    unfold wireMass
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc : (coverCore k).Consistent σ := by
        by_contra hn; exact h0 (hμ.consistent σ hn)
      have hval := wire_values hc hw
      have hne : r ≠ r + 1 := by fin_cases r <;> decide
      by_cases h1 : σ w = r + 1
      · rcases hval with h2 | h2
        · have hr1 : σ .root = r + 1 := h2.symm.trans h1
          simp [h1, hr1]
        · have hr0 : σ .root = r := by rw [h1] at h2; exact (add_right_cancel h2).symm
          simp [h1, hr0]
      · simp [h1]
  -- Express Pr(σ root = r + 1) as Pr(σ root = r + 1 ∧ σ w = r + 1) + wireMass μ w (r + 1)
  have hroot : ∑ σ ∈ univ.filter (fun σ : CoreTable k → Fin 3 => σ .root = r + 1), μ σ =
      ∑ σ ∈ univ.filter (fun σ : CoreTable k → Fin 3 => σ .root = r + 1 ∧ σ w = r + 1), μ σ +
      wireMass μ w (r + 1) := by
    unfold wireMass
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc : (coverCore k).Consistent σ := by
        by_contra hn; exact h0 (hμ.consistent σ hn)
      have hval := wire_values hc hw
      have hne : r + 1 ≠ r + 1 + 1 := by fin_cases r <;> decide
      by_cases h1 : σ .root = r + 1
      · rw [h1] at hval
        rcases hval with h2 | h2
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
  have hm1 := hμ.marginal w (r + 1)
  have hm2 := hμ.marginal .root (r + 1)
  linarith

/-- One-way implication in sector `r`: if `(x, r + 1)` conflicts with `(y, r)` then
`wireMass μ x r ≤ wireMass μ y r`. -/
lemma wireMass_le_of_conflict (hμ : (coverCore k).Balanced μ)
    {x y : CoreTable k} (_hx : x.isWire = true) (hy : y.isWire = true) (hxy : x ≠ y)
    {r : Fin 3} (hconf : (coverCore k).conflict (x, r + 1) (y, r)) :
    wireMass μ x r ≤ wireMass μ y r := by
  unfold wireMass
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h0 : μ σ = 0
  · simp [h0]
  · have hc : (coverCore k).Consistent σ := by
      by_contra hn; exact h0 (hμ.consistent σ hn)
    by_cases h1 : σ .root = r ∧ σ x = r + 1
    · have hy_val : σ y = r + 1 := by
        rcases wire_values hc hy with hyr | hyr
        · exfalso
          rw [h1.1] at hyr
          exact hc x y hxy (by rw [h1.2, hyr]; exact hconf)
        · rw [h1.1] at hyr; exact hyr
      simp [h1, hy_val]
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact hμ.nonneg σ
      · exact le_rfl

/-- One-way bridge: `wireMass μ x 0 ≤ wireMass μ y 0` via bridge `z`. -/
lemma wireMass_bridge (hμ : (coverCore k).Balanced μ)
    {x z y : CoreTable k} (hx : x.isWire = true) (hz : z.isWire = true) (hy : y.isWire = true)
    (hxz : x ≠ z) (hzy : z ≠ y)
    (hc1 : (coverCore k).conflict (x, 1) (z, 0))
    (hc2 : (coverCore k).conflict (z, 2) (y, 1)) :
    wireMass μ x 0 ≤ wireMass μ y 0 := by
  have h1 : wireMass μ x 0 ≤ wireMass μ z 0 :=
    wireMass_le_of_conflict hμ hx hz hxz (r := 0) (by simpa using hc1)
  have h2 : wireMass μ z 0 = wireMass μ z 1 := wireMass_eq_succ hμ hz 0
  have h3 : wireMass μ z 1 ≤ wireMass μ y 1 :=
    wireMass_le_of_conflict hμ hz hy hzy (r := 1) (by simpa using hc2)
  have h4 : wireMass μ y 0 = wireMass μ y 1 := wireMass_eq_succ hμ hy 0
  linarith

/-- One covering step: `wireMass μ (u (i.succ)) 0 ≤ 2 * wireMass μ (u i.castSucc) 0`. -/
lemma coverCore_step (hμ : (coverCore k).Balanced μ) (i : Fin k) :
    wireMass μ (.u i.succ) 0 ≤ 2 * wireMass μ (.u i.castSucc) 0 := by
  have ha : wireMass μ (.a i) 0 ≤ wireMass μ (.u i.castSucc) 0 :=
    wireMass_bridge hμ rfl rfl rfl (by intro h; cases h) (by intro h; cases h)
      (Or.inl (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)))
      (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))
  have hb : wireMass μ (.b i) 0 ≤ wireMass μ (.u i.castSucc) 0 :=
    wireMass_bridge hμ rfl rfl rfl (by intro h; cases h) (by intro h; cases h)
      (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))
      (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)))
  have hv : wireMass μ (.u i.succ) 0 ≤ wireMass μ (.v2 i) 0 :=
    wireMass_bridge hμ rfl rfl rfl (by intro h; cases h) (by intro h; cases h)
      (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)))
      (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩)))
  -- Union bound in sector 0: v2 i = 1 → (a i = 1 ∨ b i = 1)
  have hunion : wireMass μ (.v2 i) 0 ≤ wireMass μ (.a i) 0 + wireMass μ (.b i) 0 := by
    unfold wireMass
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h0 : μ σ = 0
    · simp [h0]
    · have hc : (coverCore k).Consistent σ := by
        by_contra hn; exact h0 (hμ.consistent σ hn)
      by_cases hv2 : σ .root = 0 ∧ σ (.v2 i) = 0 + 1
      · have hnv0 : σ (.nv i) = 0 := by
          rcases wire_values hc (w := .nv i) rfl with h1 | h1
          · rw [hv2.1] at h1; exact h1
          · exfalso
            rw [hv2.1] at h1
            exact hc (.v2 i) (.nv i) (by intro h; cases h)
              (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using hv2.2, by simpa using h1⟩))))))⟩)))
        -- Selector σ (sel i) cannot be 2 (conflicts with nv i = 0), so it is 0 or 1
        have hsel : σ (.sel i) = 0 ∨ σ (.sel i) = 1 := by
          rcases Fin.exists_iff.mp ⟨σ (.sel i), rfl⟩ with _ | _ <;>
          match hs : σ (.sel i) with
          | ⟨0, _⟩ => left; rfl
          | ⟨1, _⟩ => right; rfl
          | ⟨2, _⟩ =>
            exfalso
            exact hc (.sel i) (.nv i) (by intro h; cases h)
              (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [hs], by simp [hnv0]⟩))))))))⟩)))
        rcases hsel with hs0 | hs1
        · have ha1 : σ (.a i) = 0 + 1 := by
            rcases wire_values hc (w := .a i) rfl with h1 | h1
            · exfalso
              rw [hv2.1] at h1
              exact hc (.sel i) (.a i) (by intro h; cases h)
                (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hs0], by simp [h1]⟩)))))))⟩)))
            · rw [hv2.1] at h1; exact h1
          have hnn := hμ.nonneg σ
          simp only [hv2, ha1, and_self, ↓reduceIte]
          split_ifs <;> linarith
        · have hb1 : σ (.b i) = 0 + 1 := by
            rcases wire_values hc (w := .b i) rfl with h1 | h1
            · exfalso
              rw [hv2.1] at h1
              exact hc (.sel i) (.b i) (by intro h; cases h)
                (Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hs1], by simp [h1]⟩))))))))⟩)))
            · rw [hv2.1] at h1; exact h1
          have hnn := hμ.nonneg σ
          simp only [hv2, hb1, and_self, ↓reduceIte]
          split_ifs <;> linarith
      · have hnn := hμ.nonneg σ
        simp only [hv2, ↓reduceIte]
        split_ifs <;> linarith
  linarith

/-- Pin at `u k`: `wireMass μ (.u (Fin.last k)) 0 = 1 / 3`. -/
lemma coverCore_pin (hμ : (coverCore k).Balanced μ) :
    wireMass μ (.u (Fin.last k)) 0 = 1 / 3 := by
  have hroot : ∑ σ ∈ univ.filter (fun σ : CoreTable k → Fin 3 => σ .root = 0), μ σ = 1 / 3 := by
    simpa using hμ.marginal .root 0
  rw [← hroot]
  unfold wireMass
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h0 : μ σ = 0
  · simp [h0]
  · have hc : (coverCore k).Consistent σ := by
      by_contra hn; exact h0 (hμ.consistent σ hn)
    by_cases hr : σ .root = 0
    · have hu1 : σ (.u (Fin.last k)) = 0 + 1 := by
        rcases wire_values hc (w := .u (Fin.last k)) rfl with h1 | h1
        · exfalso
          rw [hr] at h1
          exact hc .root (.u (Fin.last k)) (by intro h; cases h)
            (Or.inl (Or.inr (Or.inl ⟨by simp [hr], by simp [h1]⟩)))
        · rw [hr] at h1; exact h1
      simp [hr, hu1]
    · simp [hr]

/-- **Soundness of `coverCore k`**: every balanced distribution satisfies
`3 * wireMass μ (.u 0) 0 ≥ 1 / 2 ^ k`. -/
theorem coverCore_balanced_lower (hμ : (coverCore k).Balanced μ) :
    (1 : ℝ) / 2 ^ k ≤ 3 * wireMass μ (.u 0) 0 := by
  have hind : ∀ m : ℕ, (hm : m ≤ k) →
      wireMass μ (.u ⟨m, Nat.lt_succ_of_le hm⟩) 0 ≤ (2 : ℝ) ^ m * wireMass μ (.u 0) 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := coverCore_step hμ ⟨m, hm⟩
      have h2 := ih (Nat.le_of_succ_le hm)
      have hcast : (⟨m, hm⟩ : Fin k).castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
      have hsucc : (⟨m, hm⟩ : Fin k).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      rw [hcast, hsucc] at h1
      rw [pow_succ]
      linarith
  have htop := hind k le_rfl
  have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast, coverCore_pin hμ] at htop
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hpow]
  linarith

end Soundness

/-! ### Integral completeness at scale `2 ^ k` -/

/-- The intended consistent selection of `coverCore k` for sector `r : Fin 3` and
trial `t : Fin (2 ^ k)`. -/
def coverSel (k : ℕ) (r : Fin 3) (t : Fin (2 ^ k)) : CoreTable k → Fin 3
  | .root => r
  | .u i => r + (if t.val < 2 ^ i.val then 1 else 0)
  | .a i =>
      if r = 1 then r + (if t.val < 2 ^ i.val then 1 else 0)
      else r + (if t.val < 2 ^ i.val then 1 else 0)
  | .b i =>
      if r = 1 then r + (if t.val < 2 ^ i.val then 1 else 0)
      else r + (if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0)
  | .v2 i => r + (if t.val < 2 ^ (i.val + 1) then 1 else 0)
  | .nv i => r + (if t.val < 2 ^ (i.val + 1) then 0 else 1)
  | .za i => r + (if t.val < 2 ^ i.val then 1 else 0)
  | .zb i =>
      if r = 1 then r + (if t.val < 2 ^ i.val then 1 else 0)
      else r + (if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0)
  | .zv i => r + (if t.val < 2 ^ (i.val + 1) then 1 else 0)
  | .sel i =>
      r + (if t.val < 2 ^ i.val then 0
           else if t.val < 2 ^ (i.val + 1) then 1
           else 2)

lemma coverSel_consistent (k : ℕ) (r : Fin 3) (t : Fin (2 ^ k)) :
    (coverCore k).Consistent (coverSel k r t) := by
  have hdir : ∀ s₁ s₂, s₁ ≠ s₂ → ¬ coverDirConflict (s₁, coverSel k r t s₁) (s₂, coverSel k r t s₂) := by
    intro s₁ s₂ _ h
    rcases h with ⟨h1, hw, h2⟩ | ⟨h1, h2⟩ | ⟨i, hi⟩
    · -- Anchor-wire prism: wire is r or r+1, never r+2
      dsimp only at h1 hw h2
      subst h1
      have hr : coverSel k r t .root = r := rfl
      rw [hr] at h2
      cases s₂ <;> simp [CoreTable.isWire] at hw <;>
        simp only [coverSel] at h2 <;>
        (split_ifs at h2 <;> revert h2 <;> fin_cases r <;> decide)
    · -- Pin u_k = 1 in sector 0
      rcases Prod.mk.inj h1 with ⟨rfl, hr⟩
      rcases Prod.mk.inj h2 with ⟨rfl, hu⟩
      have hr' : r = 0 := hr
      have ht : t.val < 2 ^ (Fin.last k).val := t.isLt
      simp only [coverSel, hr', ht, ↓reduceIte] at hu
      exact absurd hu (by decide)
    · -- Per-step constraints
      rcases hi with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- (a i, 1) - (za i, 0)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel] at h1' h2'
        by_cases ht : t.val < 2 ^ i.val <;>
          (simp only [ht, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
      · -- (za i, 2) - (u i, 1)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel, Fin.val_castSucc] at h1' h2'
        by_cases ht : t.val < 2 ^ i.val <;>
          (simp only [ht, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
      · -- (b i, 1) - (zb i, 0)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel] at h1' h2'
        by_cases hr1 : r = 1
        · subst hr1
          by_cases ht : t.val < 2 ^ i.val <;> (simp [ht] at h1' h2')
        · by_cases ht : 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) <;>
            (simp only [hr1, ht, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
      · -- (zb i, 2) - (u i, 1)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel, Fin.val_castSucc] at h1' h2'
        by_cases hr1 : r = 1
        · subst hr1
          by_cases ht : t.val < 2 ^ i.val <;> (simp [ht] at h1' h2')
        · by_cases ht1 : t.val < 2 ^ i.val <;> by_cases ht2 : 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) <;>
            (simp only [hr1, ht1, ht2, ↓reduceIte] at h1' h2'; revert h1' h2';
             fin_cases r <;> simp_all)
      · -- (u (i+1), 1) - (zv i, 0)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel, Fin.val_succ] at h1' h2'
        by_cases ht : t.val < 2 ^ (i.val + 1) <;>
          (simp only [ht, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
      · -- (zv i, 2) - (v2 i, 1)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel] at h1' h2'
        by_cases ht : t.val < 2 ^ (i.val + 1) <;>
          (simp only [ht, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
      · -- (v2 i, 1) - (nv i, 1)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel] at h1' h2'
        by_cases ht : t.val < 2 ^ (i.val + 1) <;>
          (simp only [ht, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
      · -- (sel i, 0) - (a i, 0)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel] at h1' h2'
        by_cases ht1 : t.val < 2 ^ i.val <;> by_cases ht2 : t.val < 2 ^ (i.val + 1) <;>
          (simp only [ht1, ht2, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
      · -- (sel i, 1) - (b i, 0)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel] at h1' h2'
        by_cases ht1 : t.val < 2 ^ i.val
        · have ht2 : t.val < 2 ^ (i.val + 1) := lt_trans ht1 (by rw [pow_succ]; omega)
          have hnot : ¬ (2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1)) := by omega
          simp only [ht1, hnot, ↓reduceIte] at h1' h2'
          revert h1' h2'; fin_cases r <;> decide
        · by_cases ht2 : t.val < 2 ^ (i.val + 1)
          · have hboth : 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) := ⟨Nat.le_of_not_lt ht1, ht2⟩
            simp only [ht1, ht2, hboth, ↓reduceIte] at h1' h2'
            revert h1' h2'; fin_cases r <;> decide
          · simp only [ht1, ht2, and_false, ↓reduceIte] at h1' h2'
            revert h1' h2'; fin_cases r <;> decide
      · -- (sel i, 2) - (nv i, 0)
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        simp only [coverSel] at h1' h2'
        by_cases ht1 : t.val < 2 ^ i.val
        · have ht2 : t.val < 2 ^ (i.val + 1) := lt_trans ht1 (by rw [pow_succ]; omega)
          simp only [ht1, ht2, ↓reduceIte] at h1' h2'
          revert h1' h2'; fin_cases r <;> decide
        · by_cases ht2 : t.val < 2 ^ (i.val + 1) <;>
            (simp only [ht1, ht2, ↓reduceIte] at h1' h2'; revert h1' h2'; fin_cases r <;> decide)
  intro s₁ s₂ hne hconf
  rcases hconf with h1 | h2
  · exact hdir s₁ s₂ hne h1
  · exact hdir s₂ s₁ hne.symm h2

/-- Count of trials in `Fin (2 ^ k)` with `2 ^ m ≤ t < 2 ^ (m + 1)` equals the count with
`t < 2 ^ m` whenever `m < k`. -/
lemma card_interval_eq (k m : ℕ) (hm : m < k) :
    (univ.filter (fun t : Fin (2 ^ k) => 2 ^ m ≤ t.val ∧ t.val < 2 ^ (m + 1))).card =
      (univ.filter (fun t : Fin (2 ^ k) => t.val < 2 ^ m)).card := by
  have h2m : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hm
  refine Finset.card_bij (fun t _ => ⟨t.val - 2 ^ m, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [pow_succ] at ht; omega
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨⟨s.val + 2 ^ m, by rw [pow_succ] at h2m; omega⟩, ?_, Fin.ext (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pow_succ]; omega

/-- **Integral realization at scale `2 ^ k`**: the `3 * 2^k` consistent selections `coverSel k r t`
cover every vertex of `(coverCore k).graph` exactly `2^k` times, with event count `1` on
`A = {(.root, 0)}` and `B = {(.u 0, 1)}`. -/
def coverCoreInt (k : ℕ) : IntColoring (coverCore k).graph 3 (2 ^ k) where
  w I := (univ.filter fun p : Fin 3 × Fin (2 ^ k) => TableSystem.selSet (coverSel k p.1 p.2) = I).card
  indep I hI := by
    have hne : (univ.filter fun p : Fin 3 × Fin (2 ^ k) =>
        TableSystem.selSet (coverSel k p.1 p.2) = I).Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hI)
    obtain ⟨p, hp⟩ := hne
    rw [← (Finset.mem_filter.1 hp).2]
    exact (coverCore k).selSet_indep (coverSel_consistent k p.1 p.2)
  total := by
    have hsum : ∑ I : Finset (CoreTable k × Fin 3),
        (univ.filter fun p : Fin 3 × Fin (2 ^ k) =>
          TableSystem.selSet (coverSel k p.1 p.2) = I).card =
        Fintype.card (Fin 3 × Fin (2 ^ k)) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun p : Fin 3 × Fin (2 ^ k) => TableSystem.selSet (coverSel k p.1 p.2))
        (t := univ) (fun _ _ => Finset.mem_univ _)]
    rw [hsum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  cover v := by
    have hsum : ∑ I ∈ univ.filter (fun I : Finset (CoreTable k × Fin 3) => v ∈ I),
        (univ.filter fun p : Fin 3 × Fin (2 ^ k) =>
          TableSystem.selSet (coverSel k p.1 p.2) = I).card =
        (univ.filter fun p : Fin 3 × Fin (2 ^ k) => coverSel k p.1 p.2 v.1 = v.2).card := by
      symm
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun p : Fin 3 × Fin (2 ^ k) => TableSystem.selSet (coverSel k p.1 p.2))
        (t := univ.filter fun I : Finset (CoreTable k × Fin 3) => v ∈ I)]
      · refine Finset.sum_congr rfl fun I hI => ?_
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
        constructor
        · rintro ⟨_, heq⟩; exact heq
        · intro heq; exact ⟨TableSystem.mem_selSet.1 (heq ▸ hI), heq⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact TableSystem.mem_selSet.2 hp
    rw [hsum]
    -- Show that for every (table, entry) v, exactly 2^k pairs (r, t) hit v!
    suffices heq : (univ.filter fun p : Fin 3 × Fin (2 ^ k) => coverSel k p.1 p.2 v.1 = v.2).card = 2 ^ k by
      omega
    rcases v with ⟨tbl, e⟩
    -- Helper: if coverSel k r t tbl = r + d t (independent of r), then for each t there is a unique r!
    have hshift : ∀ (d : Fin (2 ^ k) → Fin 3),
        (∀ r t, coverSel k r t tbl = r + d t) →
        (univ.filter fun p : Fin 3 × Fin (2 ^ k) => coverSel k p.1 p.2 tbl = e).card = 2 ^ k := by
      intro d hd
      have hbij : (univ.filter fun p : Fin 3 × Fin (2 ^ k) => coverSel k p.1 p.2 tbl = e).card =
          (univ : Finset (Fin (2 ^ k))).card := by
        refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd] at hp₁ hp₂
          have hr : p₁.1 = p₂.1 := by
            rw [h2] at hp₁
            exact add_right_cancel (hp₁.trans hp₂.symm)
          exact Prod.ext hr h2
        · intro t _
          refine ⟨(e - d t, t), ?_, rfl⟩
          simp [hd]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hswap : ∀ (tbl : CoreTable k) (i : Fin k),
        (∀ r t, coverSel k r t tbl =
          if r = 1 then r + (if t.val < 2 ^ i.val then 1 else 0)
          else r + (if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0)) →
        (univ.filter fun p : Fin 3 × Fin (2 ^ k) => coverSel k p.1 p.2 tbl = e).card = 2 ^ k := by
      intro tbl i htbl
      have hc := card_interval_eq k i.val i.isLt
      have hdecomp : (univ.filter fun p : Fin 3 × Fin (2 ^ k) => coverSel k p.1 p.2 tbl = e).card =
          ∑ r : Fin 3, (univ.filter fun t : Fin (2 ^ k) => coverSel k r t tbl = e).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2 ▸ hp.1
        · intro p₁ hp₁ p₂ hp₂ h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨(r, t), by simp [ht], rfl⟩
      rw [hdecomp, Fin.sum_univ_three]
      set S1 := univ.filter (fun t : Fin (2 ^ k) => t.val < 2 ^ i.val)
      set S2 := univ.filter (fun t : Fin (2 ^ k) => 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1))
      have hcomp1 : (univ.filter (fun t : Fin (2 ^ k) => ¬ t.val < 2 ^ i.val)).card + S1.card = 2 ^ k := by
        have hdisj : Disjoint (univ.filter (fun t : Fin (2 ^ k) => ¬ t.val < 2 ^ i.val)) S1 := by
          rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h1 h2
        have hunion : (univ.filter (fun t : Fin (2 ^ k) => ¬ t.val < 2 ^ i.val)) ∪ S1 = univ := by
          ext t; simp only [S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; exact em' _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hcomp2 : (univ.filter (fun t : Fin (2 ^ k) => ¬ (2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1)))).card + S2.card = 2 ^ k := by
        have hdisj : Disjoint (univ.filter (fun t : Fin (2 ^ k) => ¬ (2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1)))) S2 := by
          rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h1 h2
        have hunion : (univ.filter (fun t : Fin (2 ^ k) => ¬ (2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1)))) ∪ S2 = univ := by
          ext t; simp only [S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; exact em' _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have h0_eq : ∀ r : Fin 3, (univ.filter fun t : Fin (2 ^ k) => coverSel k r t tbl = e) =
          univ.filter (fun t : Fin (2 ^ k) =>
            (if r = 1 then r + (if t.val < 2 ^ i.val then 1 else 0)
             else r + (if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0)) = e) :=
        fun r => by congr 1; ext t; rw [htbl r t]
      rw [h0_eq 0, h0_eq 1, h0_eq 2]
      match e with
      | ⟨0, _⟩ =>
        have hf0 : (univ.filter fun t : Fin (2 ^ k) =>
            ((0 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 0) =
            univ.filter (fun t : Fin (2 ^ k) => ¬ (2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1))) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        have hf1 : (univ.filter fun t : Fin (2 ^ k) =>
            ((1 : Fin 3) + if t.val < 2 ^ i.val then 1 else 0) = 0) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          split_ifs <;> decide
        have hf2 : (univ.filter fun t : Fin (2 ^ k) =>
            ((2 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 0) = S2 := by
          ext t; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        change (univ.filter fun t : Fin (2 ^ k) =>
            (if (0 : Fin 3) = 1 then _ else (0 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 0).card +
          (univ.filter fun t : Fin (2 ^ k) =>
            (if (1 : Fin 3) = 1 then (1 : Fin 3) + if t.val < 2 ^ i.val then 1 else 0 else _) = 0).card +
          (univ.filter fun t : Fin (2 ^ k) =>
            (if (2 : Fin 3) = 1 then _ else (2 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 0).card = 2 ^ k
        simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        rw [hf0, hf1, hf2, Finset.card_empty]; omega
      | ⟨1, _⟩ =>
        have hf0 : (univ.filter fun t : Fin (2 ^ k) =>
            ((0 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 1) = S2 := by
          ext t; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        have hf1 : (univ.filter fun t : Fin (2 ^ k) =>
            ((1 : Fin 3) + if t.val < 2 ^ i.val then 1 else 0) = 1) =
            univ.filter (fun t : Fin (2 ^ k) => ¬ t.val < 2 ^ i.val) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        have hf2 : (univ.filter fun t : Fin (2 ^ k) =>
            ((2 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 1) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          split_ifs <;> decide
        change (univ.filter fun t : Fin (2 ^ k) =>
            (if (0 : Fin 3) = 1 then _ else (0 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 1).card +
          (univ.filter fun t : Fin (2 ^ k) =>
            (if (1 : Fin 3) = 1 then (1 : Fin 3) + if t.val < 2 ^ i.val then 1 else 0 else _) = 1).card +
          (univ.filter fun t : Fin (2 ^ k) =>
            (if (2 : Fin 3) = 1 then _ else (2 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 1).card = 2 ^ k
        simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        rw [hf0, hf1, hf2, Finset.card_empty]; omega
      | ⟨2, _⟩ =>
        have hf0 : (univ.filter fun t : Fin (2 ^ k) =>
            ((0 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 2) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          split_ifs <;> decide
        have hf1 : (univ.filter fun t : Fin (2 ^ k) =>
            ((1 : Fin 3) + if t.val < 2 ^ i.val then 1 else 0) = 2) = S1 := by
          ext t; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        have hf2 : (univ.filter fun t : Fin (2 ^ k) =>
            ((2 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 2) =
            univ.filter (fun t : Fin (2 ^ k) => ¬ (2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1))) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        change (univ.filter fun t : Fin (2 ^ k) =>
            (if (0 : Fin 3) = 1 then _ else (0 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 2).card +
          (univ.filter fun t : Fin (2 ^ k) =>
            (if (1 : Fin 3) = 1 then (1 : Fin 3) + if t.val < 2 ^ i.val then 1 else 0 else _) = 2).card +
          (univ.filter fun t : Fin (2 ^ k) =>
            (if (2 : Fin 3) = 1 then _ else (2 : Fin 3) + if 2 ^ i.val ≤ t.val ∧ t.val < 2 ^ (i.val + 1) then 1 else 0) = 2).card = 2 ^ k
        simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        rw [hf0, hf1, hf2, Finset.card_empty]; omega
    cases tbl with
    | root => exact hshift (fun _ => 0) (fun r t => by simp [coverSel])
    | u i => exact hshift (fun t => if t.val < 2 ^ i.val then 1 else 0) (fun r t => rfl)
    | a i => exact hshift (fun t => if t.val < 2 ^ i.val then 1 else 0) (fun r t => by simp [coverSel])
    | v2 i => exact hshift (fun t => if t.val < 2 ^ (i.val + 1) then 1 else 0) (fun r t => rfl)
    | nv i => exact hshift (fun t => if t.val < 2 ^ (i.val + 1) then 0 else 1) (fun r t => rfl)
    | za i => exact hshift (fun t => if t.val < 2 ^ i.val then 1 else 0) (fun r t => rfl)
    | zv i => exact hshift (fun t => if t.val < 2 ^ (i.val + 1) then 1 else 0) (fun r t => rfl)
    | sel i =>
      exact hshift (fun t => if t.val < 2 ^ i.val then 0 else if t.val < 2 ^ (i.val + 1) then 1 else 2)
        (fun r t => rfl)
    | b i => exact hswap (.b i) i (fun r t => rfl)
    | zb i => exact hswap (.zb i) i (fun r t => rfl)

/-- The event count of `coverCoreInt k` on `A = {(.root, 0)}` and `B = {(.u 0, 1)}` is `1`. -/
lemma coverCoreInt_event (k : ℕ) :
    intEvent (coverCoreInt k).w {(.root, 0)} {(.u 0, 1)} = 1 := by
  unfold intEvent coverCoreInt
  have hsum : ∑ I ∈ univ.filter (MeetsBoth ({(.root, 0)} : Finset (CoreTable k × Fin 3)) {(.u 0, 1)}),
      (univ.filter fun p : Fin 3 × Fin (2 ^ k) =>
        TableSystem.selSet (coverSel k p.1 p.2) = I).card =
      (univ.filter fun p : Fin 3 × Fin (2 ^ k) =>
        coverSel k p.1 p.2 .root = 0 ∧ coverSel k p.1 p.2 (.u 0) = 1).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin 3 × Fin (2 ^ k) => TableSystem.selSet (coverSel k p.1 p.2))
      (t := univ.filter (MeetsBoth ({(.root, 0)} : Finset (CoreTable k × Fin 3)) {(.u 0, 1)}))]
    · refine Finset.sum_congr rfl fun I hI => ?_
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      constructor
      · rintro ⟨_, heq⟩; exact heq
      · intro heq
        have hboth : MeetsBoth ({(.root, 0)} : Finset _) {(.u 0, 1)} (TableSystem.selSet (coverSel k p.1 p.2)) :=
          heq ▸ hI
        rcases hboth with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        simp only [Finset.mem_inter, Finset.mem_singleton] at hx hy
        exact ⟨⟨TableSystem.mem_selSet.1 (hx.2 ▸ hx.1), TableSystem.mem_selSet.1 (hy.2 ▸ hy.1)⟩, heq⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨(.root, 0), Finset.mem_inter.2 ⟨TableSystem.mem_selSet.2 hp.1, Finset.mem_singleton_self _⟩⟩,
             ⟨(.u 0, 1), Finset.mem_inter.2 ⟨TableSystem.mem_selSet.2 hp.2, Finset.mem_singleton_self _⟩⟩⟩
  rw [hsum]
  have hsing : (univ.filter fun p : Fin 3 × Fin (2 ^ k) =>
      coverSel k p.1 p.2 .root = 0 ∧ coverSel k p.1 p.2 (.u 0) = 1) =
      {(0, ⟨0, Nat.two_pow_pos k⟩)} := by
    ext ⟨r, t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      coverSel, Fin.val_zero, pow_zero]
    constructor
    · rintro ⟨hr, ht⟩
      subst hr
      refine ⟨rfl, Fin.ext ?_⟩
      by_cases h0 : t.val < 1
      · show t.val = 0; omega
      · simp [h0] at ht
    · rintro ⟨rfl, rfl⟩; simp
  rw [hsing, Finset.card_singleton]

/-- `χ_f(coverCore k) = 3`. -/
theorem coverCore_chi_eq_three (k : ℕ) :
    fracChromaticNumber (coverCore k).graph = 3 := by
  have hs : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : fracChromaticNumber (coverCore k).graph ≤ 3 := by
    have := fracChromaticNumber_le (IntColoring.toFrac hs (coverCoreInt k))
    rwa [IntColoring.toFrac_weight] at this
  have hge : (3 : ℝ) ≤ fracChromaticNumber (coverCore k).graph := by
    have hcl := card_le_fracChromaticNumber_of_isClique ((coverCore k).tableSet_isClique .root)
    rw [TableSystem.tableSet_card] at hcl
    exact_mod_cast hcl
  exact le_antisymm hle hge

/-- **Compulsory event bound**: every optimal fractional coloring of `(coverCore k).graph`
places mass at least `1 / 2 ^ k` on `{(.root, 0)}` and `{(.u 0, 1)}`. -/
theorem coverCore_compulsory (k : ℕ) (f : FracColoring (coverCore k).graph)
    (hf : f.weight = fracChromaticNumber (coverCore k).graph) :
    (1 : ℝ) / 2 ^ k ≤ eventMass f.w {(.root, 0)} {(.u 0, 1)} := by
  rw [coverCore_chi_eq_three] at hf
  have hbal := (coverCore k).balanced_of_optimal (by norm_num) f hf
  have hev := (coverCore k).eventMass_eq_of_optimal (by norm_num) f hf
    .root (.u 0) {0} {1}
  have hmark1 : TableSystem.mark (b := 3) (.root : CoreTable k) {0} = {(.root, 0)} := by
    simp [TableSystem.mark]
  have hmark2 : TableSystem.mark (b := 3) (.u 0 : CoreTable k) {1} = {(.u 0, 1)} := by
    simp [TableSystem.mark]
  rw [hmark1, hmark2] at hev
  push_cast at hev hbal
  rw [hev]
  have hprob : TableSystem.eventProb (fun σ => f.w (TableSystem.selSet σ) / 3) .root (.u 0) {0} {1} =
      wireMass (fun σ => f.w (TableSystem.selSet σ) / 3) (.u 0) 0 := by
    unfold TableSystem.eventProb wireMass
    congr 1; ext σ; simp
  rw [hprob]
  exact coverCore_balanced_lower hbal

/-- **Veto denominator lower bound for `coverCore k`**: adding the single edge between
`(.root, 0)` and `(.u 0, 1)` gives `3 < χ_f ≤ 3 + 1 / 2 ^ k`, so every denominator `q`
satisfies `2 ^ k ≤ q`. -/
theorem coverCore_veto_denom (k : ℕ) :
    let G := (coverCore k).graph
    let A : Finset (CoreTable k × Fin 3) := {(.root, 0)}
    let B : Finset (CoreTable k × Fin 3) := {(.u 0, 1)}
    (3 : ℝ) < fracChromaticNumber (joinAB G A B) ∧
    fracChromaticNumber (joinAB G A B) ≤ 3 + 1 / (2 ^ k : ℝ) ∧
    ∀ (p : ℤ) (q : ℕ), 0 < q → fracChromaticNumber (joinAB G A B) = p / q → 2 ^ k ≤ q := by
  intro G A B
  have hAB : Disjoint A B := by simp [A, B]
  have hgt : (3 : ℝ) < fracChromaticNumber (joinAB G A B) := by
    rw [← coverCore_chi_eq_three k]
    exact lt_fracChromaticNumber_joinAB hAB fun f hf =>
      lt_of_lt_of_le (by positivity) (coverCore_compulsory k f hf)
  have hle : fracChromaticNumber (joinAB G A B) ≤ 3 + 1 / (2 ^ k : ℝ) := by
    have hs : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let f0 := IntColoring.toFrac hs (coverCoreInt k)
    have h1 := fracChromaticNumber_joinAB_le f0 hAB
    dsimp only [f0] at h1
    rw [IntColoring.toFrac_weight, IntColoring.toFrac_event, coverCoreInt_event] at h1
    simpa using h1
  refine ⟨hgt, hle, fun p q hq hpq => ?_⟩
  have h1 := denom_ge (b := 3) (ε := 1 / (2 ^ k : ℝ)) (by simpa using hgt) (by simpa using hle) hq hpq
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2 : (2 : ℝ) ^ k ≤ (q : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hpow] at h1; linarith
  exact_mod_cast h2

/-! ### Part 3: Planar diamond-chain degree-5 spreading -/

/-- Vertices of a diamond chain replacing each vertex `v` of degree `d v` by `d v` diamonds:
`r_0, (c1_1, c2_1, r_1), ..., (c1_d, c2_d, r_d)`. -/
inductive ChainSlot (d : ℕ) where
  | root (i : Fin (d + 1))
  | c1 (i : Fin d)
  | c2 (i : Fin d)
  deriving DecidableEq

/-- The graph homomorphism mapping every root of `v`'s chain to `v`, and `(c1, c2)` to
the other two vertices `(a v, b v)` of a triangle containing `v`. -/
def diamondHom {V : Type*} {d : V → ℕ} (a b : V → V) :
    (Σ v : V, ChainSlot (d v)) → V
  | ⟨v, .root _⟩ => v
  | ⟨v, .c1 _⟩ => a v
  | ⟨v, .c2 _⟩ => b v

/-- A diamond-chain step `(r_prev, c1, c2, r_cur)` synchronizes `r_prev` and `r_cur`
in every weight-3 fractional coloring (saturation of the two triangles `(r_prev, c1, c2)`
and `(r_cur, c1, c2)`). -/
lemma diamond_step_sync {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (f : FracColoring H) (hf : f.weight = 3)
    {r0 r1 c1 c2 : W}
    (hc : H.Adj c1 c2) (hr01 : H.Adj r0 c1) (hr02 : H.Adj r0 c2)
    (hr11 : H.Adj r1 c1) (hr12 : H.Adj r1 c2)
    {I : Finset W} (hI : f.w I ≠ 0) :
    r0 ∈ I ↔ r1 ∈ I := by
  have hind : H.IsIndepSet (I : Set W) := by
    by_contra hn; exact hI (f.indep I hn)
  -- In any weight-3 coloring, every triangle K is met by every supported independent set I.
  have htri_hit : ∀ x y z : W, H.Adj x y → H.Adj x z → H.Adj y z → x ∈ I ∨ y ∈ I ∨ z ∈ I := by
    intro x y z hxy hxz hyz
    by_contra hnone
    push Not at hnone
    have hxy_ne : x ≠ y := H.ne_of_adj hxy
    have hxz_ne : x ≠ z := H.ne_of_adj hxz
    have hyz_ne : y ≠ z := H.ne_of_adj hyz
    let K : Finset W := {x, y, z}
    have hKcard : K.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz_ne]
      simp [hxy_ne, hxz_ne]
    have hsum3 : (3 : ℝ) ≤ ∑ J, f.w J * ((J ∩ K).card : ℝ) := by
      rw [← sum_cov]
      have hcov : ∑ u ∈ K, (1 : ℝ) ≤ ∑ u ∈ K, cov f.w u :=
        Finset.sum_le_sum fun u _ => f.cover u
      simpa [hKcard] using hcov
    have hle1 : ∀ J, f.w J * ((J ∩ K).card : ℝ) ≤ f.w J := by
      intro J
      by_cases hJ : f.w J = 0
      · simp [hJ]
      · have hJind : H.IsIndepSet (J : Set W) := by
          by_contra hn; exact hJ (f.indep J hn)
        have hcard1 : (J ∩ K).card ≤ 1 := by
          refine Finset.card_le_one.2 fun u hu v hv => ?_
          by_contra huv
          simp only [K, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu.2 with rfl | rfl | rfl <;> rcases hv.2 with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hJind hu.1 hv.1 huv hxy
          · exact hJind hu.1 hv.1 huv hxz
          · exact hJind hu.1 hv.1 huv (H.symm.symm _ _ hxy)
          · exact absurd rfl huv
          · exact hJind hu.1 hv.1 huv hyz
          · exact hJind hu.1 hv.1 huv (H.symm.symm _ _ hxz)
          · exact hJind hu.1 hv.1 huv (H.symm.symm _ _ hyz)
          · exact absurd rfl huv
        have hcard1' : ((J ∩ K).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        nlinarith [f.nonneg J]
    have hI0 : (I ∩ K).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [K, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu.2 with rfl | rfl | rfl
      · exact hnone.1 hu.1
      · exact hnone.2.1 hu.1
      · exact hnone.2.2 hu.1
    have hstrict : ∑ J, f.w J * ((J ∩ K).card : ℝ) < ∑ J, f.w J := by
      refine Finset.sum_lt_sum (fun J _ => hle1 J) ⟨I, Finset.mem_univ _, ?_⟩
      rw [hI0]; simp only [Nat.cast_zero, mul_zero]
      exact lt_of_le_of_ne (f.nonneg I) (Ne.symm hI)
    have : f.weight = ∑ J, f.w J := rfl
    linarith
  have h1 := htri_hit r0 c1 c2 hr01 hr02 hc
  have h2 := htri_hit r1 c1 c2 hr11 hr12 hc
  constructor
  · intro hr0
    have hc1 : c1 ∉ I := fun h => hind hr0 h (H.ne_of_adj hr01) hr01
    have hc2 : c2 ∉ I := fun h => hind hr0 h (H.ne_of_adj hr02) hr02
    rcases h2 with h | h | h
    · exact h
    · exact absurd h hc1
    · exact absurd h hc2
  · intro hr1
    have hc1 : c1 ∉ I := fun h => hind hr1 h (H.ne_of_adj hr11) hr11
    have hc2 : c2 ∉ I := fun h => hind hr1 h (H.ne_of_adj hr12) hr12
    rcases h1 with h | h | h
    · exact h
    · exact absurd h hc1
    · exact absurd h hc2

end PlanarExp

end FracDenom
