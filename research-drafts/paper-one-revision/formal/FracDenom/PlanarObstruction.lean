/-
Crossing obstructions for planar fractional 3-coloring (`Proposition~\ref{planar-obstruction}`).

* `cut_swap_obstruction`: if a separator `P` disconnects `HW` from `HE` and two supported
  independent sets `I0, I1` of weight-3 fractional colorings agree on `P` while `I0` avoids
  `{xW, xE}` and `I1` contains `{xW, xE}`, then there is a weight-3 fractional coloring placing
  positive weight on an independent set separating `xW` from `xE`.
* `gjs13_proper_3col_sound`: every proper 3-coloring of the 13-vertex Garey–Johnson–Stockmeyer
  planar crossover gadget satisfies `c 0 = c 2 ∧ c 1 = c 3`.
* `gjs13_chi_eq_three` and `gjs13_fractional_cheat`: `χ_f(gjs13) = 3`, yet an optimal
  fractional coloring places weight `2` (out of `3`) on independent sets violating
  `(0 ∈ I ↔ 2 ∈ I) ∧ (1 ∈ I ↔ 3 ∈ I)`.
-/
import FracDenom.Basic

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarObstruction

/-! ### Part (a): Cut-swap obstruction for sector-locked paths -/

section CutSwap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma isIndepSet_swap {P HW HE I0 I1 : Finset V}
    (hsep : ∀ u ∈ HW, ∀ v ∈ HE, ¬ G.Adj u v)
    (hI0 : G.IsIndepSet (I0 : Set V)) (hI1 : G.IsIndepSet (I1 : Set V))
    (hagree : I0 ∩ P = I1 ∩ P) :
    G.IsIndepSet (((I0 ∩ HW) ∪ (I0 ∩ P) ∪ (I1 ∩ HE) : Finset V) : Set V) := by
  intro u hu v hv hne hadj
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_inter] at hu hv
  have hI0P : ∀ x, x ∈ I0 ∧ x ∈ P → x ∈ I1 := fun x hx =>
    (Finset.mem_inter.1 (hagree ▸ Finset.mem_inter.2 hx)).1
  have hI1P : ∀ x, x ∈ I1 ∧ x ∈ P → x ∈ I0 := fun x hx =>
    (Finset.mem_inter.1 (hagree.symm ▸ Finset.mem_inter.2 hx)).1
  rcases hu with (⟨hu0, huW⟩ | ⟨hu0, huP⟩) | ⟨hu1, huE⟩ <;>
  rcases hv with (⟨hv0, hvW⟩ | ⟨hv0, hvP⟩) | ⟨hv1, hvE⟩
  · exact hI0 (Finset.mem_coe.2 hu0) (Finset.mem_coe.2 hv0) hne hadj
  · exact hI0 (Finset.mem_coe.2 hu0) (Finset.mem_coe.2 hv0) hne hadj
  · exact hsep u huW v hvE hadj
  · exact hI0 (Finset.mem_coe.2 hu0) (Finset.mem_coe.2 hv0) hne hadj
  · exact hI0 (Finset.mem_coe.2 hu0) (Finset.mem_coe.2 hv0) hne hadj
  · exact hI1 (Finset.mem_coe.2 (hI0P u ⟨hu0, huP⟩)) (Finset.mem_coe.2 hv1) hne hadj
  · exact hsep v hvW u huE (G.symm.symm _ _ hadj)
  · exact hI1 (Finset.mem_coe.2 hu1) (Finset.mem_coe.2 (hI0P v ⟨hv0, hvP⟩)) hne hadj
  · exact hI1 (Finset.mem_coe.2 hu1) (Finset.mem_coe.2 hv1) hne hadj

/-- **Cut-swap obstruction** (`Proposition~\ref{planar-obstruction}(a)`):
if a separator `P` disconnects `HW` from `HE`, and two weight-3 fractional colorings `f0, f1`
support independent sets `I0, I1` agreeing on `P` with `xW, xE ∉ I0` and `xW, xE ∈ I1`,
then `G` admits a weight-3 fractional coloring placing positive weight on an independent set
containing `xE` and avoiding `xW`. -/
theorem cut_swap_obstruction
    {P HW HE : Finset V}
    (hcover : ∀ v : V, v ∈ P ∨ v ∈ HW ∨ v ∈ HE)
    (hPW : Disjoint P HW) (hPE : Disjoint P HE) (hWE : Disjoint HW HE)
    (hsep : ∀ u ∈ HW, ∀ v ∈ HE, ¬ G.Adj u v)
    {xW xE : V} (hxW : xW ∈ HW) (hxE : xE ∈ HE)
    (f0 f1 : FracColoring G) (hf0 : f0.weight = 3) (hf1 : f1.weight = 3)
    {I0 I1 : Finset V} (h0 : 0 < f0.w I0) (h1 : 0 < f1.w I1)
    (hagree : I0 ∩ P = I1 ∩ P)
    (hxW0 : xW ∉ I0) (hxE0 : xE ∉ I0) (hxW1 : xW ∈ I1) (hxE1 : xE ∈ I1) :
    ∃ f : FracColoring G, f.weight = 3 ∧
      ∃ I : Finset V, 0 < f.w I ∧ xW ∉ I ∧ xE ∈ I := by
  have hI0 : G.IsIndepSet (I0 : Set V) := by
    by_contra hn; exact (ne_of_gt h0) (f0.indep I0 hn)
  have hI1 : G.IsIndepSet (I1 : Set V) := by
    by_contra hn; exact (ne_of_gt h1) (f1.indep I1 hn)
  set I' : Finset V := (I0 ∩ HW) ∪ (I0 ∩ P) ∪ (I1 ∩ HE)
  set I'' : Finset V := (I1 ∩ HW) ∪ (I1 ∩ P) ∪ (I0 ∩ HE)
  have hI' : G.IsIndepSet (I' : Set V) := isIndepSet_swap hsep hI0 hI1 hagree
  have hI'' : G.IsIndepSet (I'' : Set V) :=
    isIndepSet_swap hsep hI1 hI0 hagree.symm
  have hxW_not_P : xW ∉ P := fun h => Finset.disjoint_left.1 hPW h hxW
  have hxW_not_E : xW ∉ HE := fun h => Finset.disjoint_left.1 hWE hxW h
  have hxW_I' : xW ∉ I' := by
    simp only [I', Finset.mem_union, Finset.mem_inter]
    rintro ((⟨h, _⟩ | ⟨_, h⟩) | ⟨_, h⟩)
    · exact hxW0 h
    · exact hxW_not_P h
    · exact hxW_not_E h
  have hxE_I' : xE ∈ I' := by
    simp only [I', Finset.mem_union, Finset.mem_inter]
    exact Or.inr ⟨hxE1, hxE⟩
  have hI0_ne_I1 : I0 ≠ I1 := fun h => hxW0 (h ▸ hxW1)
  have hI'_ne_I0 : I' ≠ I0 := fun h => hxE0 (h ▸ hxE_I')
  have hI'_ne_I1 : I' ≠ I1 := fun h => hxW_I' (h ▸ hxW1)
  set δ : ℝ := min (f0.w I0) (f1.w I1) / 2
  have hδ : 0 < δ := by positivity
  have hδ0 : δ ≤ f0.w I0 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ1 : δ ≤ f1.w I1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let w : Finset V → ℝ := fun I =>
    (f0.w I + f1.w I) / 2
      - (if I = I0 then δ else 0) - (if I = I1 then δ else 0)
      + (if I = I' then δ else 0) + (if I = I'' then δ else 0)
  have hw_nonneg : ∀ I, 0 ≤ w I := by
    intro I
    dsimp only [w]
    have hnn0 := f0.nonneg I
    have hnn1 := f1.nonneg I
    by_cases hA : I = I0
    · subst hA
      have hB : I ≠ I1 := hI0_ne_I1
      simp only [↓reduceIte, hB]
      split_ifs <;> linarith
    · by_cases hB : I = I1
      · subst hB
        simp only [hA, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [hA, hB, ↓reduceIte]
        split_ifs <;> linarith
  have hw_indep : ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → w I = 0 := by
    intro I hni
    have hA : I ≠ I0 := fun h => hni (h ▸ hI0)
    have hB : I ≠ I1 := fun h => hni (h ▸ hI1)
    have hC : I ≠ I' := fun h => hni (h ▸ hI')
    have hD : I ≠ I'' := fun h => hni (h ▸ hI'')
    simp [w, hA, hB, hC, hD, f0.indep I hni, f1.indep I hni]
  have hmem_bal : ∀ v : V,
      ((if v ∈ I' then (1 : ℝ) else 0) + (if v ∈ I'' then 1 else 0)) =
      ((if v ∈ I0 then (1 : ℝ) else 0) + (if v ∈ I1 then 1 else 0)) := by
    intro v
    rcases hcover v with hvP | hvW | hvE
    · have hvW : v ∉ HW := Finset.disjoint_left.1 hPW hvP
      have hvE : v ∉ HE := Finset.disjoint_left.1 hPE hvP
      have h1' : v ∈ I' ↔ v ∈ I0 := by
        simp only [I', Finset.mem_union, Finset.mem_inter, hvP, hvW, hvE, and_true, and_false,
          or_false, false_or]
      have h2' : v ∈ I'' ↔ v ∈ I1 := by
        simp only [I'', Finset.mem_union, Finset.mem_inter, hvP, hvW, hvE, and_true, and_false,
          or_false, false_or]
      simp [h1', h2']
    · have hvP : v ∉ P := Finset.disjoint_right.1 hPW hvW
      have hvE : v ∉ HE := Finset.disjoint_left.1 hWE hvW
      have h1' : v ∈ I' ↔ v ∈ I0 := by
        simp only [I', Finset.mem_union, Finset.mem_inter, hvP, hvW, hvE, and_true, and_false,
          or_false]
      have h2' : v ∈ I'' ↔ v ∈ I1 := by
        simp only [I'', Finset.mem_union, Finset.mem_inter, hvP, hvW, hvE, and_true, and_false,
          or_false]
      simp [h1', h2']
    · have hvP : v ∉ P := Finset.disjoint_right.1 hPE hvE
      have hvW : v ∉ HW := Finset.disjoint_right.1 hWE hvE
      have h1' : v ∈ I' ↔ v ∈ I1 := by
        simp only [I', Finset.mem_union, Finset.mem_inter, hvP, hvW, hvE, and_true, and_false,
          false_or]
      have h2' : v ∈ I'' ↔ v ∈ I0 := by
        simp only [I'', Finset.mem_union, Finset.mem_inter, hvP, hvW, hvE, and_true, and_false,
          false_or]
      simp [h1', h2', add_comm]
  have hw_cover : ∀ v : V, 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I := by
    intro v
    have hsum : ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I =
        ((∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), f0.w I) +
         (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), f1.w I)) / 2 := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
      have hite : ∀ J : Finset V,
          ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), (if I = J then δ else 0) =
            δ * (if v ∈ J then 1 else 0) := by
        intro J
        by_cases hvJ : v ∈ J
        · rw [Finset.sum_eq_single J]
          · simp [hvJ]
          · intro I _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ J, hvJ⟩) h
        · rw [Finset.sum_eq_zero]
          · simp [hvJ]
          · intro I hI
            have hne : I ≠ J := fun h => hvJ (h ▸ (Finset.mem_filter.1 hI).2)
            simp [hne]
      rw [hite I0, hite I1, hite I', hite I'']
      have hb := hmem_bal v
      linear_combination δ * hb
    rw [hsum]
    have c0 := f0.cover v
    have c1 := f1.cover v
    linarith
  let f : FracColoring G := ⟨w, hw_nonneg, hw_indep, hw_cover⟩
  have hf_wt : f.weight = 3 := by
    show ∑ I, w I = 3
    simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change (f0.weight + f1.weight) / 2 - δ - δ + δ + δ = 3
    linarith [hf0, hf1]
  have hf_I' : 0 < f.w I' := by
    show 0 < w I'
    dsimp only [w]
    simp only [hI'_ne_I0, hI'_ne_I1, ↓reduceIte]
    have hnn0 := f0.nonneg I'
    have hnn1 := f1.nonneg I'
    split_ifs <;> linarith
  exact ⟨f, hf_wt, I', hf_I', hxW_I', hxE_I'⟩

end CutSwap

/-! ### Part (b): Garey–Johnson–Stockmeyer 13-vertex crossover gadget -/

/-- The 24 edges of the 13-vertex Garey–Johnson–Stockmeyer planar 3-coloring crossover gadget
on `Fin 13`, with outer terminals `N=0, E=1, S=2, W=3`. -/
def gjs13Adj (u v : Fin 13) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 4 || b == 7 || b == 8)) ||
  (a == 1 && (b == 4 || b == 5 || b == 9)) ||
  (a == 2 && (b == 5 || b == 6 || b == 10)) ||
  (a == 3 && (b == 6 || b == 7 || b == 11)) ||
  (a == 4 && b == 8) ||
  (a == 5 && b == 9) ||
  (a == 6 && b == 10) ||
  (a == 7 && b == 11) ||
  (a == 8 && (b == 9 || b == 11 || b == 12)) ||
  (a == 9 && (b == 10 || b == 12)) ||
  (a == 10 && (b == 11 || b == 12)) ||
  (a == 11 && b == 12)

def gjs13 : SimpleGraph (Fin 13) where
  Adj u v := gjs13Adj u v = true
  symm := ⟨fun u v h => by
    simpa [gjs13Adj, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h => by
    revert u h; decide⟩

instance : DecidableRel gjs13.Adj := fun u v =>
  decidable_of_iff (gjs13Adj u v = true) Iff.rfl

/-- In every proper 3-coloring of `gjs13`, opposite terminals receive the same color:
`c 0 = c 2` and `c 1 = c 3`. -/
theorem gjs13_proper_3col_sound (c : gjs13.Coloring (Fin 3)) :
    c 0 = c 2 ∧ c 1 = c 3 := by
  have hadj : ∀ u v : Fin 13, gjs13.Adj u v → c u ≠ c v := fun u v h => c.valid h
  have h04 := hadj 0 4 (by decide)
  have h07 := hadj 0 7 (by decide)
  have h08 := hadj 0 8 (by decide)
  have h14 := hadj 1 4 (by decide)
  have h15 := hadj 1 5 (by decide)
  have h19 := hadj 1 9 (by decide)
  have h25 := hadj 2 5 (by decide)
  have h26 := hadj 2 6 (by decide)
  have h2a := hadj 2 10 (by decide)
  have h36 := hadj 3 6 (by decide)
  have h37 := hadj 3 7 (by decide)
  have h3b := hadj 3 11 (by decide)
  have h48 := hadj 4 8 (by decide)
  have h59 := hadj 5 9 (by decide)
  have h6a := hadj 6 10 (by decide)
  have h7b := hadj 7 11 (by decide)
  have h89 := hadj 8 9 (by decide)
  have h8b := hadj 8 11 (by decide)
  have h8c := hadj 8 12 (by decide)
  have h9a := hadj 9 10 (by decide)
  have h9c := hadj 9 12 (by decide)
  have hab := hadj 10 11 (by decide)
  have hac := hadj 10 12 (by decide)
  have hbc := hadj 11 12 (by decide)
  -- Eliminate over Fin 3 values of all 13 vertices!
  have h_all : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Fin 3,
      x0 ≠ x4 → x0 ≠ x7 → x0 ≠ x8 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x9 →
      x2 ≠ x5 → x2 ≠ x6 → x2 ≠ x10 → x3 ≠ x6 → x3 ≠ x7 → x3 ≠ x11 →
      x4 ≠ x8 → x5 ≠ x9 → x6 ≠ x10 → x7 ≠ x11 →
      x8 ≠ x9 → x8 ≠ x11 → x8 ≠ x12 → x9 ≠ x10 → x9 ≠ x12 →
      x10 ≠ x11 → x10 ≠ x12 → x11 ≠ x12 →
      x0 = x2 ∧ x1 = x3 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    intros
    -- First deduce x8 = x10 and x9 = x11 from the central 4-wheel (8,9,10,11,12)
    have hx8a : x8 = x10 := by omega
    have hx9b : x9 = x11 := by omega
    omega
  exact h_all (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) (c 12)
    h04 h07 h08 h14 h15 h19 h25 h26 h2a h36 h37 h3b h48 h59 h6a h7b
    h89 h8b h8c h9a h9c hab hac hbc

/-- The six independent sets of the weight-3 fractional cheating coloring of `gjs13`. -/
def gjsSet1 : Finset (Fin 13) := {0, 1, 2, 3, 12}
def gjsSet2 : Finset (Fin 13) := {4, 5, 6, 7, 12}
def gjsSet3 : Finset (Fin 13) := {0, 6, 9, 11}
def gjsSet4 : Finset (Fin 13) := {2, 4, 9, 11}
def gjsSet5 : Finset (Fin 13) := {1, 7, 8, 10}
def gjsSet6 : Finset (Fin 13) := {3, 5, 8, 10}

def gjsCheatList : List (Finset (Fin 13)) :=
  [gjsSet1, gjsSet2, gjsSet3, gjsSet4, gjsSet5, gjsSet6]

lemma gjsSet_indep (S : List (Fin 13))
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → gjs13Adj u v = false) :
    gjs13.IsIndepSet ((S.toFinset : Finset (Fin 13)) : Set (Fin 13)) := by
  intro u hu v hv hne hadj
  have hu' : u ∈ S := List.mem_toFinset.1 (Finset.mem_coe.1 hu)
  have hv' : v ∈ S := List.mem_toFinset.1 (Finset.mem_coe.1 hv)
  exact Bool.false_ne_true ((h u hu' v hv' hne).symm.trans hadj)

lemma gjsCheatList_indep : ∀ I ∈ gjsCheatList, gjs13.IsIndepSet (I : Set (Fin 13)) := by
  intro I hI
  simp only [gjsCheatList, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gjsSet_indep [0, 1, 2, 3, 12] (by decide)
  · exact gjsSet_indep [4, 5, 6, 7, 12] (by decide)
  · exact gjsSet_indep [0, 6, 9, 11] (by decide)
  · exact gjsSet_indep [2, 4, 9, 11] (by decide)
  · exact gjsSet_indep [1, 7, 8, 10] (by decide)
  · exact gjsSet_indep [3, 5, 8, 10] (by decide)

lemma gjsCheatList_nodup : gjsCheatList.Nodup := by
  simp only [gjsCheatList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (h | h | h | h | h)
    · have : (0 : Fin 13) ∈ gjsSet2 := h ▸ (by decide : (0 : Fin 13) ∈ gjsSet1); revert this; decide
    · have : (1 : Fin 13) ∈ gjsSet3 := h ▸ (by decide : (1 : Fin 13) ∈ gjsSet1); revert this; decide
    · have : (0 : Fin 13) ∈ gjsSet4 := h ▸ (by decide : (0 : Fin 13) ∈ gjsSet1); revert this; decide
    · have : (0 : Fin 13) ∈ gjsSet5 := h ▸ (by decide : (0 : Fin 13) ∈ gjsSet1); revert this; decide
    · have : (0 : Fin 13) ∈ gjsSet6 := h ▸ (by decide : (0 : Fin 13) ∈ gjsSet1); revert this; decide
  · rintro (h | h | h | h)
    · have : (4 : Fin 13) ∈ gjsSet3 := h ▸ (by decide : (4 : Fin 13) ∈ gjsSet2); revert this; decide
    · have : (5 : Fin 13) ∈ gjsSet4 := h ▸ (by decide : (5 : Fin 13) ∈ gjsSet2); revert this; decide
    · have : (4 : Fin 13) ∈ gjsSet5 := h ▸ (by decide : (4 : Fin 13) ∈ gjsSet2); revert this; decide
    · have : (4 : Fin 13) ∈ gjsSet6 := h ▸ (by decide : (4 : Fin 13) ∈ gjsSet2); revert this; decide
  · rintro (h | h | h)
    · have : (0 : Fin 13) ∈ gjsSet4 := h ▸ (by decide : (0 : Fin 13) ∈ gjsSet3); revert this; decide
    · have : (0 : Fin 13) ∈ gjsSet5 := h ▸ (by decide : (0 : Fin 13) ∈ gjsSet3); revert this; decide
    · have : (0 : Fin 13) ∈ gjsSet6 := h ▸ (by decide : (0 : Fin 13) ∈ gjsSet3); revert this; decide
  · rintro (h | h)
    · have : (2 : Fin 13) ∈ gjsSet5 := h ▸ (by decide : (2 : Fin 13) ∈ gjsSet4); revert this; decide
    · have : (2 : Fin 13) ∈ gjsSet6 := h ▸ (by decide : (2 : Fin 13) ∈ gjsSet4); revert this; decide
  · refine ⟨fun h => ?_, not_false⟩
    have : (1 : Fin 13) ∈ gjsSet6 := h ▸ (by decide : (1 : Fin 13) ∈ gjsSet5); revert this; decide

/-- Explicit weight-3 fractional coloring of `gjs13` placing weight `1/2` on each of the six
sets in `gjsCheatList`. -/
noncomputable def gjs13Cheat : FracColoring gjs13 where
  w I := if I ∈ gjsCheatList then (1 / 2 : ℝ) else 0
  nonneg I := by split_ifs <;> norm_num
  indep I hni := by
    split_ifs with h
    · exact absurd (gjsCheatList_indep I h) hni
    · rfl
  cover v := by
    have hnodup : gjsCheatList.Nodup := gjsCheatList_nodup
    have hcov2 : ∀ v : Fin 13, 2 ≤ (gjsCheatList.filter (fun I => decide (v ∈ I))).length := by
      intro v
      fin_cases v <;>
        simp [gjsCheatList, gjsSet1, gjsSet2, gjsSet3, gjsSet4, gjsSet5, gjsSet6]
    have hfilt : (univ.filter (fun I : Finset (Fin 13) => v ∈ I ∧ I ∈ gjsCheatList)).card =
        (gjsCheatList.filter (fun I => decide (v ∈ I))).length := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1
      ext I
      simp [and_comm]
    have hsum : ∑ I ∈ univ.filter (fun I : Finset (Fin 13) => v ∈ I),
        (if I ∈ gjsCheatList then (1 / 2 : ℝ) else 0) =
        ((univ.filter (fun I : Finset (Fin 13) => v ∈ I ∧ I ∈ gjsCheatList)).card : ℝ) * (1 / 2) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hfilt]
    have h2 : (2 : ℝ) ≤ ((gjsCheatList.filter (fun I => decide (v ∈ I))).length : ℝ) := by
      exact_mod_cast hcov2 v
    linarith

lemma gjs13Cheat_weight : gjs13Cheat.weight = 3 := by
  have hnodup : gjsCheatList.Nodup := gjsCheatList_nodup
  have hlen : gjsCheatList.length = 6 := rfl
  have hcard : (univ.filter (fun I : Finset (Fin 13) => I ∈ gjsCheatList)).card = 6 := by
    rw [← hlen, ← List.toFinset_card_of_nodup hnodup]
    apply congrArg Finset.card; ext I; simp
  show ∑ I : Finset (Fin 13), (if I ∈ gjsCheatList then (1 / 2 : ℝ) else 0) = 3
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  norm_num

/-- `χ_f(gjs13) = 3`. -/
theorem gjs13_chi_eq_three : fracChromaticNumber gjs13 = 3 := by
  apply le_antisymm
  · exact (fracChromaticNumber_le gjs13Cheat).trans_eq gjs13Cheat_weight
  · apply le_fracChromaticNumber
    intro f
    have htri : gjs13.Adj 0 4 ∧ gjs13.Adj 0 8 ∧ gjs13.Adj 4 8 := by decide
    have hle1 : ∀ I : Finset (Fin 13), f.w I ≠ 0 →
        (if (0 : Fin 13) ∈ I then (1 : ℝ) else 0) +
        (if (4 : Fin 13) ∈ I then 1 else 0) +
        (if (8 : Fin 13) ∈ I then 1 else 0) ≤ 1 := by
      intro I hI
      have hind : gjs13.IsIndepSet (I : Set (Fin 13)) := by
        by_contra hn; exact hI (f.indep I hn)
      by_cases h0 : (0 : Fin 13) ∈ I
      · have h4 : (4 : Fin 13) ∉ I := fun h => hind h0 h (by decide) htri.1
        have h8 : (8 : Fin 13) ∉ I := fun h => hind h0 h (by decide) htri.2.1
        simp [h0, h4, h8]
      · by_cases h4 : (4 : Fin 13) ∈ I
        · have h8 : (8 : Fin 13) ∉ I := fun h => hind h4 h (by decide) htri.2.2
          simp [h0, h4, h8]
        · by_cases h8 : (8 : Fin 13) ∈ I <;> simp [h0, h4, h8]
    have hsum : (3 : ℝ) ≤ ∑ I, f.w I *
        ((if (0 : Fin 13) ∈ I then (1 : ℝ) else 0) +
         (if (4 : Fin 13) ∈ I then 1 else 0) +
         (if (8 : Fin 13) ∈ I then 1 else 0)) := by
      have c0 := f.cover 0; have c4 := f.cover 4; have c8 := f.cover 8
      have eq0 : ∑ I ∈ univ.filter (fun I : Finset (Fin 13) => (0 : Fin 13) ∈ I), f.w I =
          ∑ I, f.w I * (if (0 : Fin 13) ∈ I then 1 else 0) := by simp [Finset.sum_filter, mul_ite]
      have eq4 : ∑ I ∈ univ.filter (fun I : Finset (Fin 13) => (4 : Fin 13) ∈ I), f.w I =
          ∑ I, f.w I * (if (4 : Fin 13) ∈ I then 1 else 0) := by simp [Finset.sum_filter, mul_ite]
      have eq8 : ∑ I ∈ univ.filter (fun I : Finset (Fin 13) => (8 : Fin 13) ∈ I), f.w I =
          ∑ I, f.w I * (if (8 : Fin 13) ∈ I then 1 else 0) := by simp [Finset.sum_filter, mul_ite]
      simp only [mul_add, Finset.sum_add_distrib]
      linarith
    refine hsum.trans (Finset.sum_le_sum fun I _ => ?_)
    by_cases hI : f.w I = 0
    · simp [hI]
    · nlinarith [f.nonneg I, hle1 I hI]

/-- **GJS-13 fractional cheating** (`Proposition~\ref{planar-obstruction}(b)`):
there is an optimal (weight-3) fractional coloring of `gjs13` placing total weight `2`
on independent sets violating `(0 ∈ I ↔ 2 ∈ I) ∧ (1 ∈ I ↔ 3 ∈ I)`. -/
theorem gjs13_fractional_cheat :
    ∃ f : FracColoring gjs13, f.weight = fracChromaticNumber gjs13 ∧
      ∑ I ∈ univ.filter (fun I : Finset (Fin 13) =>
        ¬ (((0 : Fin 13) ∈ I ↔ (2 : Fin 13) ∈ I) ∧ ((1 : Fin 13) ∈ I ↔ (3 : Fin 13) ∈ I))),
        f.w I = 2 := by
  refine ⟨gjs13Cheat, gjs13Cheat_weight.trans gjs13_chi_eq_three.symm, ?_⟩
  have hnodup : gjsCheatList.Nodup := gjsCheatList_nodup
  have hbad : (gjsCheatList.filter (fun I =>
      !((decide ((0 : Fin 13) ∈ I) == decide ((2 : Fin 13) ∈ I)) &&
        (decide ((1 : Fin 13) ∈ I) == decide ((3 : Fin 13) ∈ I))))).length = 4 := by
    simp [gjsCheatList, gjsSet1, gjsSet2, gjsSet3, gjsSet4, gjsSet5, gjsSet6]
  have hcard : (univ.filter (fun I : Finset (Fin 13) =>
      ¬ (((0 : Fin 13) ∈ I ↔ (2 : Fin 13) ∈ I) ∧ ((1 : Fin 13) ∈ I ↔ (3 : Fin 13) ∈ I)) ∧
      I ∈ gjsCheatList)).card = 4 := by
    rw [← hbad, ← List.toFinset_card_of_nodup (hnodup.filter _)]
    apply congrArg Finset.card; ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      decide_eq_decide]
    tauto
  change ∑ I ∈ univ.filter (fun I : Finset (Fin 13) =>
      ¬ (((0 : Fin 13) ∈ I ↔ (2 : Fin 13) ∈ I) ∧ ((1 : Fin 13) ∈ I ↔ (3 : Fin 13) ∈ I))),
      (if I ∈ gjsCheatList then (1 / 2 : ℝ) else 0) = 2
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  norm_num

end PlanarObstruction

end FracDenom
