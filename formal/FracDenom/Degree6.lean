/-
Degrees of the split six-entry system.

The per-entry count of `Split.lean` (`locDeg`) for the six-entry system of `Palette6.lean`:

* a vertex table has each color twice, so a neighbouring copy contributes `4`;
* a vertex–vertex link contributes `2` (equal colors), a vertex–quota link at most `4`
  (`T` against rotations `≠ c`; an output vertex against `3` entries);
* a quota table has two links, hence two copies and one neighbouring copy: `5 + 5 + 4 = 14`.

So every entry has degree at most `5 + 2 · 4 + 4 = 17` (`degree_split6`).  Entries of base
copies of vertex tables, which are path ends, have at most `5 + 4 + 4 = 13` (`locDeg_vertex`).
-/
import FracDenom.Palette6
import FracDenom.Split

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

open Palette6 Signal

lemma card_mark {T : Type} [DecidableEq T] {b : ℕ} (t : T) (E : Finset (Fin b)) :
    (TableSystem.mark t E).card = E.card :=
  Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2

open LabeledSystem

section Deg17
variable {Var Cl Cl₂ J : Type} [Fintype Var] [DecidableEq Var] [Fintype Cl] [DecidableEq Cl]
  [Fintype Cl₂] [DecidableEq Cl₂]
  [Fintype J] [DecidableEq J]
variable (lit : Cl → Fin 3 → Var × Bool) (lit₂ : Cl₂ → Fin 2 → Var × Bool) (out : J → Var)
  (hq : J → ℕ)

local notation "L6" => system6 (Var := Var) (Cl := Cl) (Cl₂ := Cl₂) (J := J) lit lit₂ out hq
local notation "Lk6" => links6 (Var := Var) (Cl := Cl) (Cl₂ := Cl₂) (J := J) lit lit₂ out

lemma dif_vertex (x : U Var Cl Cl₂) (e : Fin 6) : (L6).dif (Sum.inl x) e = 4 := by
  have : ∀ e : Fin 6, (univ.filter fun e' => vlab6 e' ≠ vlab6 e).card = 4 := by decide
  exact this e

lemma dif_quota (j : J) (e : Fin 6) : (L6).dif (Sum.inr j) e ≤ 5 := (L6).dif_le _ _

lemma pal0_ne_litV (l : Var × Bool) : (pal 0 : U Var Cl Cl₂) ≠ litV l := by simp

lemma badCount6_le (hh : ∀ j, hq j ≤ 2) (t : Tab6 Var Cl Cl₂ J) (e : Fin 6) (s : Tab6 Var Cl Cl₂ J) :
    (L6).badCount t e s ≤ 4 := by
  classical
  unfold LabeledSystem.badCount
  rcases t with x | j <;> rcases s with y | j'
  · refine (Finset.card_le_card (t := univ.filter fun e' : Fin 6 => (vlab6 e').1 = (vlab6 e).1)
      ?_).trans (by rw [card_vlab6_color]; norm_num)
    intro e' he'
    have hb := (Finset.mem_filter.1 he').2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    dsimp only [system6] at hb
    rcases hb with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.symm
    · exact h
  · by_cases hx : x = pal 0
    · subst hx
      refine (Finset.card_le_card
        (t := univ.filter fun e' : Fin 6 => (qlab6 (hq j') e').1 ≠ (vlab6 e).1) ?_).trans ?_
      · intro e' he'
        have hb := (Finset.mem_filter.1 he').2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        dsimp only [system6] at hb
        rcases hb with h | h
        · exact h.elim
        · rcases h with ⟨-, h⟩ | ⟨h, -⟩
          · exact fun e => h e.symm
          · exact absurd h (pal0_ne_litV _)
      · have : ∀ h ≤ 2, ∀ e : Fin 6,
            (univ.filter fun e' : Fin 6 => (qlab6 h e').1 ≠ (vlab6 e).1).card ≤ 4 := by
          intro h hh; interval_cases h <;> decide
        exact this _ (hh j') e
    · refine (Finset.card_le_card (t := univ.filter fun e' : Fin 6 =>
        if (qlab6 (hq j') e').2 then (vlab6 e).1 ≠ (qlab6 (hq j') e').1 else (vlab6 e).1 = (qlab6 (hq j') e').1)
          ?_).trans ?_
      · intro e' he'
        have hb := (Finset.mem_filter.1 he').2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        dsimp only [system6] at hb
        rcases hb with h | h
        · exact h.elim
        · rcases h with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h hx
          · exact h
      · have : ∀ h ≤ 2, ∀ e : Fin 6, (univ.filter fun e' : Fin 6 =>
            if (qlab6 h e').2 then (vlab6 e).1 ≠ (qlab6 h e').1
            else (vlab6 e).1 = (qlab6 h e').1).card ≤ 4 := by
          intro h hh; interval_cases h <;> decide
        exact this _ (hh j') e
  · by_cases hy : y = pal 0
    · subst hy
      refine (Finset.card_le_card
        (t := univ.filter fun e' : Fin 6 => (vlab6 e').1 ≠ (qlab6 (hq j) e).1) ?_).trans ?_
      · intro e' he'
        have hb := (Finset.mem_filter.1 he').2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        dsimp only [system6] at hb
        rcases hb with h | h
        · rcases h with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · exact absurd h (pal0_ne_litV _)
        · exact h.elim
      · have : ∀ h ≤ 2, ∀ e : Fin 6,
            (univ.filter fun e' : Fin 6 => (vlab6 e').1 ≠ (qlab6 h e).1).card ≤ 4 := by
          intro h hh; interval_cases h <;> decide
        exact this _ (hh j) e
    · refine (Finset.card_le_card (t := univ.filter fun e' : Fin 6 =>
        if (qlab6 (hq j) e).2 then (vlab6 e').1 ≠ (qlab6 (hq j) e).1 else (vlab6 e').1 = (qlab6 (hq j) e).1)
          ?_).trans ?_
      · intro e' he'
        have hb := (Finset.mem_filter.1 he').2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        dsimp only [system6] at hb
        rcases hb with h | h
        · rcases h with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h hy
          · exact h
        · exact h.elim
      · have : ∀ h ≤ 2, ∀ e : Fin 6, (univ.filter fun e' : Fin 6 =>
            if (qlab6 h e).2 then (vlab6 e').1 ≠ (qlab6 h e).1
            else (vlab6 e').1 = (qlab6 h e).1).card ≤ 4 := by
          intro h hh; interval_cases h <;> decide
        exact this _ (hh j) e
  · simp [system6]

lemma nb_quota (j : J) : (nb Lk6 (Sum.inr j)).card ≤ 2 := by
  classical
  have hsub : nb Lk6 (Sum.inr j) ⊆
      {Sum.inl (pal 0), Sum.inl (litV (out j, true))} := by
    intro s hs
    simp only [nb, Finset.mem_image, Finset.mem_filter] at hs
    obtain ⟨⟨a, c⟩, ⟨hmem, ha⟩, rfl⟩ := hs
    simp only at ha; subst ha
    simp only [links6, linksBase6, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_univ, true_and, Prod.mk.injEq, Prod.swap] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with ((⟨p, -, h, -⟩ | h) | ⟨q, hq⟩) | ⟨p, hp, hp'⟩
    · exact absurd h (by simp)
    · exact absurd h.1 (by simp)
    · rcases q with q | q <;> simp only [qlinkOf6, Prod.mk.injEq] at hq <;>
        obtain ⟨h1, rfl⟩ := hq <;> simp_all
    · exfalso
      rcases hp with (⟨p', -, h⟩ | h) | ⟨q, hq⟩
      · rw [← h] at hp'; simp at hp'
      · rw [h] at hp'; simp at hp'
      · rw [← hq] at hp'
        rcases q with q | q <;> simp [qlinkOf6] at hp'
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

lemma locDeg_vertex (hh : ∀ j, hq j ≤ 2) (x : U Var Cl Cl₂) (i : ℕ) (e : Fin 6) :
    (L6).locDeg Lk6 (Sum.inl x) i e ≤ 9 + 4 * eqNb Lk6 (Sum.inl x) i := by
  unfold LabeledSystem.locDeg
  rw [dif_vertex]
  have := fun s => badCount6_le lit lit₂ out hq hh (Sum.inl x) e s
  split <;> [skip; have := this ‹_›] <;> omega

lemma locDeg_quota (hh : ∀ j, hq j ≤ 2) (j : J) (i : Fin (nCopies Lk6 (Sum.inr j))) (e : Fin 6) :
    (L6).locDeg Lk6 (Sum.inr j) i.val e ≤ 14 := by
  unfold LabeledSystem.locDeg
  have hd := dif_quota lit lit₂ out hq j e
  have hb := fun s => badCount6_le lit lit₂ out hq hh (Sum.inr j) e s
  have hn : nCopies Lk6 (Sum.inr j) ≤ 2 := by
    have := nb_quota lit lit₂ out j; unfold nCopies; omega
  have hi := i.isLt
  have he : eqNb Lk6 (Sum.inr j) i.val ≤ 1 := by unfold eqNb; split_ifs <;> omega
  have hm : eqNb Lk6 (Sum.inr j) i.val * (L6).dif (Sum.inr j) e ≤ 5 := by nlinarith
  split
  · omega
  · have := hb ‹_›; omega

theorem degree_split6 (hh : ∀ j, hq j ≤ 2) :
    DegLE ((L6).split Lk6).toTables.graph 17 := by
  refine (L6).degree_split_of Lk6 17 fun t i e => ?_
  rcases t with x | j
  · have := locDeg_vertex lit lit₂ out hq hh x i.val e
    have := LabeledSystem.eqNb_le Lk6 (Sum.inl x) i.val
    omega
  · exact (locDeg_quota lit lit₂ out hq hh j i e).trans (by norm_num)

end Deg17

end FracDenom
