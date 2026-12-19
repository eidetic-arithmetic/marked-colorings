/-
Gluing count programs along shared inputs.
No copies of pinned variables are allocated. Private variables belong
to exactly one component, so local integral extensions combine without
rescaling or compatibility conditions on private data.
-/
import FracDenom.ProgramCost

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Count

variable {X R : Type} {V : R → Type}

/-- A port map tells which variables of each component are shared inputs.
Variables mapped to none remain private to that component. -/
abbrev GlueVar (port : ∀ r, V r → Option X) :=
  X ⊕ (Σ r, {v : V r // port r v = none})

def glueMap (port : ∀ r, V r → Option X) (r : R) (v : V r) : GlueVar port :=
  match h : port r v with
  | some x => Sum.inl x
  | none => Sum.inr ⟨r, ⟨v, h⟩⟩

@[simp] lemma glueMap_some (port : ∀ r, V r → Option X) (r : R) (v : V r)
    (x : X) (h : port r v = some x) : glueMap port r v = Sum.inl x := by
  unfold glueMap; split <;> simp_all

@[simp] lemma glueMap_none (port : ∀ r, V r → Option X) (r : R) (v : V r)
    (h : port r v = none) : glueMap port r v = Sum.inr ⟨r, ⟨v,h⟩⟩ := by
  unfold glueMap; split <;> simp_all

variable [Fintype R]

noncomputable def glueProg (port : ∀ r, V r → Option X) (P : ∀ r, Prog (V r)) :
    Prog (GlueVar port) :=
  Prog.join ((univ : Finset R).toList.map fun r => (P r).map (glueMap port r))

/-- The global relations are exactly the component relations after renaming. -/
theorem glue_holds {K : Type} [Add K] [Zero K]
    (port : ∀ r, V r → Option X) (P : ∀ r, Prog (V r)) {s : K}
    (u : GlueVar port → K) :
    (glueProg port P).Holds s u ↔ ∀ r, (P r).Holds s (u ∘ glueMap port r) := by
  rw [glueProg, Prog.holds_join]
  constructor
  · intro h r
    exact Prog.holds_map.1 (h _ (List.mem_map.2 ⟨r, by simp, rfl⟩))
  · intro h Q hQ
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hQ
    exact Prog.holds_map.2 (h r)

/-- Every global solution restricts to a solution of every component. -/
theorem glue_sound {K : Type} [Add K] [Zero K] [LE K]
    (port : ∀ r, V r → Option X) (P : ∀ r, Prog (V r)) {s : K}
    {u : GlueVar port → K} (h : (glueProg port P).Sol s u) (r : R) :
    (P r).Sol s (u ∘ glueMap port r) :=
  ⟨(glue_holds port P u).1 h.1 r, fun v => h.2 (glueMap port r v)⟩

/-- Conversely, local solutions which agree on their shared inputs glue at
the same scale. This works over any ordered coefficient domain used by Sol. -/
theorem glue_complete {K : Type} [Add K] [Zero K] [LE K]
    (port : ∀ r, V r → Option X) (P : ∀ r, Prog (V r)) {s : K}
    (z : X → K) (hz : ∀ x, 0 ≤ z x ∧ z x ≤ s)
    (a : ∀ r, V r → K) (ha : ∀ r, (P r).Sol s (a r))
    (hc : ∀ r v x, port r v = some x → a r v = z x) :
    ∃ u : GlueVar port → K, (glueProg port P).Sol s u ∧ ∀ x, u (Sum.inl x) = z x := by
  let u : GlueVar port → K := fun v => match v with
    | Sum.inl x => z x
    | Sum.inr ⟨r,v⟩ => a r v.val
  have hmap : ∀ r, u ∘ glueMap port r = a r := by
    intro r
    funext v
    cases h : port r v with
    | none => rw [Function.comp_apply, glueMap_none port r v h]
    | some x => rw [Function.comp_apply, glueMap_some port r v x h]; exact (hc r v x h).symm
  refine ⟨u, ⟨(glue_holds port P u).2 (fun r => ?_), ?_⟩, fun _ => rfl⟩
  · rw [hmap]; exact (ha r).1
  · rintro (x | ⟨r,v⟩)
    · exact hz x
    · exact (ha r).2 v.val

section Cost

variable [Fintype X] [∀ r, Fintype (V r)]

lemma glue_card_le (port : ∀ r, V r → Option X) :
    Fintype.card (GlueVar port) ≤ Fintype.card X + ∑ r, Fintype.card (V r) := by
  simp only [GlueVar, Fintype.card_sum, Fintype.card_sigma]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun r _ =>
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective) _

/-- The outer vertex overhead is incurred once; all constraints are counted
componentwise. -/
theorem glue_cost (port : ∀ r, V r → Option X) (P : ∀ r, Prog (V r)) :
    Base3.cost (glueProg port P) ≤ 12 + 6 * Fintype.card X + ∑ r, Base3.cost (P r) := by
  classical
  have he : (glueProg port P).eqs.length = ∑ r, (P r).eqs.length := by
    simp [glueProg, Prog.join, Prog.map, List.length_flatMap]
  have ha : (glueProg port P).adds.length = ∑ r, (P r).adds.length := by
    simp [glueProg, Prog.join, Prog.map, List.length_flatMap]
  have hf : (glueProg port P).fulls.length = ∑ r, (P r).fulls.length := by
    simp [glueProg, Prog.join, Prog.map, List.length_flatMap]
  have hz : (glueProg port P).zeros.length = ∑ r, (P r).zeros.length := by
    simp [glueProg, Prog.join, Prog.map, List.length_flatMap]
  have hc := glue_card_le port
  unfold Base3.cost
  rw [he, ha, hf, hz]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- All summands in the local overhead are nonnegative.
  omega

end Cost

end FracDenom.Count
