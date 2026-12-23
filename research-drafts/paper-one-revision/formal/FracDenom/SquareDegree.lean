/-
Maximum degree k+t, and degree k at the representatives.
-/
import FracDenom.Square

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.Square
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {k t : ℕ} (L : Layout k t)

def hubs (k t : ℕ) (i : Block G) : Finset (Vertex G k t) := univ.image (hub G i)
def tips (k t : ℕ) (i : Block G) : Finset (Vertex G k t) := univ.image (tip G i)

@[simp] lemma mem_hubs {i j : Block G} {c : Fin k} :
    hub (t := t) G j c ∈ hubs G k t i ↔ i = j := by
  simp [hubs,hub]

@[simp] lemma mem_tips {i j : Block G} {a : Fin t} :
    tip (k := k) G j a ∈ tips G k t i ↔ i = j := by
  simp [tips,tip]

@[simp] lemma tip_not_hubs (i j : Block G) (a : Fin t) :
    tip G j a ∉ hubs G k t i := by
  simp [hubs,tip,hub]

lemma card_hubs (i : Block G) : (hubs G k t i).card = k := by
  have h : Function.Injective (hub (k := k) (t := t) G i) := by
    intro c d he; simpa [hub] using he
  rw [hubs,Finset.card_image_of_injective _ h,card_univ,Fintype.card_fin]

lemma card_tips (i : Block G) : (tips G k t i).card = t := by
  have h : Function.Injective (tip (k := k) (t := t) G i) := by
    intro c d he; simpa [tip] using he
  rw [tips,Finset.card_image_of_injective _ h,card_univ,Fintype.card_fin]

lemma hub_degree (i : Block G) (c : Fin k) :
    ((graph G L).neighborSet (hub G i c)).ncard ≤ k+t := by
  let X := (hubs G k t i).erase (hub G i c)
  let y := tip (k := k) G (prevBlock G i) (L (.inl c)).1
  have sub : (graph G L).neighborSet (hub G i c) ⊆
      ↑(insert y (X ∪ tips G k t i)) := by
    rintro ⟨j,d|a⟩ h
    · change i = j ∧ c ≠ d at h
      change hub G j d ∈ insert y (X ∪ tips G k t i)
      refine mem_insert.mpr (.inr (mem_union.mpr (.inl (mem_erase.mpr ⟨?_,?_⟩))))
      · intro he; exact h.2 (by simpa [hub,h.1] using he.symm)
      · exact (mem_hubs G).mpr h.1
    · change j = i ∨ Step G j i ∧ a = (L (.inl c)).1 at h
      change tip G j a ∈ insert y (X ∪ tips G k t i)
      rcases h with h|⟨h,rfl⟩
      · exact mem_insert.mpr (.inr (mem_union.mpr (.inr ((mem_tips G).mpr h.symm))))
      · exact mem_insert.mpr (.inl (by rw [← h.prev]))
  refine (ncard_le_finset sub).trans ((card_insert_le _ _).trans ?_)
  have hcard : X.card + 1 = k := (card_erase_add_one (by simp)).trans (card_hubs G i)
  have := Finset.card_union_le X (tips G k t i)
  rw [card_tips] at this
  omega

/-- The extra cell in the layout holds the old incidence. -/
def output (i : Block G) : Fin k ⊕ Unit → Vertex G k t
  | .inl c => hub G (nextBlock G i) c
  | .inr _ => tip G (partner G i) (key L)

lemma tip_degree (i : Block G) (a : Fin t) :
    ((graph G L).neighborSet (tip G i a)).ncard ≤ k+t := by
  have sub : (graph G L).neighborSet (tip G i a) ⊆
      ↑(hubs G k t i ∪ (row L a).image (output G L i)) := by
    rintro ⟨j,c|d⟩ h
    · change i = j ∨ Step G i j ∧ a = (L (.inl c)).1 at h
      change hub G j c ∈ hubs G k t i ∪ (row L a).image (output G L i)
      rcases h with h | ⟨h,rfl⟩
      · exact mem_union.mpr (.inl ((mem_hubs G).mpr h))
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨.inl c,by simp [row],
          by simp only [output,h.next]⟩))
    · change Pair G i j ∧ a = key L ∧ d = key L at h
      change tip G j d ∈ hubs G k t i ∪ (row L a).image (output G L i)
      obtain ⟨h,rfl,rfl⟩ := h
      exact mem_union.mpr (.inr (mem_image.mpr ⟨.inr (),mem_filter.mpr ⟨mem_univ _,rfl⟩,
        by simp only [output,h.partner]⟩))
  refine (ncard_le_finset sub).trans ((card_union_le _ _).trans ?_)
  rw [card_hubs]
  exact Nat.add_le_add_left (card_image_le.trans (row_le L a)) k

theorem degree : DegLE (graph G L) (k+t) := by
  rintro ⟨i,c|a⟩
  · exact hub_degree G L i c
  · exact tip_degree G L i a

lemma mark_neighbors (v : V) :
    (graph G L).neighborSet (mark G L v) = ↑(hubs G k t (last G v)) := by
  ext ⟨j,c|a⟩
  · change (last G v = j ∨ Step G (last G v) j ∧ _) ↔ hub G j c ∈ hubs G k t (last G v)
    rw [mem_hubs]; simp [last_step]
  · change (Pair G (last G v) j ∧ _) ↔ tip G j a ∈ hubs G k t (last G v)
    simp [last_pair]

theorem mark_degree (v : V) :
    ((graph G L).neighborSet (mark G L v)).ncard = k := by
  rw [mark_neighbors,Set.ncard_coe_finset,card_hubs]

theorem degree_join {v w : V} (hvw : v ≠ w) :
    DegLE (joinAB (graph G L) {mark G L v} {mark G L w}) (k+t) := by
  intro x
  refine (ncard_joinAB_le _ _ _ _).trans ?_
  have hne := (mark_injective G L).ne hvw
  have ht : 1 ≤ t := (key L).pos
  by_cases hv : x = mark G L v
  · subst x; simp [mark_degree,hne,ht]
  by_cases hw : x = mark G L w
  · subst x; simp [mark_degree,hne.symm,ht]
  simpa [hv,hw] using degree G L x

end
end FracDenom.Square
