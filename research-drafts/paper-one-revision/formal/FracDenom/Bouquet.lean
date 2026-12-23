/-
Repeated pasting at a common set of named vertices.
-/
import FracDenom.FullPaste

open SimpleGraph Finset
namespace FracDenom.Bouquet

variable {M D V Ω : Type} (G : SimpleGraph V) {b : D → V} (hb : Function.Injective b)
    {s : ℕ}

abbrev Vertex (M : Type) (b : D → V) := D ⊕ M × {v // v ∉ Set.range b}

open Classical in
noncomputable def put (b : D → V) (i : M) (v : V) : Vertex M b :=
  if h : v ∈ Set.range b then .inl h.choose else .inr (i,⟨v,h⟩)

include hb in
@[simp] theorem joint (i : M) (t : D) : put b i (b t) = Sum.inl t := by
  have h : b t ∈ Set.range b := ⟨t,rfl⟩
  unfold put; rw [dite_eq_left h,hb h.choose_spec]

theorem own (i : M) {v : V} (h : v ∉ Set.range b) :
    put b i v = Sum.inr (i,⟨v,h⟩) := by unfold put; rw [dite_eq_right h]

theorem recover (i : M) (v : V) :
    Sum.elim b (fun u : M × {v // v ∉ Set.range b} => u.2.val) (put b i v) = v := by
  unfold put
  split
  · rename_i h; exact h.choose_spec
  · rfl

theorem distinguish (i j : M) {v w : V} (h : put b i v = put b j w) : v = w := by
  rw [← recover (b := b) i v,h,recover]

def graph (M : Type) (b : D → V) : SimpleGraph (Vertex M b) where
  Adj x y := ∃ i : M, ∃ v w, G.Adj v w ∧ put b i v = x ∧ put b i w = y
  symm := ⟨by
    rintro _ _ ⟨i,v,w,e,rfl,rfl⟩
    exact ⟨i,w,v,e.symm,rfl,rfl⟩⟩
  loopless := ⟨by
    rintro _ ⟨i,v,w,e,he,hf⟩
    exact e.ne (distinguish _ _ (he.trans hf.symm))⟩

noncomputable def inside (b : D → V) (i : M) : G →g graph G M b :=
  ⟨put b i,fun {v w} e => ⟨i,v,w,e,rfl,rfl⟩⟩

include hb in
theorem connected [Nonempty M] [Nonempty D] (hc : G.Connected) :
    (graph G M b).Connected := by
  obtain ⟨d⟩ := ‹Nonempty D›
  obtain ⟨m⟩ := ‹Nonempty M›
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl d,?_⟩
  rintro (t|⟨i,v⟩)
  · rw [← joint hb m d,← joint hb m t]
    exact (hc _ _).map (inside G b m)
  · rw [← joint hb i d,← own i v.property]
    exact (hc _ _).map (inside G b i)

include hb in
theorem combine (Z : D → Finset Ω) (hz : ∀ j, (Z j).card = s)
    (f : M → Fold G Ω s) (hf : ∀ i j, (f i).colors (b j) = Z j) :
    ∃ q : Fold (graph G M b) Ω s, (∀ j, q.colors (.inl j) = Z j) ∧
      ∀ i v, q.colors (put b i v) = (f i).colors v := by
  let C : Vertex M b → Finset Ω := Sum.elim Z fun u => (f u.1).colors u.2
  have he (i v) : C (put b i v) = (f i).colors v := by
    by_cases h : v ∈ Set.range b
    · obtain ⟨j,rfl⟩ := h
      rw [joint hb,hf]; rfl
    · rw [own i h]; rfl
  refine ⟨⟨C,?_,?_⟩,fun _ => rfl,he⟩
  · rintro (j|⟨i,v⟩)
    · exact hz _
    · exact (f i).size _
  · rintro _ _ ⟨i,v,w,e,rfl,rfl⟩
    rw [he,he]
    exact (f i).separate e

theorem order [Fintype M] [Fintype D] [Fintype V] [Fintype (Vertex M b)] :
    Fintype.card (Vertex M b) ≤ Fintype.card D + Fintype.card M * Fintype.card V := by
  rw [← Fintype.card_prod,← Fintype.card_sum]
  exact Fintype.card_le_of_injective
    (Sum.map id (Prod.map id (Subtype.val : {v // v ∉ Set.range b} → V)))
    (Sum.map_injective.mpr ⟨Function.injective_id,fun x y e =>
      Prod.ext (congrArg (@Prod.fst M V) e) (Subtype.ext (congrArg (@Prod.snd M V) e))⟩)

end FracDenom.Bouquet
