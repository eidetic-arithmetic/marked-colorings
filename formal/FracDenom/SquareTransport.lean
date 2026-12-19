/-
Deterministic transport along the square construction. The same restriction
of sets works at all real and integer optima.
-/
import FracDenom.SquareSync
import FracDenom.Fold

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V W U : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] {G : SimpleGraph V} {H : SimpleGraph W} {J : SimpleGraph U}
  {b c d : ℕ} {r : V → W} {p : W → U}

/-- Correspondence of all pair measurements simultaneously. -/
structure Transfers (G : SimpleGraph V) (b : ℕ) (H : SimpleGraph W) (c : ℕ) (r : V → W) :
    Prop where
  realUp : ∀ f : FracColoring G, f.weight = b → ∃ g : FracColoring H, g.weight = c ∧
    ∀ v w, eventMass g.w {r v} {r w} = eventMass f.w {v} {w}
  realDown : ∀ g : FracColoring H, g.weight = c → ∃ f : FracColoring G, f.weight = b ∧
    ∀ v w, eventMass f.w {v} {w} = eventMass g.w {r v} {r w}
  intUp : ∀ s, 1 ≤ s → ∀ f : IntColoring G b s, ∃ g : IntColoring H c s,
    ∀ v w, intEvent g.w {r v} {r w} = intEvent f.w {v} {w}
  intDown : ∀ s, 1 ≤ s → ∀ g : IntColoring H c s, ∃ f : IntColoring G b s,
    ∀ v w, intEvent f.w {v} {w} = intEvent g.w {r v} {r w}

theorem Transfers.trans (h : Transfers G b H c r) (h' : Transfers H c J d p) :
    Transfers G b J d (p ∘ r) where
  realUp f hf := by
    obtain ⟨g,hg,he⟩ := h.realUp f hf
    obtain ⟨l,hl,he'⟩ := h'.realUp g hg
    exact ⟨l,hl,fun v w => (he' (r v) (r w)).trans (he v w)⟩
  realDown l hl := by
    obtain ⟨g,hg,he'⟩ := h'.realDown l hl
    obtain ⟨f,hf,he⟩ := h.realDown g hg
    exact ⟨f,hf,fun v w => (he v w).trans (he' (r v) (r w))⟩
  intUp s hs f := by
    obtain ⟨g,he⟩ := h.intUp s hs f
    obtain ⟨l,he'⟩ := h'.intUp s hs g
    exact ⟨l,fun v w => (he' (r v) (r w)).trans (he v w)⟩
  intDown s hs l := by
    obtain ⟨g,he'⟩ := h'.intDown s hs l
    obtain ⟨f,he⟩ := h.intDown s hs g
    exact ⟨f,fun v w => (he v w).trans (he' (r v) (r w))⟩

/-- Every vertex belongs to a clique of the specified order. -/
def Covered (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ v, ∃ K : Finset V, v ∈ K ∧ K.card = b ∧ G.IsClique (K : Set V)

namespace Square
noncomputable section

variable (G) {k t : ℕ} (L : Layout k t)

/-- At each vertex choose the other k vertices of a clique. -/
structure Frame (G : SimpleGraph V) (k : ℕ) where
  other : V → Fin k → V
  away : ∀ v c, G.Adj v (other v c)
  pair : ∀ v a b, a ≠ b → G.Adj (other v a) (other v b)

def frame (h : Covered G (k+1)) : Frame G k := by
  choose K hm hc ht using h
  have he (v : V) : Fintype.card ↥((K v).erase v) = k := by
    rw [Fintype.card_coe,card_erase_of_mem (hm v),hc,Nat.add_sub_cancel]
  let e := fun v => (Fintype.equivFinOfCardEq (he v)).symm
  have mem (v) (i) := mem_erase.mp (e v i).property
  exact ⟨fun v i => (e v i).val,fun v i => ht v (hm v) (mem v i).2 (mem v i).1.symm,
    fun v i j hne => ht v (mem v i).2 (mem v j).2
      (fun hij => hne ((e v).injective (Subtype.ext hij)))⟩

variable {G} (F : Frame G k)

def read : Vertex G k t → V
  | (i,.inl c) => F.other i.1 c
  | (i,.inr _) => i.1

@[simp] lemma read_mark (v : V) : read F (mark G L v) = v := rfl

lemma read_adj {x y : Vertex G k t} (h : (graph G L).Adj x y) : G.Adj (read F x) (read F y) := by
  obtain ⟨i,c|a⟩ := x
  all_goals obtain ⟨j,d|b⟩ := y
  · change i = j ∧ c ≠ d at h
    obtain ⟨rfl,hne⟩ := h
    exact F.pair _ _ _ hne
  · have he : j.1 = i.1 := h.elim (fun e => congrArg Sigma.fst e) (fun e => e.1.1)
    change G.Adj (F.other i.1 c) j.1
    rw [he]; exact (F.away _ _).symm
  · have he : i.1 = j.1 := h.elim (fun e => congrArg Sigma.fst e) (fun e => e.1.1)
    change G.Adj i.1 (F.other j.1 d)
    rw [he]; exact F.away _ _
  · exact h.1.adj

open ColoringTransport

theorem retract (I : Finset V) : preSet (mark G L) (preSet (read F) I) = I := by
  ext v; simp

theorem transfers (h : Covered G (k+1)) :
    Transfers G (k+1) (graph G L) (k+1) (mark G L) where
  realUp f hf := by
    let r := read (t := t) (frame G h)
    refine ⟨pullFrac r (read_adj L (frame G h)) f,(pullFrac_weight _ _ f).trans hf,fun v w => ?_⟩
    apply event_push; intro I _
    simp [MeetsBoth, Finset.Nonempty,r]
  realDown g hg := by
    refine ⟨frac g (preSet (mark G L)) (mark G L) (independent g hg)
      (fun I _ x => mem_preSet _ I x),(frac_weight _ _ _ _ _).trans hg,fun v w => ?_⟩
    apply event_push; intro I _
    simp [MeetsBoth, Finset.Nonempty]
  intUp s _ f := by
    refine ⟨pullInt _ (read_adj L (frame G h)) f,fun v w => ?_⟩
    apply intEvent_push; intro I _
    simp [MeetsBoth, Finset.Nonempty]
  intDown s hs g := by
    have hi (I) (hI : g.w I ≠ 0) := independent (IntColoring.toFrac hs g)
      (IntColoring.toFrac_weight hs g) I (div_ne_zero (by exact_mod_cast hI)
        (by exact_mod_cast (by omega : s ≠ 0)))
    refine ⟨int g (preSet (mark G L)) (mark G L) hi (fun I _ x => mem_preSet _ I x),fun v w => ?_⟩
    apply intEvent_push; intro I _
    simp [MeetsBoth, Finset.Nonempty]

theorem lift_fold {I : Type} {s n : ℕ} {a : V} {b : I → V} {z : I → ℕ}
    (h : Covered G (k+1)) (hz : Occurs G a b s n z) :
    Occurs (graph G L) (mark G L a) (mark G L ∘ b) s n z :=
  Occurs.pull (read (t := t) (frame G h)) (fun _ _ e => read_adj L (frame G h) e) _ _ hz

variable (G)

lemma within (hk : 0 < k) (i : Block G) (a b : Fin t) :
    (graph G L).Reachable (tip G i a) (tip G i b) := by
  have h (d : Fin t) : (graph G L).Adj (tip G i d) (hub G i ⟨0,hk⟩) := Or.inl rfl
  exact (h a).reachable.trans (h b).symm.reachable

lemma path (hk : 0 < k) (v : V) (j : Fin (PortChain.slots G v + 1)) :
    (graph G L).Reachable (tip G ⟨v,0⟩ (key L)) (tip G ⟨v,j⟩ (key L)) := by
  induction j using Fin.induction with
  | zero => exact .rfl
  | succ j ih =>
    let c : Fin k := ⟨0,hk⟩
    have e : (graph G L).Adj (tip G ⟨v,j.castSucc⟩ (L (.inl c)).1) (hub G ⟨v,j.succ⟩ c) :=
      Or.inr ⟨⟨rfl,rfl⟩,rfl⟩
    have h : (graph G L).Adj (hub G ⟨v,j.succ⟩ c) (tip G ⟨v,j.succ⟩ (key L)) := Or.inl rfl
    exact ((ih.trans (within G L hk _ _ _)).trans e.reachable).trans h.reachable

lemma from_mark (hk : 0 < k) (i : Block G) :
    (graph G L).Reachable (mark G L i.1) (tip G i (key L)) :=
  (path G L hk i.1 (Fin.last _)).symm.trans (path G L hk i.1 i.2)

lemma mark_reachable (hk : 0 < k) {v w : V} (h : G.Reachable v w) :
    (graph G L).Reachable (mark G L v) (mark G L w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons e _ ih =>
    exact (((from_mark G L hk (incident G e)).trans (edge G L e).reachable).trans
      (from_mark G L hk (incident G e.symm)).symm).trans ih

theorem connected (hk : 0 < k) (h : G.Connected) : (graph G L).Connected := by
  obtain ⟨v⟩ := h.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨mark G L v,?_⟩
  rintro ⟨i,c|a⟩
  · have e : (graph G L).Adj (tip G i (key L)) (hub G i c) := Or.inl rfl
    exact ((mark_reachable G L hk (h v i.1)).trans (from_mark G L hk i)).trans e.reachable
  · exact ((mark_reachable G L hk (h v i.1)).trans (from_mark G L hk i)).trans (within G L hk i _ a)

theorem spread [DecidableRel G.Adj] (h : Covered G (k+1)) (hk : 0 < k) (ht : k < t*t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (r : V → W),
      Function.Injective r ∧ Covered H (k+1) ∧ (G.Connected → H.Connected) ∧
      Fintype.card W = (k+t)*(Fintype.card V + 2*G.edgeFinset.card) ∧
      DegLE H (k+t) ∧ (∀ v, (H.neighborSet (r v)).ncard = k) ∧
      (∀ v w, ¬ H.Adj (r v) (r w)) ∧ (∀ v w, v ≠ w → DegLE (joinAB H {r v} {r w}) (k+t)) ∧
      Transfers G (k+1) H (k+1) r ∧
      ∃ ρ : W → V, Function.LeftInverse ρ r ∧ ∀ ⦃x y⦄, H.Adj x y → G.Adj (ρ x) (ρ y) :=
  let L := layout ht
  ⟨_,_,_,graph G L,mark G L,mark_injective G L,covered G L,connected G L hk,card G,
    degree G L,mark_degree G L,mark_independent G L,fun _ _ e => degree_join G L e,
    transfers L h,read (frame G h),read_mark L (frame G h),fun _ _ e => read_adj L (frame G h) e⟩

end
end Square
end FracDenom
