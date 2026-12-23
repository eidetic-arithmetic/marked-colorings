/-
A vertex sum creates no shorter cycle. Collapse the other summand
to the joint. Every surviving edge has a unique preimage, so a
closed trail beginning on the chosen side remains a circuit.
-/
import FracDenom.Series

open SimpleGraph
namespace FracDenom.Girth

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {T : SimpleGraph U}
    {x y z : U} {g : ℕ}

structure Side (G : SimpleGraph V) (T : SimpleGraph U) (f : V ↪ U) (r : U → V) : Prop where
  step : ∀ {x y}, T.Adj x y → r x = r y ∨ (G.Adj (r x) (r y) ∧ f (r x) = x ∧ f (r y) = y)

variable {f : V ↪ U} {r : U → V}

theorem Side.collapse (h : Side G T f r) {w : T.Walk x y} (hw : w.IsTrail) :
    ∃ q : G.Walk (r x) (r y), q.IsTrail ∧ q.length ≤ w.length ∧
      ∀ u v, s(u,v) ∈ q.edges → s(f u,f v) ∈ w.edges := by
  induction w with
  | nil => exact ⟨.nil,by simp,le_rfl,by simp⟩
  | @cons x y z e w ih =>
    obtain ⟨q,hq,hl,he⟩ := ih hw.of_cons
    rcases h.step e with hm | ⟨hd,hx,hy⟩
    · refine ⟨q.copy hm.symm rfl,by simpa,?_,?_⟩
      · simpa using hl.trans (Nat.le_succ _)
      · intro u v huv
        rw [Walk.edges_copy] at huv
        exact List.mem_cons_of_mem _ (he u v huv)
    · refine ⟨q.cons hd,hq.cons hd ?_,by simpa using Nat.succ_le_succ hl,?_⟩
      · intro h'
        have := he _ _ h'
        rw [hx,hy] at this
        exact ((Walk.isTrail_cons ..).mp hw).2 this
      · intro u v huv
        rw [Walk.edges_cons,List.mem_cons] at huv ⊢
        rcases huv with ht|ht
        · have hh := congrArg (Sym2.map (⇑f)) ht
          simp only [Sym2.map_mk,hx,hy] at hh
          exact Or.inl hh
        · exact Or.inr (he _ _ ht)

theorem Side.long (h : Side G T f r) (hg : g ≤ G.egirth)
    {e : T.Adj x y} (hne : r x ≠ r y) {w : T.Walk y x} (hw : (w.cons e).IsTrail) :
    (g:ℕ∞) ≤ (w.cons e).length := by
  obtain ⟨hd,hx,hy⟩ := (h.step e).resolve_left hne
  obtain ⟨q,hq,hl,he⟩ := h.collapse hw.of_cons
  have hc : (q.cons hd).IsCircuit := by
    refine ⟨hq.cons hd ?_,by simp⟩
    intro h'
    have := he _ _ h'
    rw [hx,hy] at this
    exact ((Walk.isTrail_cons ..).mp hw).2 this
  refine (hg.trans hc.egirth_le_length).trans ?_
  exact_mod_cast Nat.succ_le_succ hl

theorem side {k : W ↪ U} (hr : Function.LeftInverse r f) (a : V) (hk : ∀ w, r (k w) = a) :
    Side G (G.map f ⊔ H.map k) f r := by
  constructor
  intro x y e
  rcases e with e|e
  · obtain ⟨u,v,he,rfl,rfl⟩ := (map_adj f _ _ _).mp e
    exact Or.inr (by rw [hr u,hr v]; exact ⟨he,rfl,rfl⟩)
  · obtain ⟨u,v,_,rfl,rfl⟩ := (map_adj k _ _ _).mp e
    exact Or.inl ((hk u).trans (hk v).symm)

theorem side_union {k : W ↪ U} {t : U → W} (hr : Function.LeftInverse r f)
    (ht : Function.LeftInverse t k) (a : V) (b : W) (hk : ∀ w, r (k w) = a)
    (hf : ∀ v, t (f v) = b) (hg : g ≤ G.egirth) (hh : g ≤ H.egirth) :
    g ≤ (G.map f ⊔ H.map k).egirth := by
  have hl := side (G := G) (H := H) hr a hk
  have hm : Side H (G.map f ⊔ H.map k) k t := by rw [sup_comm]; exact side ht b hf
  apply le_egirth.mpr
  intro x w hw
  cases w with
  | nil => exact (hw.ne_nil rfl).elim
  | cons e w =>
    rcases (show _ ∨ _ from e) with he|he
    · apply hl.long hg _ hw.isTrail
      obtain ⟨u,v,hu,h₁,h₂⟩ := (map_adj f _ _ _).mp he
      rw [← h₁,← h₂,hr u,hr v]
      exact hu.ne
    · apply hm.long hh _ hw.isTrail
      obtain ⟨u,v,hu,h₁,h₂⟩ := (map_adj k _ _ _).mp he
      rw [← h₁,← h₂,ht u,ht v]
      exact hu.ne

open Series in
theorem wedge [DecidableEq W] (a : V) (b : W) (hg : g ≤ G.egirth) (hh : g ≤ H.egirth) :
    g ≤ (graph G H a b).egirth := by
  let r : Vertex V b → V := Sum.elim id (fun _ => a)
  let t : Vertex V b → W := Sum.elim (fun _ => b) Subtype.val
  refine side_union (r := r) (t := t) (fun _ => rfl) ?_ a b ?_ (fun _ => rfl) hg hh
  · intro w; by_cases h : w = b <;> simp [right,t,h]
  · intro w; by_cases h : w = b <;> simp [right,r,h]

end FracDenom.Girth
