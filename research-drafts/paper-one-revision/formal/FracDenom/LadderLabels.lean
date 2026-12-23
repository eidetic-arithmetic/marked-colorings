/-
The end pairs form one matching, the original edges another.
The two alternate on every cycle. Consequently only two disjoint
batches of D labels are needed, however large D is.
-/
import FracDenom.ThetaGraph

open SimpleGraph
namespace FracDenom.Ladder
open Theta

variable {V : Type} {G : SimpleGraph V} {t : Slots V}

def mate : Port → Port := ![1,0,3,2]
theorem mate_mate : ∀ p, mate (mate p) = p := by decide
theorem mate_ne : ∀ p, p ≠ mate p := by decide

def wires (G : SimpleGraph V) (t : Slots V) : SimpleGraph (V × Port) where
  Adj x y := (x.1 = y.1 ∧ mate x.2 = y.2) ∨
    (G.Adj x.1 y.1 ∧ t x.1 y.1 = x.2 ∧ t y.1 x.1 = y.2)
  symm := ⟨by
    rintro x y (⟨h,e⟩|⟨h,a,b⟩)
    · exact .inl ⟨h.symm,by rw [← e,mate_mate]⟩
    · exact .inr ⟨h.symm,b,a⟩⟩
  loopless := ⟨by
    rintro x (⟨_,e⟩|⟨e,_⟩)
    · exact mate_ne _ e.symm
    · exact e.ne rfl⟩

theorem alternate (ht : Assigned G t) {x y z : V × Port} (e : (wires G t).Adj x y)
    (f : (wires G t).Adj y z) (hn : x ≠ z) : x.1 = y.1 ↔ y.1 ≠ z.1 := by
  rcases e.symm with ⟨e,he⟩|⟨e,ha,hb⟩ <;> rcases f with ⟨f,hf⟩|⟨f,hc,hd⟩
  · exact (hn (Prod.ext (e.symm.trans f) (he.symm.trans hf))).elim
  · exact iff_of_true e.symm f.ne
  · exact iff_of_false e.ne.symm (not_not.mpr f)
  · have h := ht _ _ _ e f (ha.trans hc.symm)
    exact (hn (Prod.ext h (by rw [← hb,← hd,h]))).elim

theorem even_alternating {α : Type} (H : SimpleGraph α) (M : α → α → Prop)
    (step : ∀ {x y z}, H.Adj x y → H.Adj y z → x ≠ z → (M x y ↔ ¬ M y z)) :
    H.IsBipartite := by
  apply isBipartite_iff_forall_walk_even_length.mpr
  intro v w
  rw [Nat.even_iff]
  by_contra hn
  obtain ⟨r,h⟩ : ∃ r, Two.First H r :=
    (Two.alternatives _).resolve_left fun hg => hg (w.length/2) ⟨v,w,by omega⟩
  obtain ⟨x,p,hp⟩ := h.1
  have hr := h.pos
  let a := fun i => M (p.getVert i) (p.getVert (i+1))
  have flip (i) (hi : i < 2*r) : a i ↔ ¬ a (i+1) := by
    refine step (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega)) ?_
    by_cases hx : i+2 < p.length
    · exact h.different p hp (by omega) hx
    rw [(p.getVert_of_length_le (by omega : p.length ≤ i+1+1)).trans p.getVert_zero.symm]
    exact (h.different p hp (by omega) (by omega)).symm
  have same (j) (hj : j ≤ r) : a 0 ↔ a (2*j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [ih (by omega),flip _ (by omega),flip _ (by omega),not_not]
      rw [show 2*(j+1) = 2*j+1+1 by omega]
  have wrap : a (2*r) ↔ ¬ a 0 := by
    have h₁ := p.adj_getVert_succ (i := 2*r) (by omega)
    rw [← hp,p.getVert_length.trans p.getVert_zero.symm] at h₁
    unfold a
    rw [← hp,p.getVert_length.trans p.getVert_zero.symm]
    exact step h₁ (p.adj_getVert_succ (by omega)) (h.different p hp (by omega) (by omega)).symm
  exact iff_not_self (Iff.trans (same r le_rfl) wrap)

theorem even_wires (ht : Assigned G t) : (wires G t).IsBipartite :=
  even_alternating _ (fun x y => x.1 = y.1) (alternate ht)

theorem flags (ht : Assigned G t) : ∃ f : V → Port → Fin 2,
    (∀ v p, f v p ≠ f v (mate p)) ∧ (∀ x y, G.Adj x y → f x (t x y) ≠ f y (t y x)) := by
  obtain ⟨C⟩ := even_wires ht
  exact ⟨fun v p => C (v,p),fun _ _ => C.valid (.inl ⟨rfl,rfl⟩),
    fun _ _ e => C.valid (.inr ⟨e,rfl,rfl⟩)⟩

end FracDenom.Ladder
