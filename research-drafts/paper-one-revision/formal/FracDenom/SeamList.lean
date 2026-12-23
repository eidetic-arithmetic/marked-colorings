/-
Finite certificates on a labelled piece. Each edge can be
listed in whichever direction is convenient for the coloring.
-/
import FracDenom.Seam
import FracDenom.EarConnect

open SimpleGraph Finset
namespace FracDenom.Seam

variable {V X : Type} [DecidableEq V]

def listed (E : List (V × V)) (x y : V) := (x,y) ∈ E ∨ (y,x) ∈ E

instance (E : List (V × V)) (x y : V) : Decidable (listed E x y) := by
  unfold listed; infer_instance

def drawing (E : List (V × V)) (h : ∀ v, (v,v) ∉ E) : SimpleGraph V where
  Adj := listed E
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun v e => h v (e.elim id id)⟩

instance (E : List (V × V)) (h : ∀ v, (v,v) ∉ E) :
    DecidableRel (drawing E h).Adj := fun x y => inferInstanceAs (Decidable (listed E x y))

omit [DecidableEq V] in
theorem by_edges {E : List (V × V)} {h : ∀ v, (v,v) ∉ E} {R : X → X → Prop}
    (hs : ∀ x y, R x y → R y x) {F : V → X}
    (hc : ∀ e ∈ E, R (F e.1) (F e.2)) : Valid (drawing E h) R F := by
  intro x y e
  rcases e with e|e
  · exact hc (x,y) e
  exact hs _ _ (hc (y,x) e)

def checkDegree (E : List (V × V)) (x : V) :=
  (E.filter fun p => decide (x = p.1 ∨ x = p.2)).length

theorem degree {E : List (V × V)} {h : ∀ v, (v,v) ∉ E} (x : V) :
    ((drawing E h).neighborSet x).ncard ≤ checkDegree E x := by
  let L := E.filter fun p => decide (x = p.1 ∨ x = p.2)
  let F (p : V × V) := if x = p.1 then p.2 else p.1
  have he : (drawing E h).neighborSet x ⊆ (↑(L.map F).toFinset : Set V) := by
    intro y e
    have hn : x ≠ y := (show (drawing E h).Adj x y from e).ne
    simp only [Finset.mem_coe,List.mem_toFinset,List.mem_map,L,List.mem_filter]
    rcases e with e|e
    · exact ⟨(x,y),⟨e,by simp⟩,by simp [F]⟩
    exact ⟨(y,x),⟨e,by simp⟩,by simp [F,hn]⟩
  apply le_trans (Set.ncard_le_ncard he)
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans_eq (List.length_map ..)

variable {G : SimpleGraph V}

omit [DecidableEq V] in
theorem survives_of_rank (G : SimpleGraph V) (p : V → V) (r : V → V → ℕ)
    (h : ∀ z x, x ≠ z → x ≠ p z → ∃ y, y ≠ z ∧ G.Adj x y ∧ r z y < r z x) :
    Theta.Survives G := by
  intro z P hs
  have hp (x : V) (hx : x ≠ z) : P x ↔ P (p z) := by
    induction x using WellFounded.induction (InvImage.wf (r z) Nat.lt_wfRel.wf) with
    | h x ih =>
      by_cases e : x = p z
      · rw [e]
      obtain ⟨y,hy,ha,hr⟩ := h z x hx e
      exact (hs x y hx hy ha).trans (ih y hr hy)
  exact fun x y hx hy => (hp x hx).trans (hp y hy).symm

end FracDenom.Seam
