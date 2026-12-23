/-
Pasting along two nonadjacent vertices. We impose the girth
test after insertion, so the distance required for pasting
is automatic before insertion.
-/
import FracDenom.CriticalEdge

open SimpleGraph Finset
namespace FracDenom.Critical
open Girth Swing

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V} {u v : W} {g D d : ℕ}

structure Place (G : SimpleGraph V) (x y : V) (g D : ℕ) : Prop where
  connected : G.Connected
  distinct : x ≠ y
  missing : ¬G.Adj x y
  degree : DegLE G D
  girth : (g+1:ℕ) ≤ (G ⊔ edge x y).egirth

theorem Place.far (h : Place G x y g D) : Far G g x y := by
  classical
  let i : G →g G ⊔ edge x y := ⟨id,fun e => Or.inl e⟩
  have he : (G ⊔ edge x y).Adj x y :=
    Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h.distinct⟩)
  intro w
  let a := w.bypass
  have hc : ((a.map i).cons he.symm).IsCircuit := by
    refine ⟨(w.bypass_isPath.isTrail.map (f := i) Function.injective_id).cons he.symm ?_,by simp⟩
    intro hp
    rw [Sym2.eq_swap] at hp
    have ht : s(x,y) ∈ a.edges := by simpa [i] using hp
    exact h.missing (a.adj_of_mem_edges ht)
  have ht : g+1 ≤ ((a.map i).cons he.symm).length := by
    exact_mod_cast h.girth.trans hc.egirth_le_length
  rw [Walk.length_cons,Walk.length_map] at ht
  exact (Nat.le_of_succ_le_succ ht).trans w.length_bypass_le_length

theorem Place.lower (h : Place G x y g D) : (g+1:ℕ) ≤ G.egirth :=
  h.girth.trans (egirth_anti le_sup_left)

theorem Place.install [Fintype V] [Fintype W]
    (p : Place G x y (g+1) D) (q : Place H u v (g+1) d) :
    Place (Paste.graph G H (marks_inj p.distinct) (marks u v))
      (Paste.left V (marks u v) x) (Paste.left V (marks u v) y) g (D+d) := by
  let : Nonempty V := ⟨x⟩
  let a := marks x y
  let b := marks u v
  have ha := marks_inj p.distinct
  have hb := marks_inj q.distinct
  have h1 : Paste.right ha b u = Paste.left V b x := Paste.meet ha hb false
  have h2 : Paste.right ha b v = Paste.left V b y := Paste.meet ha hb true
  refine ⟨Paste.connected ha hb p.connected q.connected,
    fun e => p.distinct ((Paste.left V b).injective e),?_,
    Paste.degree ha p.degree q.degree,?_⟩
  · rintro (e|e)
    · exact p.missing (map_adj_apply.mp e)
    rw [← h1,← h2] at e
    exact q.missing (map_adj_apply.mp e)
  have hf : ∀ i j, i ≠ j → Far G (g+1) (a i) (a j) := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact p.far
    · exact p.far.symm
    · exact (h rfl).elim
  have hw := Paste.wide ha hb (show (g+1:ℕ) ≤ G.egirth from
    (by exact_mod_cast Nat.le_succ (g+1) : ((g+1:ℕ) : ℕ∞) ≤ ↑(g+1+1:ℕ)).trans p.lower)
    q.girth hf
  refine hw.trans (egirth_anti (sup_le (sup_le le_sup_left
    ((embed_mono _ le_sup_left).trans le_sup_right)) ((edge_le_iff _).mpr (Or.inr ?_))))
  rw [← h1,← h2]
  exact Or.inr (map_adj_apply.mpr (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,q.distinct⟩)))

end FracDenom.Critical
