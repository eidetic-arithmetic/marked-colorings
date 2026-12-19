/-
The cost of deleting balls from a graph of large girth.
The remainder can be estimated by any available edge bound.
-/
import FracDenom.BallLayer
import FracDenom.BallExterior

open SimpleGraph
namespace FracDenom.Balls
open PlanarEmbed

variable {V I : Type} [Fintype V] [Fintype I] [Nonempty I]
    {G : SimpleGraph V} {a : I → V} {L R g t : ℕ}

def allowance (N g k L R : ℕ) := 2*N/(g-2)+N/(R-L)+k.choose 2

theorem peel (hc : G.Connected) (hg : (g:ℕ∞) ≤ G.egirth) (a : I → V)
    (hl : L < R) (hr : 2*R < g) (hw : 4*R < g ∨ Fintype.card I ≤ 1) :
    ∃ U : Set V, U ⊆ Outside G a L ∧
      G.edgeSet.ncard+1+U.ncard ≤ Fintype.card V+Fintype.card V/(R-L)+
        (Fintype.card I).choose 2+(bulk G U).ncard := by
  obtain ⟨d,h⟩ := levels hc a
  obtain ⟨t,ht,ht',hn⟩ := thin d hl
  obtain ⟨S,hs,hf⟩ := h.forest t
  have hu := (Set.ncard_le_ncard (hf.cover h)).trans (Set.ncard_union_le ..)
  have hv := Set.ncard_union_le S (links G S t a)
  have he := count hg (t := t) (by omega) (by omega) S a
  have hb := total h (t := t) (by omega)
  refine ⟨exterior d t,h.outside ht,?_⟩
  omega

theorem rank (hc : G.Connected) (hg : (g:ℕ∞) ≤ G.egirth)
    (hp : IsPlanar (G.induce (Outside G a L)))
    (hl : L < R) (hr : 2*R < g) (hw : 4*R < g ∨ Fintype.card I ≤ 1) :
    G.edgeSet.ncard+1 ≤ Fintype.card V + allowance (Fintype.card V) g (Fintype.card I) L R := by
  obtain ⟨U,hU,he⟩ := peel hc hg a hl hr hw
  have ht := outside_edges (subplane hp hU) hg (by omega)
  unfold allowance
  omega

omit [Fintype I] [Nonempty I] in
theorem single (hc : G.Connected) (hg : (g:ℕ∞) ≤ G.egirth)
    {o : V} (hp : IsPlanar (G.induce {v | L < G.dist v o})) (hl : L < R) (hr : 2*R < g) :
    G.edgeSet.ncard+1 ≤ Fintype.card V + (2*Fintype.card V/(g-2)+Fintype.card V/(R-L)) := by
  have hh : Outside G (fun _ : Unit => o) L = {v | L < G.dist v o} := by ext; simp [Outside]
  rw [← hh] at hp
  simpa [allowance] using rank hc hg hp hl hr (Or.inr (by simp))

omit [Fintype I] [Nonempty I] in
theorem apex (hc : G.Connected) (hg : (g:ℕ∞) ≤ G.egirth)
    {o : V} (hp : IsPlanar (G.induce {v | v ≠ o})) (hl : 2 < g) :
    G.edgeSet.ncard+1 ≤ Fintype.card V + (2*Fintype.card V/(g-2)+Fintype.card V/((g-1)/2)) := by
  have hh : {v | 0 < G.dist v o} = {v | v ≠ o} := by
    ext; simp [pos_iff_ne_zero,hc.dist_eq_zero_iff]
  rw [← hh] at hp
  exact single hc hg hp (R := (g-1)/2) (by omega) (by omega)

end FracDenom.Balls
