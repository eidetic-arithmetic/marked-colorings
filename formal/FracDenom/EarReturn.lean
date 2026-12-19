/-
An old walk of the right length is a retraction of the enlarged
graph. The fixed spine edge in each cell also has an eight-step
route, making every length from eight onwards possible.
-/
import FracDenom.EarGraph

open SimpleGraph
namespace FracDenom.Ear
open Theta

variable {V : Type} {G : SimpleGraph V} {a b : V} {n : ℕ}

theorem retract (w : G.Walk a b) (hw : w.length = n+1) :
    Retracts G (graph G a b n) := by
  let r : Vertex V n → V := Sum.elim id (fun i => w.getVert (i.val+1))
  have hr (i : ℕ) (hi : i ≤ n+1) : r (row a b n i) = w.getVert i := by
    by_cases hz : i = 0
    · subst i; rw [start,Walk.getVert_zero]; rfl
    by_cases hk : i ≤ n
    · rw [at_interior (by omega) hk]
      change w.getVert (i-1+1) = _
      rw [show i-1+1 = i by omega]
    · rw [show i = n+1 by omega,finish,← hw,Walk.getVert_length]; rfl
  have he (x y : Vertex V n) (e : (graph G a b n).Adj x y) : G.Adj (r x) (r y) := by
    rcases kinds e with ⟨_,_,hbase,rfl,rfl⟩|⟨i,hi,h⟩
    · exact hbase
    have h' := w.adj_getVert_succ (i := i) (by omega)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [hr _ (by omega),hr _ (by omega)]
    · exact h'
    · exact h'.symm
  exact ⟨includeOld G a b n,⟨r,fun e => he _ _ e⟩,fun _ => rfl⟩

theorem extend (e : G.Adj a b) (w : G.Walk a b) (j : ℕ) :
    ∃ p : G.Walk a b, p.length = w.length+2*j := by
  induction j with
  | zero => exact ⟨w,by simp⟩
  | succ j ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨(p.cons e.symm).cons e,by rw [Walk.length_cons,Walk.length_cons,hp]; omega⟩

def alternate : block.Walk 8 9 :=
  Walk.cons (show block.Adj 8 4 by decide)
    (Walk.cons (show block.Adj 4 0 by decide)
      (Walk.cons (show block.Adj 0 6 by decide)
        (Walk.cons (show block.Adj 6 1 by decide)
          (Walk.cons (show block.Adj 1 5 by decide)
            (Walk.cons (show block.Adj 5 11 by decide)
              (Walk.cons (show block.Adj 11 10 by decide)
                (Walk.cons (by decide) Walk.nil)))))))

theorem lengths (hn : 7 ≤ n) : ∃ w : block.Walk 8 9, w.length = n+1 := by
  have e : block.Adj 8 9 := by decide
  by_cases he : n%2 = 0
  · obtain ⟨p,hp⟩ := extend e (Walk.cons e Walk.nil) (n/2)
    rw [Walk.length_cons,Walk.length_nil] at hp
    exact ⟨p,by omega⟩
  · obtain ⟨p,hp⟩ := extend e alternate ((n-7)/2)
    rw [show alternate.length = 8 from rfl] at hp
    exact ⟨p,by omega⟩

theorem returns (G : SimpleGraph V) (t : Slots V) (v : V) (hn : 7 ≤ n) :
    Retracts (net G t) (graph (net G t) (v,8) (v,9) n) := by
  obtain ⟨p,hp⟩ := lengths hn
  have he : (p.map (copy G t v)).length = n+1 := by rw [Walk.length_map,hp]
  exact retract (p.map (copy G t v)) he

theorem spare [Fintype V] (G : SimpleGraph V) (t : Slots V) (v : V) (i : Pin) (hi : i = 8 ∨ i = 9) :
    ((net G t).neighborSet (v,i)).ncard ≤ 2 := by
  classical
  rw [← Girth.card_nbr]
  have hs : Girth.nbr (net G t) (v,i) ⊆ (near i).image (Prod.mk v) := by
    intro y hy
    rcases Girth.mem_nbr.mp hy with ⟨e,h⟩|⟨_,e,_⟩
    · exact Finset.mem_image.mpr ⟨y.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
        Prod.ext e rfl⟩
    · change i = pin (t v y.1) at e
      exact False.elim <| (show ∀ i : Pin, i = 8 ∨ i = 9 → ∀ p, i ≠ pin p by decide) i hi _ e
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by rcases hi with rfl|rfl <;> decide))

end FracDenom.Ear
