/-
Use two internal positions of the first long rung for the extra
path. It may have either parity. A return along a 6D+3 cycle makes
the enlarged graph retract onto the original in both settings.
-/
import FracDenom.LadderConnect
import FracDenom.LadderRead

open SimpleGraph Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned Port NoBridge TwoConnected)

variable {D n : ℕ} {V : Type} {G : SimpleGraph V} {t : Slots V}

def earA (D : ℕ) := pos D 1 1
def earB (D : ℕ) := pos D 1 2

theorem ear_edge (hd : 0 < D) : (block D).Adj (earA D) (earB D) :=
  rung (i := 1) (by omega) (j := 1) (by rw [show span D 1 = _ from long D 0]; omega)

theorem ear_spare (hd : 0 < D) (p : Pin D) (h : p = earA D ∨ p = earB D) : ¬ endPin p := by
  have hi : 1 ≤ 6*D := by omega
  have he : span D 1 = 4*D+1 := long D 0
  have ha : 1 ≤ span D 1 := by omega
  have hb : 2 ≤ span D 1 := by omega
  rcases h with rfl|rfl
  · rw [endPin,earA,row_pos hi,col_pos hi ha,he]; omega
  · rw [endPin,earB,row_pos hi,col_pos hi hb,he]; omega

theorem other_way (hd : 0 < D) :
    ∃ w : (block D).Walk (earA D) (earB D), w.length = 6*D+2 := by
  have hi : 1 ≤ 6*D := by omega
  have he : span D 1 = 4*D+1 := long D 0
  have h₁ : (block D).Adj (earA D) (left D 1) :=
    (rung hi (j := 0) (by omega)).symm
  have h₂ : (block D).Adj (left D 1) (left D 0) := (rail₀ (i := 0) (by omega)).symm
  have h₃ : (block D).Adj (right D 0) (right D 1) := rail₁ (i := 0) (by omega)
  obtain ⟨p,hp⟩ := vertical (D := D) (i := 0) (by omega)
  have tail : ∃ q : (block D).Walk (earB D) (right D 1), q.length = 4*D-1 := by
    unfold earB right
    have hh := along (G := block D) (m := 4*D-1) (fun j => pos D 1 (2+j))
      (fun j hj => rung hi (j := 2+j) (by omega))
    rwa [show 2+(4*D-1) = span D 1 by omega] at hh
  obtain ⟨q,hq⟩ := tail
  refine ⟨((p.append (Walk.cons h₃ q.reverse)).cons h₂).cons h₁,?_⟩
  rw [Walk.length_cons,Walk.length_cons,Walk.length_append,Walk.length_cons,Walk.length_reverse,
    hp,hq,show span D 0 = 2*D from short D 0]
  omega

theorem lengths (hd : 0 < D) (hn : 6*D+2 ≤ n) :
    ∃ w : (block D).Walk (earA D) (earB D), w.length = n+1 := by
  by_cases h : n%2 = 0
  · obtain ⟨p,hp⟩ := Ear.extend (ear_edge hd) (Walk.cons (ear_edge hd) Walk.nil) (n/2)
    rw [Walk.length_cons,Walk.length_nil] at hp
    exact ⟨p,by omega⟩
  · obtain ⟨q,hq⟩ := other_way hd
    obtain ⟨p,hp⟩ := Ear.extend (ear_edge hd) q ((n+1-(6*D+2))/2)
    exact ⟨p,by omega⟩

def pad (D : ℕ) (G : SimpleGraph V) (t : Slots V) (v : V) (n : ℕ) :=
  Ear.graph (net D G t) (v,earA D) (v,earB D) n

theorem returns (hd : 0 < D) (G : SimpleGraph V) (t : Slots V) (v : V) (hn : 6*D+2 ≤ n) :
    Retracts (net D G t) (pad D G t v n) := by
  obtain ⟨p,hp⟩ := lengths hd hn
  have he : (p.map (copy D G t v)).length = n+1 := by rw [Walk.length_map,hp]
  exact Ear.retract (p.map (copy D G t v)) he

theorem spare [Fintype V] (hd : 0 < D) (G : SimpleGraph V) (t : Slots V) (v : V)
    (p : Pin D) (h : p = earA D ∨ p = earB D) :
    ((net D G t).neighborSet (v,p)).ncard ≤ 2 := by
  classical
  have hp := ear_spare hd p h
  rw [← Girth.card_nbr]
  have hs : Girth.nbr (net D G t) (v,p) ⊆ (near p).image (Prod.mk v) := by
    intro y hy
    rcases Girth.mem_nbr.mp hy with ⟨e,f⟩|⟨_,e,_⟩
    · exact mem_image.mpr ⟨y.2,Girth.mem_nbr.mpr f,Prod.ext e rfl⟩
    · change p = corner D (t v y.1) at e
      exact (hp (e.symm ▸ (is_corner _ _).1)).elim
  exact (card_le_card hs).trans (card_image_le.trans (middle_size hp))

theorem retained [Fintype V] (hd : 0 < D) (h : NoBridge G) (ht : Assigned G t)
    (v : V) (hn : 3 ≤ n) : TwoConnected (pad D G t v n) := by
  have he : (net D G t).Adj (v,earA D) (v,earB D) := local_iff.mpr (ear_edge hd)
  have hc := connected hd (h.connected v) t
  have hc' := Ear.connected he.ne hc n
  have hs := Ear.survives he.ne hc (survives hd h ht) n
  have hne := ((Ear.includeOld _ (v,earA D) (v,earB D) n).map_adj he).ne
  let _ : Nontrivial (Ear.Vertex (Site D V) n) := ⟨_,_,hne⟩
  refine ⟨by rw [Fintype.card_sum,Fintype.card_fin]; omega,hc',fun z => ?_⟩
  obtain ⟨x,hx⟩ := hc'.preconnected.exists_adj_of_nontrivial z
  exact hs.connected hx

end FracDenom.Ladder
