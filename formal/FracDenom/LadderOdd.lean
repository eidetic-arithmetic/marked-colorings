/-
The odd girth is exactly 6D+3, independently of the input value.
Use the tight coloring of the disjoint ladders for the lower bound.
-/
import FracDenom.LadderGirth
import FracDenom.LadderSignal

open SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned)

variable {D : ℕ} {V : Type} {G : SimpleGraph V} {t : Slots V}

theorem pieces_fold (V : Type) (D : ℕ) :
    HasFold (Distant.pieces V (block D)) (3*D+1) (2*(3*D+1)+1) := by
  let t : Slots V := fun _ _ => 0
  have ht : Assigned (⊥ : SimpleGraph V) t := fun _ _ _ h => h.elim
  have h : HasFold (⊥ : SimpleGraph V) 1 3 :=
    ⟨Fin 3,inferInstance,rfl,⟨⟨fun _ => {0},fun _ => rfl,fun _ _ h => h.elim⟩⟩⟩
  have he : net D ⊥ t = Distant.pieces V (block D) := by ext; simp [net,Distant.pieces]
  rw [← he,show 3*D+1 = 1+D*3 by omega,show 2*(1+D*3)+1 = (2*D+1)*3 by omega]
  exact lift_fold D ht h le_rfl

theorem odd_pieces {r : ℕ} (h : Two.Loop (Distant.pieces V (block D)) r) : 3*D+1 ≤ r := by
  classical
  obtain ⟨z,w,hw⟩ := h
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := pieces_fold V D
  have hh := (Two.necessary (δ := 1) (s := 3*D+1) (G := Distant.pieces V (block D))
    (z := f.joint z z) ⟨Ω,_,_,f,hn,fun _ => rfl⟩).2.2.2 w hw
  simpa only [Fold.joint,Finset.inter_self,f.size,mul_one] using hh

theorem face (hd : 0 < D) : Two.Loop (block D) (3*D+1) := by
  obtain ⟨p,hp⟩ := vertical (D := D) (i := 0) (by omega)
  obtain ⟨q,hq⟩ := vertical (D := D) (i := 1) (by omega)
  let w := p.append (Walk.cons (rail₁ (D := D) (i := 0) (by omega))
    (q.reverse.concat (rail₀ (D := D) (i := 0) (by omega)).symm))
  refine ⟨_,w,?_⟩
  unfold w
  rw [Walk.length_append,Walk.length_cons,Walk.length_concat,Walk.length_reverse,hp,hq]
  rw [show span D 0 = 2*D from short D 0,show span D 1 = 4*D+1 from long D 0]
  omega

theorem first_cycle {r : ℕ} (h : Two.First G r) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*r+1 := by
  obtain ⟨f,hi,hf⟩ := h.polygon
  have hr := h.pos
  refine (cycleGraph_isContained_iff (by omega : 2 < 2*r+1)).mp ⟨⟨⟨f,?_⟩,hi⟩⟩
  intro i j e
  refine hf ⟨e.ne,?_⟩
  have hone : (1 : Fin (2*r+1)).val = 1 := by
    change 1 % (2*r+1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rcases cycleGraph_adj'.mp e with a|a
  · right
    rw [add_comm j]
    exact sub_eq_iff_eq_add.mp (Fin.ext (a.trans hone.symm))
  · left
    rw [add_comm i]
    exact sub_eq_iff_eq_add.mp (Fin.ext (a.trans hone.symm))

variable [Fintype V] [Nonempty V]

theorem odd_girth (hd : 0 < D) (ht : Assigned G t) : Two.First (net D G t) (3*D+1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x,p,hp⟩ := face hd
  have h : Two.Loop (net D G t) (3*D+1) :=
    ⟨_,p.map (copy D G t v),by rw [Walk.length_map,hp]⟩
  obtain ⟨r,hr⟩ := (Two.alternatives (net D G t)).resolve_left fun he => he _ h
  suffices he : 3*D+1 ≤ r from ⟨h,fun m hm => he.trans (hr.2 m hm)⟩
  by_contra! hn
  obtain ⟨z,w,hw,hl⟩ := first_cycle hr
  have hh := short_cycle ht hw (by omega)
  exact hn.not_ge (odd_pieces (V := V) ⟨z,w.transfer _ hh,by simpa using hl⟩)

end FracDenom.Ladder
