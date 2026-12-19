/-
In a class meeting every diagonal in k positions, a gain at one
position must be paid for by a loss somewhere else. For a paired
exchange only one other position is available.
-/
import FracDenom.ProductDiagonals

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings
noncomputable section
open Classical

variable {I : Type} [Nonempty I] {p k : ℕ} [NeZero p] {P : I → Layer p k} {i : I}
    {a b : Letter (P i)} {u u' v v' : Point P} {S : Set (Point P)}

def trace (S : Set (Point P)) (r : Chart P) : Finset (ZMod p) :=
  univ.filter fun j => diagonal r j ∈ S

@[simp] theorem mem_trace {r : Chart P} {j : ZMod p} : j ∈ trace S r ↔ diagonal r j ∈ S := by
  simp [trace]

def Level (S : Set (Point P)) : Prop := ∀ r : Chart P, (trace S r).card = k

def Gain (S : Set (Point P)) (i : I) (a b : Letter (P i)) (u : Point P) :=
  u ∉ S ∧ ∃ u', Move i a b u u' ∧ u' ∈ S

omit [Nonempty I] [NeZero p] in
lemma Gain.ready (g : Gain S i a b u) : Ready i a b u := g.2.choose_spec.1.ready

theorem Level.loss (l : Level S) {r d : Chart P} (e : diagonal r 0 ∉ S)
    (f : diagonal d 0 ∈ S) : ∃ j, j ≠ 0 ∧ diagonal r j ∈ S ∧ diagonal d j ∉ S := by
  have hn : trace S r ≠ trace S d := by
    intro he
    apply e
    rw [← mem_trace,he]
    exact mem_trace.mpr f
  obtain ⟨j,hj,hj'⟩ := difference ((l r).trans (l d).symm) hn
  rw [mem_trace] at hj hj'
  exact ⟨j,fun h => e (h ▸ hj),hj,hj'⟩

variable (h : Ratio p k)
include h

theorem Gain.exact (l : Level S) (g : Gain S i a b u) : Exact (P i) := by
  obtain ⟨hn,u',e,he⟩ := g
  by_contra hf
  obtain ⟨r,d,hr,hd,hj⟩ := e.one h hf
  obtain ⟨j,hm,h₁,h₂⟩ := l.loss (r := r) (d := d) (by rwa [hr]) (by rwa [hd])
  exact h₂ ((hj j hm) ▸ h₁)

theorem Gain.across (l : Level S) (g : Gain S i a b u) (m : Move i a b v v')
    (hd : Apart P u v') : Gain S i a b v := by
  have ht := g.exact h l
  obtain ⟨hn,u',e,he⟩ := g
  obtain ⟨r,d,hr,hd,hr',hd',hj⟩ := e.two h m ht hd
  obtain ⟨j,hm,h₁,h₂⟩ := l.loss (r := r) (d := d) (by rwa [hr]) (by rwa [hd])
  have he : j = k := by
    by_contra h'
    exact h₂ ((hj j hm h') ▸ h₁)
  rw [he,hr'] at h₁
  rw [he,hd'] at h₂
  exact ⟨h₂,v',m,h₁⟩

theorem Gain.near (l : Level S) (g : Gain S i a b u) (e : Ready i a b v)
    (hn : ∀ j, ((u j).val ∪ (v j).val).card ≤ (P j).s+1) : Gain S i a b v := by
  obtain ⟨m,m',he,h₁,h₂⟩ := bridge h g.ready e hn
  obtain ⟨v',hv⟩ := Move.exists e.1 e.2
  exact (g.across h l he h₁).across h l hv (hv.opposite he h₂)

variable [Fintype I]

theorem Gain.all (l : Level S) (g : Gain S i a b u) (e : Ready i a b v) : Gain S i a b v := by
  refine path g v ?_
  intro x y j c d _ hy m gx
  exact gx.near h l (g.ready.middle e hy) m.near

theorem Level.gain (l : Level S) (r : Chart P) :
    ∃ i a b u, Gain S i a b u := by
  obtain ⟨x,hx⟩ := card_pos.mp (h.den.trans_eq (l r).symm)
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    ((l r).trans_lt (h.lt.trans_eq (ZMod.card p).symm) |>.trans_eq card_univ.symm)
  rw [mem_trace] at hx hy
  by_contra! hn
  apply (path (D := fun v => v ∉ S) hy (diagonal r x) ?_) hx
  intro u w i a b _ _ m hu hw
  exact hn i a b u ⟨hu,w,m,hw⟩

end
end FracDenom.Palettes
