/-
Cutting a shortest odd closed walk at two equal vertices would make
a shorter one. Thus its vertices give an embedded polygon.
-/
import FracDenom.TwoUniform
import FracDenom.OddPolygon

open SimpleGraph
open FracDenom.CliqueSumOuterplanar
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {m r : ℕ}

def Loop (G : SimpleGraph V) (r : ℕ) :=
  ∃ (x : V) (p : G.Walk x x), p.length = 2*r+1

def First (G : SimpleGraph V) (r : ℕ) :=
  Loop G r ∧ ∀ m, Loop G m → r ≤ m

theorem alternatives (G : SimpleGraph V) : (∀ m, ¬ Loop G m) ∨ ∃ r, First G r := by
  classical
  by_cases h : ∃ m, Loop G m
  · exact .inr ⟨_,Nat.find_spec h,fun _ hm => Nat.find_min' h hm⟩
  · exact .inl (not_exists.mp h)

theorem First.pos (h : First G r) : 0 < r := by
  obtain ⟨x,p,hp⟩ := h.1
  have := p.length_ne_one
  omega

theorem First.short (h : First G r) {x : V} (p : G.Walk x x) (hl : p.length < 2*r+1) :
    p.length%2 = 0 := by
  by_contra hh
  have := h.2 (p.length/2) ⟨x,p,by omega⟩
  omega

theorem First.different (h : First G r) {x : V} (p : G.Walk x x) (hp : p.length = 2*r+1)
    {a b : ℕ} (hab : a < b) (hb : b < p.length) : p.getVert a ≠ p.getVert b := by
  intro he
  let w := ((p.drop a).take (b-a)).copy rfl
    (show (p.drop a).getVert (b-a) = p.getVert a by
      rw [Walk.drop_getVert,Nat.add_sub_of_le hab.le,he])
  let q := (p.take a).append ((p.drop b).copy he.symm rfl)
  have hw : w.length = b-a := by
    unfold w
    rw [Walk.length_copy,Walk.take_length,Walk.drop_length]
    exact min_eq_left (by omega)
  have hq : q.length = a+(p.length-b) := by
    unfold q
    rw [Walk.length_append,Walk.take_length,Walk.length_copy,Walk.drop_length,
      inf_eq_left.mpr (le_trans hab.le hb.le)]
  have h₁ := h.short w (by omega)
  have h₂ := h.short q (by omega)
  omega

theorem First.polygon (h : First G r) : HasPolygon G (2*r+1) := by
  obtain ⟨x,p,hp⟩ := h.1
  let f := fun i : Fin (2*r+1) => p.getVert i.val
  have hr := h.pos
  have hstep (i : Fin (2*r+1)) : G.Adj (f i) (f (i+1)) := by
    have ht := p.adj_getVert_succ (i := i.val) (by omega)
    have hone : (1 : Fin (2*r+1)).val = 1 := by
      change 1 % (2*r+1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    unfold f
    rw [Fin.val_add,hone]
    by_cases he : i.val+1 < 2*r+1
    · rw [Nat.mod_eq_of_lt he]; exact ht
    · rw [show i.val+1 = 2*r+1 by omega,Nat.mod_self,Walk.getVert_zero]
      rwa [p.getVert_of_length_le (by omega : p.length ≤ i.val+1)] at ht
  refine ⟨f,?_,?_⟩
  · intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact absurd he (h.different p hp hl (by omega))
    · exact hl
    · exact absurd he.symm (h.different p hp hl (by omega))
  · rintro i j ⟨_,e|e⟩
    · rw [e]; exact hstep _
    · rw [e]; exact (hstep _).symm

theorem First.size [Fintype V] (h : First G r) : 2*r+1 ≤ Fintype.card V := by
  obtain ⟨_,hi,_⟩ := h.polygon
  simpa using Fintype.card_le_of_injective _ hi

end FracDenom.Two
