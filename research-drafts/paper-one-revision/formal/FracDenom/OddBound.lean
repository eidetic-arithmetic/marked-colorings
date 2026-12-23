/-
The price at a single fold excludes short odd closed walks, before
and after the edge addition. A two-edge walk changes at most n-2s
symbols in a coloring on n symbols at fold s.
-/
import FracDenom.GridVeto

open SimpleGraph Finset
namespace FracDenom
open Switch

variable {V Ω : Type} {G : SimpleGraph V} {x y z : V} {m n s : ℕ}

namespace Fold
variable [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω s) (hn : Fintype.card Ω = n)
include hn

theorem two_edges (ha : G.Adj x y) (hb : G.Adj y z) :
    Close (f.colors x) (f.colors z) (n-2*s) := by
  have hd := Disjoint.symm (f.separate ha)
  have hu : Disjoint (f.colors y) (f.colors x ∪ f.colors z) :=
    Finset.disjoint_union_right.mpr ⟨hd,f.separate hb⟩
  have h := card_le_univ (f.colors y ∪ (f.colors x ∪ f.colors z))
  rw [card_union_of_disjoint hu,f.size,hn] at h
  have hi := card_sdiff_add_card (f.colors x) (f.colors z)
  rw [f.size] at hi
  unfold Close
  omega

theorem even_walk (w : G.Walk x y) (hm : w.length = 2*m) :
    Close (f.colors x) (f.colors y) (m*(n-2*s)) := by
  induction m generalizing x with
  | zero =>
    cases w with
    | nil => simp [Close]
    | cons _ w => simp at hm
  | succ m ih =>
    cases w with
    | nil => simp at hm
    | cons ha w =>
      cases w with
      | nil => simp at hm; omega
      | cons hb w =>
        rw [Nat.succ_mul,add_comm]
        apply (f.two_edges hn ha hb).chain
        apply ih w
        simp only [Walk.length_cons] at hm
        omega

include f in
theorem odd_walk (w : G.Walk x x) (hm : w.length = 2*m+1) : s ≤ m*(n-2*s) := by
  cases w with
  | nil => simp at hm
  | cons ha w =>
    have h := f.even_walk hn w (by simpa using hm : w.length = 2*m)
    rwa [Close,sdiff_eq_self_of_disjoint (f.separate ha.symm),f.size] at h

end Fold

theorem HasFold.shuns_triangles (h : HasFold G s n) (hn : n < 3*s) (x : V) :
    ¬ TriangleAt G x := by
  classical
  obtain ⟨Ω,i,rfl,⟨f⟩⟩ := h
  exact fun ha => hn.not_ge (f.lower ha)

namespace Rings
variable {p k u v L : ℕ} [Fintype V] [DecidableEq V]
    (e : Band p k u v L G x y)
include e

theorem Band.triangle_free (hk : 0 < k) (hl : 2 ≤ L) (hp : p < 3*k) (z : V) :
    ¬ TriangleAt (G ⊔ edge x y) z := by
  apply (e.joined_fold hk (by omega)).shuns_triangles _ z
  have := Nat.mul_le_mul_right L (show p+1 ≤ 3*k from hp)
  rw [Nat.add_mul,one_mul,mul_assoc] at this
  omega

theorem Band.odd (hk : 0 < k) (hl : k ≤ L) (hp : p = 2*k+1) {z : V}
    (w : (G ⊔ edge x y).Walk z z) (hm : w.length = 2*m+1) : k ≤ m := by
  classical
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := e.joined_fold hk (hk.trans_le hl)
  have hf := f.odd_walk hn w hm
  rw [hp,Nat.add_mul,one_mul,mul_assoc,add_assoc,Nat.add_sub_cancel_left] at hf
  by_contra! h
  have := Nat.mul_le_mul_right L (show m+1 ≤ k from h)
  rw [Nat.add_mul,one_mul] at this
  rw [Nat.mul_succ] at hf
  omega

end Rings
end FracDenom
