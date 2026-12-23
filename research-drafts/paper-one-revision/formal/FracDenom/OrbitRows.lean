/-
Summing two offsets forces all nonempty cross-independent rows to be a single star.
-/
import FracDenom.OrbitCross

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}
variable {S T U : Finset (Color p)}
variable {R : Site p → Finset (Color p)} {r : ℕ}


theorem Ban.unique (a : Ban S T) (b : Ban S U) (hs : S.Nonempty) (hv : T.Nonempty)
    (ht : S.card + T.card = 2*p.m) (hu : S.card + U.card = 2*p.m) :
    T = U := by
  have hc : Ban S (T ∪ U) := by
    intro x hx y hy
    exact (mem_union.mp hy).elim (a _ hx _) (b _ hx _)
  have := hc.bound hs (hv.mono subset_union_left)
  exact (eq_of_subset_of_card_le (subset_union_left (s₁ := T) (s₂ := U)) (by omega)).trans
    (eq_of_subset_of_card_le subset_union_right (by omega)).symm

def Cross (R : Site p → Finset (Color p)) :=
  ∀ ⦃i j⦄, Neighbors i j → Ban (R i) (R j)

theorem Cross.equal (v : Cross R) (hs : ∀ i, (R i).Nonempty)
    (ht : (∑ i, (R i).card) = p.q*p.m) (k : Site p)
    (hk : ∀ i, Neighbors i (i+k)) (i : Site p) :
    (R i).card + (R (i+k)).card = 2*p.m := by
  have hv : (∑ i : Site p, (R (i+k)).card) = ∑ i, (R i).card :=
    Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)
  have hl := sum_eq_sum_iff_of_le (s := univ) (fun i _ => (v (hk i)).bound (hs _) (hs _))
  have hh : ∑ i, ((R i).card + (R (i+k)).card) = ∑ _i : Site p, 2*p.m := by
    rw [sum_add_distrib,hv,ht,sum_const,card_univ,ZMod.card,smul_eq_mul]; ring
  exact hl.mp hh i (mem_univ _)

theorem propagate {α : Type} (F : Site p → α) (e : ∀ i, F i = F (i+1))
    (i j : Site p) : F i = F j := by
  have ht (k : ℕ) : F i = F (i+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,← add_assoc,← e,← ih]
  simpa using ht (j-i).val

theorem same_row (v : Cross R) (hs : ∀ i, (R i).Nonempty)
    (ht : (∑ i, (R i).card) = p.q*p.m) : ∃ x, ∀ i y, y ∈ R i ↔ x ∈ arc p.m y := by
  have he := v.equal hs ht p.h edges
  have hf := v.equal hs ht (p.h+1) (fun i => by rw [← add_assoc]; exact edges_more _)
  have hv (i : Site p) : R i = R (i+1) := by
    have hh : i+(p.h+1:Site p) = i+1+p.h := by abel
    have hu := edges_more i
    rw [add_right_comm] at hu
    refine (v hu).symm.unique (v (edges (i+1))).symm (hs _) (hs _) ?_ (by
      rw [add_comm]; exact he _)
    rw [add_comm,← hh,hf]
  have hh (i : Site p) := propagate R hv i 0
  have hw := he 0
  rw [hh (0+p.h)] at hw
  have hc : (Rings.circle p.n p.m).IsIndepSet (R 0 : Set (Color p)) := by
    intro x hx y hy _ e
    exact v (edges 0) _ hx _ (by rwa [hh (0+p.h)]) e
  obtain ⟨x,hx⟩ := Rings.indep_star p.right hc (by omega)
  exact ⟨x,fun i y => by rw [hh i]; exact hx y⟩

end FracDenom.Orbit
