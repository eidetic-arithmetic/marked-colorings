/-
A circuit of k consecutive bins on a p-circle. The circle graph has
one vertex per starting position and edges between disjoint arcs.
-/
import FracDenom.PairSets

open Finset SimpleGraph
namespace FracDenom.Rings
variable {p k n m : ℕ} [NeZero p]

structure Ratio (p k : ℕ) : Prop where
  den : 0 < k
  room : 2*k < p
  reduced : Nat.Coprime p k

omit [NeZero p] in
lemma Ratio.three (h : Ratio p k) : 3 ≤ p := by have := h.den; have := h.room; omega

omit [NeZero p] in
lemma Ratio.lt (h : Ratio p k) : k < p := by have := h.room; omega

def arc (k : ℕ) (i : ZMod p) : Finset (ZMod p) :=
  (range k).image fun j : ℕ => i+j

def circle (p k : ℕ) [NeZero p] : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun i j => Disjoint (arc k i) (arc k j)

variable {a b z : ZMod p}

omit [NeZero p] in
lemma mem_arc : z ∈ arc k a ↔ ∃ j : ℕ, j < k ∧ a+j = z := by
  simp [arc]

lemma mem_val : z ∈ arc k a ↔ (z-a).val < k := by
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp h
    rw [add_sub_cancel_left,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt hj
  · exact fun h => mem_arc.mpr ⟨_,h,by rw [ZMod.natCast_zmod_val,add_sub_cancel]⟩

omit [NeZero p] in
lemma cast_eq (hn : n < p) (hm : m < p) (he : (n : ZMod p) = m) : n = m := by
  simpa only [ZMod.val_natCast_of_lt hn,ZMod.val_natCast_of_lt hm] using congrArg ZMod.val he

omit [NeZero p] in
lemma arc_inj (hk : k ≤ p) (a : ZMod p) : Set.InjOn (fun j : ℕ => a+j) ↑(range k) :=
  fun _ hu _ hv he => cast_eq ((mem_range.mp hu).trans_le hk) ((mem_range.mp hv).trans_le hk)
    (add_left_cancel he)

omit [NeZero p] in
lemma arc_card (hk : k ≤ p) (a : ZMod p) : (arc k a).card = k := by
  rw [arc,card_image_of_injOn (arc_inj hk a),card_range]

omit [NeZero p] in
lemma self_mem (hk : 0 < k) (a : ZMod p) : a ∈ arc k a := mem_arc.mpr ⟨0,hk,by simp⟩

lemma adj_of_disjoint (hk : 0 < k) (h : Disjoint (arc k a) (arc k b)) : (circle p k).Adj a b :=
  (SimpleGraph.fromRel_adj ..).mpr ⟨fun e => Finset.disjoint_left.mp h
    (self_mem hk a) (e.symm ▸ self_mem hk b),Or.inl h⟩

lemma disjoint_of_adj (h : (circle p k).Adj a b) : Disjoint (arc k a) (arc k b) := by
  rcases (SimpleGraph.fromRel_adj ..).mp h with ⟨-,h|h⟩
  · exact h
  · exact h.symm

lemma jump (h : Ratio p k) (a : ZMod p) (hl : k ≤ n) (hh : n+k ≤ p) :
    (circle p k).Adj a (a+n) := by
  apply adj_of_disjoint h.den
  rw [Finset.disjoint_left]
  intro u hu hv
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hu
  obtain ⟨j,hj,he⟩ := mem_arc.mp hv
  rw [add_assoc,← Nat.cast_add] at he
  have := cast_eq (by omega : n+j < p) (by omega : i < p) (add_left_cancel he)
  omega

lemma connected (h : Ratio p k) : (circle p k).Connected := by
  have step (a : ZMod p) : (circle p k).Reachable a (a+1) := by
    have := h.room
    have e := jump h a (n := k+1) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_one,add_comm (k : ZMod p),← add_assoc] at e
    exact e.reachable.trans (jump h (a+1) le_rfl (by omega)).symm.reachable
  refine ⟨fun a b => ?_⟩
  have many (n : ℕ) : (circle p k).Reachable a (a+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact ih.trans (step _)
  simpa using many (b-a).val

lemma port (h : Ratio p k) (a z : ZMod p) (hz : z ∉ arc k a) :
    ∃ b, (circle p k).Adj a b ∧ z ∈ arc k b := by
  rw [mem_val] at hz
  let j := (z-a).val
  have hj : j < p := ZMod.val_lt _
  have hl : k ≤ j := Nat.le_of_not_gt hz
  have := h.room
  have := h.den
  let i := min j (p-k)
  refine ⟨a+i,jump h a (by unfold i; omega) (by unfold i; omega),
    mem_arc.mpr ⟨j-i,by unfold i; omega,?_⟩⟩
  rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le (min_le_left _ _)]
  simp [j]

end FracDenom.Rings
