/-
The two ports and the active positions on one circle. The copy
constraints read only those k-arcs which lie wholly in the exterior.
-/
import FracDenom.CircleBins

open Finset SimpleGraph
namespace FracDenom.Rings
variable {p k n m : ℕ} [NeZero p] {z : ZMod p}

def left (p k : ℕ) : ZMod p := -↑(k-1 : ℕ)

def active (p : ℕ) : Finset (ZMod p) := {0,1,2}

def outer (p k i : ℕ) : Prop := 3 ≤ i ∧ i+k ≤ p

lemma straight (hn : n+k ≤ p) : z ∈ arc k (n : ZMod p) ↔ n ≤ z.val ∧ z.val < n+k := by
  rw [mem_arc]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [← Nat.cast_add,ZMod.val_natCast_of_lt (by omega : n+j < p)]
    omega
  · intro h
    exact ⟨z.val-n,by omega,by rw [← Nat.cast_add,Nat.add_sub_of_le h.1,ZMod.natCast_zmod_val]⟩

lemma left_mem (h : Ratio p k) :
    z ∈ arc k (left p k) ↔ z.val = 0 ∨ p < z.val+k := by
  have := h.den
  have := h.room
  have := ZMod.val_lt z
  rw [mem_val,left,sub_neg_eq_add,ZMod.val_add,ZMod.val_natCast_of_lt (show k-1 < p by omega)]
  by_cases he : z.val+(k-1)<p
  · rw [Nat.mod_eq_of_lt he]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ z.val+(k-1)),
      Nat.mod_eq_of_lt (by omega : z.val+(k-1)-p<p)]
    omega

lemma right_mem (h : Ratio p k) :
    z ∈ arc k (2 : ZMod p) ↔ 2 ≤ z.val ∧ z.val < 2+k := by
  have := h.den
  have := h.room
  simpa using straight (z := z) (by omega : 2+k ≤ p)

omit [NeZero p] in
lemma two_val (h : Ratio p k) : (2 : ZMod p).val = 2 := by
  simpa using (ZMod.val_natCast_of_lt (show 2 < p from h.three))

lemma active_mem (h : Ratio p k) : z ∈ active p ↔ z.val < 3 := by
  have h1 : (1 : ZMod p).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (show 1 < p by have := h.three; omega))
  simp only [active,mem_insert,mem_singleton,← (ZMod.val_injective p).eq_iff,
    ZMod.val_zero,h1,two_val h]
  omega

omit [NeZero p] in
lemma active_card (h : Ratio p k) : (active p).card = 3 := by
  have h1 : (1 : ZMod p).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (show 1 < p by have := h.three; omega))
  have h2 := two_val h
  have he : (1 : ZMod p) ≠ 2 := fun e => by rw [e,h2] at h1; omega
  have hf : (0 : ZMod p) ∉ ({1,2} : Finset (ZMod p)) := by
    simp only [mem_insert,mem_singleton]
    rintro (e|e)
    · rw [← e,ZMod.val_zero] at h1; omega
    · rw [← e,ZMod.val_zero] at h2; omega
  rw [active,card_insert_of_notMem hf,card_pair he]

lemma left_inside (h : Ratio p k) : arc k (left p k) ∩ active p = {0} := by
  have := h.room
  have := h.den
  ext z
  rw [mem_inter,left_mem h,active_mem h,mem_singleton,← (ZMod.val_injective p).eq_iff,ZMod.val_zero]
  omega

lemma right_inside (h : Ratio p k) : arc k (2:ZMod p) ∩ active p = {2} := by
  have := h.den
  ext z
  rw [mem_inter,right_mem h,active_mem h,mem_singleton,← (ZMod.val_injective p).eq_iff,two_val h]
  omega

lemma apart (h : Ratio p k) : (circle p k).Adj (left p k) 2 := by
  have := h.room
  apply adj_of_disjoint h.den
  rw [Finset.disjoint_left]
  intro z hl hr
  rw [left_mem h] at hl
  rw [right_mem h] at hr
  omega

lemma check_inside (h : Ratio p k) :
    arc k (left p k) ∩ arc k (0:ZMod p) = {0} := by
  have := h.room
  ext z
  rw [mem_inter,left_mem h,mem_val,sub_zero,mem_singleton,← (ZMod.val_injective p).eq_iff,
    ZMod.val_zero]
  have := h.den
  omega

lemma covered (hm : m ≤ p) (hl : 3+k ≤ m) (hk : 0 < k) :
    (3 ≤ z.val ∧ z.val < m) ↔ ∃ i, outer m k i ∧ z ∈ arc k (i:ZMod p) := by
  constructor
  · intro he
    let i := min z.val (m-k)
    have hi : outer m k i := by unfold outer i; omega
    exact ⟨i,hi,(straight (hi.2.trans hm)).mpr (by unfold i; omega)⟩
  · rintro ⟨i,hi,he⟩
    rw [straight (hi.2.trans hm)] at he
    unfold outer at hi
    omega

lemma outer_iff (h : Ratio p k) :
    z ∉ active p ↔ ∃ i, outer p k i ∧ z ∈ arc k (i:ZMod p) := by
  rw [active_mem h]
  have := h.den
  have := h.room
  have hv := ZMod.val_lt z
  by_cases he : 3+k ≤ p
  · rw [← covered le_rfl he h.den]; omega
  · exact iff_of_false (by omega) (by rintro ⟨i,hi,-⟩; unfold outer at hi; omega)

end FracDenom.Rings
