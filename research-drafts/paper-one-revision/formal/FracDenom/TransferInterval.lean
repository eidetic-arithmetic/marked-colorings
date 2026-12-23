/-
Exact transport of every interval above the baseline whose upper endpoint changes only in the initial segment.
-/
import FracDenom.TransferPreserve

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}

theorem Early.down (hb : Early L b) (he : a ≤ b) : Early L a :=
  fun s hs => Nat.eq_zero_of_le_zero ((he s).trans_eq (hb s hs))

theorem Same.symm (w : Same L h u) : Same L u h :=
  ⟨fun s hs => (w.initial s hs).symm,fun a ha => (w.change a ha).symm⟩

theorem between (hl : u+a ≤ v) (hu : v ≤ u+b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ v = u+x := by
  have h : v = u+(fun s => v s-u s) := by
    funext s
    exact (Nat.add_sub_of_le ((Nat.le_add_right _ (a s)).trans (hl s))).symm
  refine ⟨_,?_,?_,h⟩
  · exact (add_le_add_iff_left u).mp (hl.trans_eq h)
  exact (add_le_add_iff_left u).mp (h.ge.trans hu)

theorem Same.carry (w : Same L h u) (ha : Early L a) (hb : Early L b)
    (hc : Covers (h+a) (h+b)) : Covers (u+a) (u+b) := by
  refine ⟨(w.change a ha).mp hc.low,(w.change b hb).mp hc.high,
    (add_lt_add_iff_left u).mpr ((add_lt_add_iff_left h).mp hc.strict),?_⟩
  intro v hv hl hu
  obtain ⟨x,hx,hb',rfl⟩ := between hl hu
  have hi := hc.gap (h+x) ((w.change _ (hb.down hb')).mpr hv)
    ((add_le_add_iff_left h).mpr hx) ((add_le_add_iff_left h).mpr hb')
  rcases hi with he|he
  · rw [add_left_cancel he]; exact Or.inl rfl
  rw [add_left_cancel he]; exact Or.inr rfl

theorem Same.covers (w : Same L h u) (ha : Early L a) (hb : Early L b) :
    Covers (h+a) (h+b) ↔ Covers (u+a) (u+b) :=
  ⟨w.carry ha hb,w.symm.carry ha hb⟩

theorem start (hf : Price f) (hp : 3 ≤ f 1) (hh : Price h) (he : ∀ s ≤ L, f s ≤ h s) :
    ∃ u, Price u ∧ f ≤ u ∧ (∀ s ≤ L, u s = h s) ∧ FiniteChange f u ∧ edits L h ⊆ edits L u := by
  obtain ⟨u,hw,hs⟩ := preserve hf hp (hf.maximum hh) (fun _ => le_max_left ..) L
  refine ⟨u,hw.price,hw.low,fun s hL => (hs.initial _ hL).trans (max_eq_right (he _ hL)),hw.last,?_⟩
  rw [← hs.edits_eq]
  rintro a ⟨ha,hv⟩
  refine ⟨ha,?_⟩
  convert hf.maximum hv using 1
  funext s
  simp only [Pi.add_apply]
  by_cases e : s ≤ L
  · rw [max_eq_right (he s e),max_eq_right ((he s e).trans (Nat.le_add_right ..))]
  simp [ha _ (by omega : L < s)]

end FracDenom.Transfer
