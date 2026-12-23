/-
Edges repeated across rows. Each letter is on at most two of them.
-/
import FracDenom.EdgeGridPrices

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {T U : I → Finset (Finset V)}
variable [Fintype I]

noncomputable def occ (T : I → Finset (Finset V)) (e : Finset V) :=
  univ.filter (fun r => e ∈ T r)

def Fixed (T : I → Finset (Finset V)) (e : Finset V) := 2 ≤ (occ T e).card

theorem Fixed.other (h : Fixed T e) (r : I) : ∃ s, s ≠ r ∧ e ∈ T s := by
  obtain ⟨s,p,q⟩ := exists_mem_ne h r
  exact ⟨s,q,(mem_filter.mp p).2⟩

theorem fixed_of_two (h : e ∈ T r) (k : e ∈ T s) (d : r ≠ s) : Fixed T e := by
  have hs : {r,s} ⊆ occ T e := by simp [insert_subset_iff,occ,h,k]
  simpa [card_pair d,Fixed] using card_le_card hs

theorem Free.must (p : Free T) (h : Fixed T e) (k : f ∈ T r) : Meet f e := by
  obtain ⟨s,n,l⟩ := h.other r
  exact p.cross n.symm k l

theorem Free.only_edge (p : Free T) (h : Fixed T {a,b}) (k : Fixed T {a,x})
    (n : b ≠ x) (q : e ∈ T r) (u : a ∉ e) : e = {b,x} :=
  (two_meet (p.edge q) n (p.must h q) (p.must k q)).resolve_left u

variable [Fintype V]

noncomputable def other (a : V) := univ.erase a

@[simp] theorem mem_other : b ∈ other a ↔ b ≠ a := by simp [other]

theorem other_card (a : V) : (other a).card = Fintype.card V-1 := by
  rw [other,card_erase_of_mem (mem_univ _),card_univ]

noncomputable def pinned (T : I → Finset (Finset V)) (b : V) :=
  (other b).filter (fun v => Fixed T {b,v})

theorem mem_pinned : v ∈ pinned T b ↔ v ≠ b ∧ Fixed T {b,v} := by
  simp [pinned]

theorem Free.pinned_sub (p : Free T) (k : e ∈ T r) (n : b ∉ e) :
    pinned T b ⊆ e := by
  intro v hv
  exact (meet_pair.mp (p.must (mem_pinned.mp hv).2 k)).resolve_left n

theorem Free.pinned_cap (p : Free T) (b : V) : (pinned T b).card ≤ 2 := by
  obtain ⟨r,e,h,n⟩ := p.letter b
  exact (card_le_card (p.pinned_sub h n)).trans (p.edge h).le

theorem Free.off_eq (p : Free T) (d : (pinned T b).card = 2)
    (k : e ∈ T r) (n : b ∉ e) : e = pinned T b :=
  (eq_of_subset_of_card_le (p.pinned_sub k n) (by rw [p.edge k,d])).symm

end FracDenom.EdgeGrid
