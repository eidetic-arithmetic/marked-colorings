/-
Edges, incidence, and counting stars on a finite alphabet.
-/
import FracDenom.Prelude

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}

abbrev pairs (S : Finset V) := S.powersetCard 2

def Meet (e f : Finset V) := ∃ x ∈ e, x ∈ f

theorem Meet.symm (p : Meet e f) : Meet f e := by
  obtain ⟨x,h,k⟩ := p
  exact ⟨x,k,h⟩

theorem Meet.not_disjoint (p : Meet e f) : ¬ Disjoint e f := by
  obtain ⟨x,h,k⟩ := p
  exact fun d => disjoint_left.mp d h k

theorem meet_iff : Meet e f ↔ ¬Disjoint e f := not_disjoint_iff.symm

@[simp] theorem meet_pair : Meet e {a,b} ↔ a ∈ e ∨ b ∈ e := by
  simp [Meet,and_or_left,exists_or]

@[simp] theorem pair_meet : Meet {a,b} e ↔ a ∈ e ∨ b ∈ e :=
  (Iff.intro Meet.symm Meet.symm).trans meet_pair

theorem eq_edge (p : e.card = 2) (h : a ∈ e) (k : b ∈ e) (n : a ≠ b) :
    e = {a,b} :=
  (eq_of_subset_of_card_le (show {a,b} ⊆ e by simp [insert_subset_iff,h,k])
    (by rw [p,card_pair n])).symm

theorem second (p : e.card = 2) (h : a ∈ e) : ∃ b, a ≠ b ∧ e = {a,b} := by
  obtain ⟨b,k,d⟩ := exists_mem_ne (by omega : 1 < e.card) a
  exact ⟨b,d.symm,eq_edge p h k d.symm⟩

theorem same_end : ({a,b} : Finset V) = {a,x} ↔ b = x := by
  constructor
  · intro h
    have k := h ▸ (show b ∈ ({a,b} : Finset V) by simp)
    have l := h.symm ▸ (show x ∈ ({a,x} : Finset V) by simp)
    simp only [mem_insert,mem_singleton] at k l
    grind
  exact fun h => by rw [h]

theorem in_pair (p : a ∈ S) (q : b ∈ S) (n : a ≠ b) : {a,b} ∈ pairs S :=
  mem_powersetCard.mpr ⟨by simp [insert_subset_iff,p,q],card_pair n⟩

noncomputable def star (S : Finset V) (a : V) := (pairs S).filter (a ∈ ·)

theorem star_image (h : a ∈ S) : star S a = (S.erase a).image (fun b => ({a,b} : Finset V)) := by
  ext e
  constructor
  · intro k
    obtain ⟨p,t⟩ := mem_filter.mp k
    obtain ⟨w,d⟩ := mem_powersetCard.mp p
    obtain ⟨b,n,rfl⟩ := second d t
    exact mem_image.mpr ⟨b,mem_erase.mpr ⟨n.symm,w (by simp)⟩,rfl⟩
  intro k
  obtain ⟨b,r,rfl⟩ := mem_image.mp k
  obtain ⟨d,q⟩ := mem_erase.mp r
  exact mem_filter.mpr ⟨in_pair h q d.symm,by simp⟩

theorem star_card (h : a ∈ S) : (star S a).card = S.card - 1 := by
  rw [star_image h,card_image_of_injective _ (fun _ _ => same_end.mp),card_erase_of_mem h]

theorem star_none (h : a ∉ S) : star S a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e g
  obtain ⟨p,t⟩ := mem_filter.mp g
  exact h ((mem_powersetCard.mp p).1 t)

theorem star_le (S : Finset V) (a : V) : (star S a).card ≤ S.card - 1 := by
  by_cases h : a ∈ S
  · exact (star_card h).le
  simp [star_none h]

theorem degree_sum (S : Finset V) (P : V → ℕ) :
    ∑ e ∈ pairs S, ∑ b ∈ e, P b = (S.card - 1) * ∑ b ∈ S, P b := by
  calc
    _ = ∑ e ∈ pairs S, ∑ b ∈ S, if b ∈ e then P b else 0 := by
      apply sum_congr rfl
      intro e he
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp he).1]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [← sum_filter,sum_const,smul_eq_mul]
      exact congrArg (· * P b) (star_card hb)

theorem pairs_card (S : Finset V) : 2 * (pairs S).card = S.card * (S.card - 1) := by
  have h := degree_sum S (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  have q := sum_congr (s₁:=pairs S) rfl (fun e he => (mem_powersetCard.mp he).2)
  rw [q,sum_const,smul_eq_mul] at h
  rw [mul_comm,h,mul_comm]

end FracDenom.EdgeGrid
