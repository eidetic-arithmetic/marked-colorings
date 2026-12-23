/-
The two alternatives forced by the row and column counts.
-/
import FracDenom.MedianArray

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω I J : Type} [DecidableEq Ω] {t c : ℕ} {F : I → J → Finset Ω}
    {A : I → Finset Ω} {B : J → Finset Ω}
variable [Fintype I] [Fintype J] [Fintype Ω]

def Narrow (t : ℕ) (F : J → Finset Ω) : Prop :=
  ∃ T, T.card ≤ t+1 ∧ ∀ j, F j ⊆ T

theorem Charges.narrow (u : Charges F A B) (h : ∀ i, t ≤ (A i).card)
    (hn : Fintype.card Ω = Fintype.card I*t+1) (i : I) : Narrow t (F i) := by
  classical
  refine ⟨A i ∪ univ.biUnion B,?_,fun j => (u.cover i j).trans ?_⟩
  · have hh : ∑ _j ∈ univ.erase i, t ≤ ∑ j ∈ univ.erase i, (A j).card :=
      sum_le_sum fun j _ => h j
    have he := u.total
    rw [← add_sum_erase _ _ (mem_univ i),hn] at he
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul] at hh
    rw [Nat.sub_mul,one_mul] at hh
    have hb : (univ.biUnion B).card ≤ ∑ j, (B j).card := card_biUnion_le
    have hu := card_union_le (A i) (univ.biUnion B)
    omega
  exact union_subset_union (Subset.refl _) (subset_biUnion_of_mem B (mem_univ j))

theorem charge_limit {r b : ℕ} (hr : r < t)
    (hk : t ≤ r+b) (hu : c*r+(c+1)*b ≤ c*t+1) :
    r+1 = t ∧ b = 1 ∧ c*r+(c+1)*b = c*t+1 := by
  rw [add_mul,one_mul,← add_assoc,← mul_add] at hu ⊢
  have hv := Nat.mul_le_mul_left c hk
  omega

theorem Charges.exact (u : Charges F A B) (h : Grid t F)
    (hn : Fintype.card Ω = Fintype.card I*t+1) (hk : Fintype.card J = Fintype.card I+1)
    {i : I} (hu : ¬ Narrow t (F i)) :
    (∀ i, (A i).card+1 = t) ∧ ∀ j, (B j).card = 1 := by
  classical
  have hj : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun i => (A i).card) univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_min_image univ (fun j => (B j).card) univ_nonempty
  have hr : (A a).card < t :=
    lt_of_not_ge fun e => hu (u.narrow (fun j => e.trans (ha _ (mem_univ j))) hn i)
  have hm := card_le_card (u.cover a b)
  rw [h.size,card_union_of_disjoint (u.apart a b)] at hm
  have ha' : (∑ _i : I, (A a).card) ≤ ∑ i, (A i).card := sum_le_sum ha
  have hb' : (∑ _j : J, (B b).card) ≤ ∑ j, (B j).card := sum_le_sum hb
  have ht := add_le_add ha' hb'
  rw [sum_const,sum_const,card_univ,card_univ,smul_eq_mul,smul_eq_mul,hk,u.total,hn] at ht
  obtain ⟨h1,h2,he⟩ := charge_limit hr hm ht
  have hf : (∑ _i : I, (A a).card) + ∑ _j : J, (B b).card =
      (∑ i, (A i).card) + ∑ j, (B j).card := by
    rw [sum_const,sum_const,card_univ,card_univ,smul_eq_mul,smul_eq_mul,hk,u.total,hn,he]
  constructor
  · intro k
    have hu := (sum_eq_sum_iff_of_le ha).mp (by omega : (∑ _i : I, (A a).card) = ∑ i, (A i).card)
    rw [← hu k (mem_univ _),h1]
  intro k
  have hu := (sum_eq_sum_iff_of_le hb).mp (by omega : (∑ _j : J, (B b).card) = ∑ j, (B j).card)
  rw [← hu k (mem_univ _),h2]

end FracDenom.Median
