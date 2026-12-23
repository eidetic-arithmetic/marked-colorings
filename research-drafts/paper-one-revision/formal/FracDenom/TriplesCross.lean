/-
Two cross-intersecting families with no common letter on either side.
-/
import FracDenom.TriplesSlices

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


def NoPoint (P : Finset (Finset V)) : Prop := ∀ x, ¬Through P x

theorem point_or (P : Finset (Finset V)) : (∃ x, Through P x) ∨ NoPoint P :=
  or_iff_not_imp_left.mpr fun h => not_exists.mp h

theorem freq_mono (h : P ⊆ Q) (x : V) : freq P x ≤ freq Q x :=
  card_le_card (filter_subset_filter _ h)

theorem sum_freq {n : ℕ} (h : A ⊆ W.powersetCard n) :
    ∑ x ∈ W, freq A x = A.card * n := by
  have t (x : V) : freq A x = ∑ e ∈ A, if x ∈ e then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]; rfl
  simp_rw [t]
  rw [sum_comm]
  have w (e) (p : e ∈ A) : ∑ x ∈ W, (if x ∈ e then 1 else 0 : ℕ) = n := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr (down (h p)),size (h p)]
  rw [sum_congr rfl w,sum_const,smul_eq_mul]

theorem NoPoint.low (q : NoPoint Q) (p : Cross P Q) (a : P ⊆ pairs U)
    (b : Q ⊆ pairs U) (x : V) : freq P x ≤ 2 := by
  have n := q x
  unfold Through at n
  push Not at n
  obtain ⟨e,h,k⟩ := n
  exact through_cross (A:=atLetter P x) (a:=x)
    (fun _ g => size (a (at_iff.mp g).1)) (fun _ g => (at_iff.mp g).2)
    (size (b h)) k fun _ g => p (at_iff.mp g).1 h

theorem NoPoint.two (p : NoPoint P) (_d : x ∈ U) (h : P ⊆ pairs U) : 1 < P.card := by
  by_contra! k
  by_cases n : P.Nonempty
  · obtain ⟨e,he⟩ := n
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [size (h he)]; decide : 0 < e.card)
    exact p v fun _ l => card_le_one.mp k _ he _ l ▸ hv
  exact p x fun _ hx => (n ⟨_,hx⟩).elim

theorem NoPoint.four (p : NoPoint P) (q : NoPoint Q) (c : Cross P Q)
    (h : P ⊆ pairs U) (j : Q ⊆ pairs U) :
    P.card ≤ 4 ∧ (P.card = 4 → Q.card ≤ 2) := by
  rcases cluster_or_split Q with k|k
  · rcases cluster_or_split P with l|l
    · have e := l.no_center (fun _ g => size (h g)) p
      omega
    have e := l.cluster (fun _ g => size (j g)) (fun _ g => size (h g)) c.symm k
    by_contra z
    obtain ⟨r,m⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [size (h m)]; decide : 0 < r.card)
    have t := q.two (down (h m) hv) j
    obtain ⟨a,b,x,_,_,v,ab,ac⟩ := adjacent (fun _ w => size (j w)) k t
    have eq := eq_of_subset_of_card_le (insert_subset ab (singleton_subset_iff.mpr ac))
      (by rw [card_pair (mt same_end.mp v)]; exact e)
    apply q a
    rw [← eq]
    intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl <;> simp
  obtain ⟨f,t⟩ := k.bound (fun _ g => size (h g)) (fun _ g => size (j g)) c
  exact ⟨f,fun e => t e Q (fun _ g => size (j g)) c.symm⟩

theorem NoPoint.six (p : NoPoint P) (q : NoPoint Q) (c : Cross P Q)
    (h : P ⊆ pairs U) (j : Q ⊆ pairs U) :
    P.card + Q.card ≤ 6 := by
  obtain ⟨a,b⟩ := p.four q c h j
  obtain ⟨f,g⟩ := q.four p c.symm j h
  omega

end FracDenom.Triples
