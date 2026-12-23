/-
Ordered pairs of distinct edges are counted on triples and at letters.
-/
import FracDenom.TriplesRestrict

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}


theorem incidence {I J : Type} (S : Finset I) (T : Finset J) (r : I → J → Prop)
    [∀ x y, Decidable (r x y)] :
    (∑ x ∈ S, (T.filter (r x)).card) =
      ∑ y ∈ T, (S.filter (fun x => r x y)).card := by
  have k {D : Type} (U : Finset D) (p : D → Prop) [DecidablePred p] :
      (U.filter p).card = ∑ z ∈ U, if p z then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp_rw [k]
  exact sum_comm

theorem second_moment {I J : Type} (S : Finset I) (T : Finset J) (r : I → J → Prop)
    [∀ x y, Decidable (r x y)] :
    (∑ x ∈ S, (T.filter (r x)).offDiag.card) =
      ∑ y ∈ T.offDiag, (S.filter (fun x => r x y.1 ∧ r x y.2)).card := by
  have k (x : I) : (T.filter (r x)).offDiag =
      T.offDiag.filter (fun y => r x y.1 ∧ r x y.2) := by
    ext; simp; tauto
  simp_rw [k]
  exact incidence S T.offDiag (fun x y => r x y.1 ∧ r x y.2)

noncomputable def inside (G : Finset (Finset V)) (T : Finset V) := G.filter (· ⊆ T)

@[simp] theorem inside_iff : e ∈ inside G T ↔ e ∈ G ∧ e ⊆ T := mem_filter

theorem inside_pairs (h : G ⊆ pairs W) (T : Finset V) : inside G T ⊆ pairs T :=
  fun _ i => mem_powersetCard.mpr ⟨(inside_iff.mp i).2,size (h (inside_iff.mp i).1)⟩

theorem inside_sum (h : G ⊆ pairs W) :
    ∑ T ∈ tri W, (inside G T).card = G.card*(W.card-2) := by
  rw [show (∑ T ∈ tri W, (inside G T).card) =
      ∑ e ∈ G, (above (tri W) e).card from incidence (tri W) G (fun T e => e ⊆ T),
    sum_congr rfl fun _ i => full_above (h i),sum_const,smul_eq_mul]

theorem adjacent_count (h : e ∈ pairs W) (j : f ∈ pairs W) (n : e ≠ f) :
    ((tri W).filter (fun T => e ⊆ T ∧ f ⊆ T)).card =
      (W.filter (fun x => x ∈ e ∧ x ∈ f)).card := by
  have u := card_union_add_card_inter e f
  rw [size h,size j] at u
  have m : W.filter (fun x => x ∈ e ∧ x ∈ f) = e ∩ f := by
    ext x; simp only [mem_filter,mem_inter]
    exact ⟨And.right,fun a => ⟨down h a.1,a⟩⟩
  rw [m]
  have d : (e ∩ f).card < 2 := by
    by_contra! k
    exact n ((eq_of_subset_of_card_le inter_subset_left ((size h).le.trans k)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right ((size j).le.trans k)))
  by_cases r : (e ∩ f).card = 0
  · rw [r,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro T t
    obtain ⟨s,v,w⟩ := mem_filter.mp t
    have := card_le_card (union_subset v w)
    rw [size s] at this
    omega
  have b : e ∪ f ∈ tri W :=
    mem_powersetCard.mpr ⟨union_subset (down h) (down j),by omega⟩
  have a : (tri W).filter (fun T => e ⊆ T ∧ f ⊆ T) = {e ∪ f} := by
    ext T
    rw [mem_filter,mem_singleton]
    refine ⟨fun ⟨t,v,w⟩ => (eq_of_subset_of_card_le (union_subset v w)
      (by rw [size t,size b])).symm,?_⟩
    rintro rfl
    exact ⟨b,subset_union_left,subset_union_right⟩
  rw [a,card_singleton]
  omega

theorem paths_sum (h : G ⊆ pairs W) :
    (∑ T ∈ tri W, (inside G T).offDiag.card) =
      ∑ x ∈ W, (atLetter G x).offDiag.card := by
  unfold inside atLetter
  rw [second_moment (tri W) G (fun T e => e ⊆ T),second_moment W G (fun x e => x ∈ e)]
  refine sum_congr rfl fun y i => ?_
  obtain ⟨a,b,n⟩ := mem_offDiag.mp i
  exact adjacent_count (h a) (h b) n

end FracDenom.OpenPaths
