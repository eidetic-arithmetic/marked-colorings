/-
Fill a part of the alphabet at prescribed size, keeping as
many old symbols in that part as possible.
-/
import FracDenom.WideChange

open Finset
namespace FracDenom.Wide
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k x y z : ℕ} {X Y : State Ω k}
    {A B P Q R : Finset Ω}

theorem nested (A T : Finset Ω) (l : x ≤ A.card) :
    ∃ P ⊆ A, P.card = x ∧ (P \ T).card = x - (A ∩ T).card := by
  rcases le_total x (A ∩ T).card with h|h
  · obtain ⟨P,p,r⟩ := exists_subset_card_eq h
    refine ⟨P,p.trans inter_subset_left,r,?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr (p.trans inter_subset_right),card_empty,
      Nat.sub_eq_zero_of_le h]
  obtain ⟨P,r,p,e⟩ := exists_subsuperset_card_eq inter_subset_left h l
  have t : P ∩ T = A ∩ T := Subset.antisymm (inter_subset_inter p (Subset.refl _))
    (subset_inter r inter_subset_right)
  have c := card_sdiff_add_card_inter P T
  rw [t,e] at c
  exact ⟨P,p,e,by omega⟩

theorem pack (d : Disjoint A B) (p : P ⊆ A) (q : Q ⊆ B) (r : Disjoint (A ∪ B) R)
    (T : Finset Ω) :
    (P ∪ Q ∪ R).card = P.card + Q.card + R.card ∧
    A ∩ (P ∪ Q ∪ R) = P ∧ B ∩ (P ∪ Q ∪ R) = Q ∧
    ((P ∪ Q ∪ R) \ T).card = (P \ T).card + (Q \ T).card + (R \ T).card := by
  have u := (d.mono_left p).mono_right q
  have v := r.mono_left (union_subset_union p q)
  obtain ⟨a,b⟩ := disjoint_union_left.mp r
  refine ⟨by rw [card_union_of_disjoint v,card_union_of_disjoint u],?_,?_,?_⟩
  · rw [inter_union_distrib_left,inter_union_distrib_left,inter_eq_right.mpr p,
      disjoint_iff_inter_eq_empty.mp (d.mono_right q),disjoint_iff_inter_eq_empty.mp a,
      union_empty,union_empty]
  · rw [inter_union_distrib_left,inter_union_distrib_left,inter_eq_right.mpr q,
      disjoint_iff_inter_eq_empty.mp (d.symm.mono_right p),disjoint_iff_inter_eq_empty.mp b,
      empty_union,union_empty]
  rw [union_sdiff_distrib,card_union_of_disjoint ((v.mono_left sdiff_subset).mono_right
    sdiff_subset),union_sdiff_distrib,card_union_of_disjoint
    ((u.mono_left sdiff_subset).mono_right sdiff_subset)]

theorem arrange [Fintype Ω] (d : apart X Y) (T : State Ω k)
    (s : x+y+z = k) (l : z ≤ (univ \ (X.val ∪ Y.val)).card) :
    ∃ U, meet X U = x ∧ meet Y U = y ∧ gap T U =
      (x-meet X T)+(y-meet Y T)+(z-(T.val \ (X.val ∪ Y.val)).card) := by
  obtain ⟨P,p,ep,a⟩ := nested X.val T.val (show x ≤ _ by rw [X.property]; omega)
  obtain ⟨Q,q,eq,b⟩ := nested Y.val T.val (show y ≤ _ by rw [Y.property]; omega)
  obtain ⟨R,r,er,c⟩ := nested _ T.val l
  obtain ⟨f,g,h,e⟩ := pack d p q (diff_left r) T.val
  have u : (univ \ (X.val ∪ Y.val)) ∩ T.val = T.val \ (X.val ∪ Y.val) := by
    ext i; simp [and_comm]
  rw [u] at c
  let U : State Ω k := ⟨P ∪ Q ∪ R,by omega⟩
  refine ⟨U,(congrArg card g).trans ep,(congrArg card h).trans eq,?_⟩
  rw [gap_comm,← gap_count,show U.val = P ∪ Q ∪ R from rfl,e,a,b,c]
  rfl

end FracDenom.Wide
