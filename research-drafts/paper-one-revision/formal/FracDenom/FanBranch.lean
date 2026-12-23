/-
Split strictly positive pairs along the diagonal. A child
uses the difference of the coordinates in place of the larger
one. The selected coordinate addition reverses that change.
-/
import FracDenom.FanLeaf

open Finset
namespace FracDenom.Fan

variable {T U : Finset Pair}

theorem span_union (T U : Finset Pair) : span (T ∪ U) = span T ⊔ span U := by
  rw [span,coe_union,AddSubmonoid.closure_union]; rfl

theorem span_image (T : Finset Pair) (f : Pair →+ Pair) :
    span (T.image f) = (span T).map f := by
  rw [span,coe_image,span,AddMonoidHom.map_mclosure]

theorem two_parts (p : Pair → Prop) [DecidablePred p] (T : Finset Pair) :
    #(T.filter p) + #(T.filter (fun u => ¬ p u)) = #T :=
  card_filter_add_card_filter_not ..

def diag (T : Finset Pair) := T.filter fun u => u.1 = u.2
def lt (T : Finset Pair) := T.filter fun u => u.1 < u.2
def gt (T : Finset Pair) := T.filter fun u => u.2 < u.1
def L (T : Finset Pair) := (lt T).image fun u => (u.1,u.2-u.1)
def R (T : Finset Pair) := (gt T).image fun u => (u.1-u.2,u.2)

theorem branch_size (T : Finset Pair) : #(diag T) + #(L T) + #(R T) ≤ #T := by
  have i : Disjoint (diag T) (lt T) := by
    rw [disjoint_left]
    intro u p q
    exact (mem_filter.mp q).2.ne (mem_filter.mp p).2
  have j : Disjoint (diag T ∪ lt T) (gt T) := by
    rw [disjoint_left]
    intro u p q
    have h := (mem_filter.mp q).2
    rcases mem_union.mp p with w|w
    · exact h.ne' (mem_filter.mp w).2
    exact h.not_ge (mem_filter.mp w).2.le
  unfold L R
  apply (Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le).trans
  rw [← card_union_of_disjoint i,← card_union_of_disjoint j]
  exact card_le_card (union_subset (union_subset (filter_subset ..) (filter_subset ..))
    (filter_subset ..))

theorem split_set (T : Finset Pair) : T = diag T ∪ (L T).image left ∪ (R T).image right := by
  have i : (L T).image left = lt T := by
    rw [L,image_image]
    apply image_congr (g := id) _ |>.trans (image_id ..)
    rintro ⟨x,y⟩ e
    have a : x < y := (mem_filter.mp e).2
    exact Prod.ext rfl (show x+(y-x) = y by omega)
  have j : (R T).image right = gt T := by
    rw [R,image_image]
    apply image_congr (g := id) _ |>.trans (image_id ..)
    rintro ⟨x,y⟩ e
    have a : y < x := (mem_filter.mp e).2
    exact Prod.ext (show x-y+y = x by omega) rfl
  rw [i,j]
  ext u
  simp only [diag,lt,gt,mem_union,mem_filter]
  rcases lt_trichotomy u.1 u.2 with e|e|e <;> tauto

theorem split_span (T : Finset Pair) :
    span T = span (diag T) ⊔ (span (L T)).map left ⊔ (span (R T)).map right := by
  rw [← span_image,← span_image,← span_union,← span_union,← split_set]

def Within (T : Finset Pair) (N : ℕ) (p : Pair) :=
  ∀ u ∈ T, 0 < u.1 ∧ 0 < u.2 ∧ p.1*u.1+p.2*u.2 ≤ N

variable {N d : ℕ} {p : Pair}

theorem Within.west (h : Within T N p) : Within (L T) N (Fan.west p) := by
  intro u t
  obtain ⟨v,a,rfl⟩ := mem_image.mp t
  obtain ⟨b,f⟩ := mem_filter.mp a
  obtain ⟨i,_,g⟩ := h v b
  refine ⟨i,Nat.sub_pos_of_lt f,?_⟩
  change (p.1+p.2)*v.1+p.2*(v.2-v.1) ≤ N
  rw [add_mul,add_assoc,← mul_add,Nat.add_sub_of_le f.le]
  exact g

theorem Within.east (h : Within T N p) : Within (R T) N (Fan.east p) := by
  intro u t
  obtain ⟨v,a,rfl⟩ := mem_image.mp t
  obtain ⟨b,f⟩ := mem_filter.mp a
  obtain ⟨_,j,g⟩ := h v b
  refine ⟨Nat.sub_pos_of_lt f,j,?_⟩
  change p.1*(v.1-v.2)+(p.1+p.2)*v.2 ≤ N
  rw [add_mul,← add_assoc,← mul_add,Nat.sub_add_cancel f.le]
  exact g

end FracDenom.Fan
