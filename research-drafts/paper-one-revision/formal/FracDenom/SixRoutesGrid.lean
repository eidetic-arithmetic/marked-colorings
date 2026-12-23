/-
Pairs crossing a split into threes. Any two have a common disjoint partner.
-/
import FracDenom.SixRoutesRoute

open Finset
namespace FracDenom.SixRoutes

open Triples FourPairs
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end between)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {w c r : V} {J R : Finset (Finset V)} {l m : Finset V}


structure Regular (U : Finset V) (J : Finset (Finset V)) : Prop extends Route U J where
  link : Linked J
  match3 : ∀ ⦃e⦄, e ∈ J → ∃ f ∈ J, ∃ g ∈ J, Disjoint e f ∧ Disjoint f g ∧ Disjoint g e

structure Split (S T : Finset V) : Prop where
  left : S.card = 3
  right : T.card = 3
  sep : Disjoint S T

theorem Split.swap (p : Split S T) : Split T S := ⟨p.right,p.left,p.sep.symm⟩
theorem Split.order (p : Split S T) : (S ∪ T).card = 6 := by
  rw [card_union_of_disjoint p.sep,p.left,p.right]

theorem across (h : a ∈ S) (k : b ∈ T) : {a,b} ∈ between S T :=
  mem_image.mpr ⟨(a,b),mem_product.mpr ⟨h,k⟩,rfl⟩

theorem endpoints (h : e ∈ between S T) : ∃ a ∈ S, ∃ b ∈ T, e = {a,b} := by
  obtain ⟨⟨x,y⟩,l,rfl⟩ := mem_image.mp h
  exact ⟨x,(mem_product.mp l).1,y,(mem_product.mp l).2,rfl⟩

theorem Split.sub (p : Split S T) : between S T ⊆ pairs (S ∪ T) := by
  intro e h
  obtain ⟨a,u,b,v,rfl⟩ := endpoints h
  exact in_pair (mem_union_left _ u) (mem_union_right _ v) (by
    rintro rfl; exact disjoint_left.mp p.sep u v)

theorem Split.one (p : Split S T) (_h : a ∈ S) (k : b ∈ T)
    (q : g ∈ tri ((S ∪ T) \ {a,b})) : ∃ z ∈ g, z ∈ S := by
  by_contra! m
  have u : g ⊆ T := by
    intro z i
    exact (mem_union.mp (mem_sdiff.mp (down q i)).1).resolve_left (m z i)
  have w := eq_of_subset_of_card_le u (by rw [size q,p.right])
  exact (mem_sdiff.mp (down q (show b ∈ g by rwa [w]))).2 (by simp)

theorem Split.active (p : Split S T) (h : e ∈ between S T)
    (k : g ∈ tri ((S ∪ T) \ e)) : ∃ f ∈ between S T, f ⊆ g := by
  obtain ⟨a,u,b,v,rfl⟩ := endpoints h
  obtain ⟨x,m,n⟩ := p.one u v k
  obtain ⟨y,l,j⟩ := p.swap.one v u (g:=g) (by rw [union_comm,pair_comm]; exact k)
  exact ⟨_,across n j,by simp [insert_subset_iff,m,l]⟩

theorem Split.common (p : Split S T) (h : e ∈ between S T) (k : f ∈ between S T) :
    ∃ g ∈ between S T, Disjoint e g ∧ Disjoint g f := by
  obtain ⟨a,u,b,v,rfl⟩ := endpoints h
  obtain ⟨x,l,y,j,rfl⟩ := endpoints k
  obtain ⟨c,d,n,r⟩ := fresh p.left.ge a x
  obtain ⟨z,w,i,m⟩ := fresh p.right.ge b y
  have q := disjoint_left.mp p.sep
  refine ⟨_,across d w,?_,?_⟩
  · simp [n,i,show c ≠ b by rintro rfl; exact q d v,
      show z ≠ a by rintro rfl; exact q u w]
  simp [r.symm,m.symm,show x ≠ z by rintro rfl; exact q l w,
    show y ≠ c by rintro rfl; exact q d j]

theorem Split.linked (p : Split S T) : Linked (between S T) := by
  obtain ⟨x,h⟩ := card_pos.mp (by rw [p.left]; decide : 0 < S.card)
  obtain ⟨y,k⟩ := card_pos.mp (by rw [p.right]; decide : 0 < T.card)
  refine ⟨⟨_,across h k⟩,?_,?_⟩
  · intro e he
    obtain ⟨_,g,q,_⟩ := p.common he he
    exact ⟨_,g,q⟩
  intro q t e u f v
  obtain ⟨_,g,a,b⟩ := p.common u v
  exact t u g v a b

theorem Split.regular (p : Split S T) : Regular (S ∪ T) (between S T) := by
  refine ⟨⟨p.order,p.sub,fun _ h _ i => p.active h i,_,Subset.rfl,p.linked⟩,p.linked,?_⟩
  intro e h
  obtain ⟨f,w,d⟩ := p.linked.next h
  obtain ⟨g,l,a,b⟩ := p.common w h
  exact ⟨f,w,g,l,d,a,b⟩

end FracDenom.SixRoutes
