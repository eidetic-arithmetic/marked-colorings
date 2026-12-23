/-
Two adjacent bad pairs force the opposite two leaves to be usable.
-/
import FracDenom.SixRoutesBad

open Finset
namespace FracDenom.SixRoutes

open Triples FourPairs
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end between)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {w c r : V} {J R : Finset (Finset V)} {l m : Finset V}


theorem rest_pair (p : Law U J) (n : x ≠ y) (h : x ∈ U) (k : y ∈ U)
    (u : e ∈ pairs U) (d : x ∉ e) (l : y ∉ e)
    (q : e ∈ J) (a : ∀ v ∈ U, v ∉ e → v ≠ x → v ≠ y → {x,v} ∈ J)
    (b : ∀ v ∈ U, v ∉ e → v ≠ x → v ≠ y → {y,v} ∈ J) : Found J := by
  have m : Disjoint e ({x,y} : Finset V) := by simp [d,l]
  obtain ⟨r,s,w,i⟩ := card_eq_two.mp (show (U \ (e ∪ {x,y})).card = 2 by
    rw [card_sdiff_of_subset (union_subset (down u) (down (in_pair h k n))),p.six,
      card_union_of_disjoint m,size u,card_pair n])
  obtain ⟨v,r'⟩ := mem_sdiff.mp (show r ∈ U \ (e ∪ {x,y}) by rw [i]; simp)
  obtain ⟨t,s'⟩ := mem_sdiff.mp (show s ∈ U \ (e ∪ {x,y}) by rw [i]; simp)
  simp only [mem_union,mem_insert,mem_singleton,not_or] at r' s'
  exact circuit_of_three q (a r v r'.1 r'.2.1 r'.2.2) (b s t s'.1 s'.2.1 s'.2.2)
    (by simp [d,r'.1]) (by simp [n.symm,Ne.symm r'.2.2,s'.2.1,w.symm]) (by simp [l,s'.1])

theorem Law.wedge (p : Law U J) (h : a ∈ U) (i : b ∈ U) (k : c ∈ U)
    (n : a ≠ b) (m : b ≠ c) (v : a ≠ c)
    (s : {a,b} ∉ J) (t : {b,c} ∉ J) : Found J := by
  by_cases e : ∃ x ∈ U, {b,x} ∈ J
  · obtain ⟨x,j,w⟩ := e
    have d : a ∉ ({b,x} : Finset V) := by
      rw [pair_comm a b] at s; grind
    have l : c ∉ ({b,x} : Finset V) := by grind
    refine rest_pair p v h k (p.sub w) d l w ?_ ?_
    · intro z r z' zn zm
      exact p.outside (in_pair k i m.symm) (in_pair i h n.symm) v.symm
        (by rwa [pair_comm]) (by rwa [pair_comm]) r zm (by grind) zn
    intro z r z' zn zm
    exact p.outside (in_pair h i n) (in_pair i k m) v s t r zn (by grind) zm
  apply five (show (U.erase b).card = 5 by rw [card_erase_of_mem i,p.six])
  intro f y
  obtain ⟨x,z,xz,rfl⟩ := card_eq_two.mp (size y)
  obtain ⟨xb,x'⟩ := mem_erase.mp (show x ∈ U.erase b from down y (by simp))
  obtain ⟨zb,z'⟩ := mem_erase.mp (show z ∈ U.erase b from down y (by simp))
  obtain ⟨u,g,r,w⟩ := fresh (show 3 ≤ (U.erase b).card by
    rw [card_erase_of_mem i,p.six]; decide) x z
  obtain ⟨ub,u'⟩ := mem_erase.mp g
  exact p.outside (in_pair u' i ub) (in_pair i x' xb.symm) r
    (by rw [pair_comm]; intro h; exact e ⟨_,u',h⟩) (fun h => e ⟨_,x',h⟩)
    z' w.symm zb xz.symm

theorem Law.find (p : Law U J) (g : SomePair U J) : Found J := by
  by_cases q : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      {a,b} ∉ J ∧ {b,c} ∉ J
  · obtain ⟨a,h,b,l,c,i,n,v,m,s,t⟩ := q
    exact p.wedge h l i n v m s t
  by_cases r : pairs U ⊆ J
  · obtain ⟨S,h,l⟩ := exists_subset_card_eq (by rw [p.six]; decide : 5 ≤ U.card)
    exact five l fun _ i => r (mem_powersetCard.mpr ⟨(down i).trans h,size i⟩)
  obtain ⟨e,h,n⟩ := not_subset.mp r
  obtain ⟨a,b,u,rfl⟩ := card_eq_two.mp (size h)
  have k : a ∈ U := down h (by simp)
  have l : b ∈ U := down h (by simp)
  obtain ⟨T,t,j⟩ := exists_subset_card_eq (show 3 ≤ (U \ {a,b}).card by
    rw [card_sdiff_of_subset (down h),p.six,size h]; decide)
  obtain ⟨f,d,v⟩ := g (mem_powersetCard.mpr ⟨t.trans sdiff_subset,j⟩)
  have z := v.trans t
  refine rest_pair p u k l (p.sub d) (fun i => (mem_sdiff.mp (z i)).2 (by simp))
    (fun i => (mem_sdiff.mp (z i)).2 (by simp)) d ?_ ?_
  · intro x j _ z' w
    by_contra i
    exact q ⟨b,l,a,k,x,j,u.symm,z'.symm,w.symm,by rwa [pair_comm],i⟩
  intro x j _ z' w
  by_contra i
  exact q ⟨a,k,b,l,x,j,u,w.symm,z'.symm,n,i⟩

theorem Law.route (p : Law U J) : ∃ R ⊆ J, Route U R := by
  by_cases h : SomePair U J
  · refine ⟨J,Subset.rfl,p.six,p.sub,?_,p.find h⟩
    exact fun _ _ _ k => h (mem_powersetCard.mpr ⟨(down k).trans sdiff_subset,size k⟩)
  unfold SomePair at h
  push Not at h
  obtain ⟨T,k,q⟩ := h
  exact p.triangle k q

end FracDenom.SixRoutes
