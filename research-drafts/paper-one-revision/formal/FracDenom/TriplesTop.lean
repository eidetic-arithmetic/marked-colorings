/-
Two top types and the common congruence for their letter degrees.
-/
import FracDenom.TriplesStars

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


structure Root (W : Finset V) (A : Finset (Finset V)) (a : V) (T : Finset V) : Prop where
  base : T ∈ tri W
  center : a ∈ W
  off : a ∉ T
  rule : ∀ ⦃e⦄, e ∈ A → e = T ∨ a ∈ e ∧ Meet e T

structure Majority (W : Finset V) (A : Finset (Finset V)) (T : Finset V) : Prop where
  base : T ∈ tri W
  rule : ∀ ⦃e⦄, e ∈ A → ∃ f ∈ pairs T, f ⊆ e

def Level (n d : ℕ) : Prop :=
  d = 3 ∨ d+1 = n ∨ d+5 = 2*n ∨ d+9 = 3*n

structure Top (W : Finset V) (A : Finset (Finset V)) : Prop where
  total : A.card = 3*W.card-8
  level : ∀ z ∈ W, Level W.card (freq A z)
  form : (∃ a T, Root W A a T) ∨ (∃ T, Majority W A T)

theorem Duo.single (p : Duo W A x y U) (q : (side A x y).card = 1) : Top W A := by
  obtain ⟨e,w⟩ := card_eq_one.mp q
  have k : e ∈ pairs U := p.subset (by simp [w])
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp (size k)
  have h : a ∈ U := down k (by simp)
  have j : b ∈ U := down k (by simp)
  have m := p.many
  have s := p.count
  have r := p.two_stars w
  have g := stars_total h j n
  refine ⟨by rw [p.total,q,r]; omega,?_,.inl ⟨y,{x,a,b},?_⟩⟩
  · intro z hz
    unfold Level
    by_cases u : z = x
    · subst z; rw [p.subtotal,q]; omega
    by_cases v : z = y
    · subst z; rw [p.swap.subtotal,r]; omega
    have l := p.mem.mpr ⟨hz,u,v⟩
    rw [p.freq l,w,r,stars_freq h j n l,one_freq]
    split <;> omega
  obtain ⟨u,v,i⟩ := p.mem.mp h
  obtain ⟨l,o,t⟩ := p.mem.mp j
  have d : {x,a,b} ∈ A := (side_iff.mp (show {a,b} ∈ side A x y by simp [w])).1
  refine ⟨p.sub d,p.right,by simp [p.ne.symm,i.symm,t.symm],?_⟩
  intro e he
  by_cases f : y ∈ e
  · exact .inr ⟨f,p.meet he d⟩
  have z := (meet_pair.mp (p.hit he)).resolve_right f
  have a' := piece_side (piece_iff.mpr ⟨he,z,f⟩)
  rw [w,mem_singleton] at a'
  exact .inl (by rw [← a',insert_erase z])

theorem Duo.star_sub (p : Duo W A x y U) (l : Through (side A x y) z) :
    side A x y ⊆ star U z := fun _ h => mem_filter.mpr ⟨p.subset h,l h⟩

theorem Duo.many_star (p : Duo W A x y U) (l : Through (side A x y) z)
    (k : 3 ≤ (side A x y).card) : Top W A := by
  obtain ⟨e,i⟩ := p.present
  have a := down (p.subset i) (l i)
  have g := by_three p.subset p.swap.subset (p.cross y x) l k
  have w := Subset.antisymm (p.star_sub l) (p.swap.along g)
  have r := Subset.antisymm (p.swap.star_sub g) (p.along l)
  have m := p.many
  have s := p.count
  refine ⟨by rw [p.total,w,r,star_card a]; omega,?_,.inr ⟨{x,y,z},?_⟩⟩
  · intro u hu
    unfold Level
    by_cases e : u = x
    · subst u; rw [p.subtotal,w,star_card a]; omega
    by_cases b : u = y
    · subst u; rw [p.swap.subtotal,r,star_card a]; omega
    have h := p.mem.mpr ⟨hu,e,b⟩
    rw [p.freq h,w,r,star_freq a h]
    split <;> omega
  obtain ⟨b,c,d⟩ := p.mem.mp a
  refine ⟨three p.left p.right b p.ne c.symm d.symm,?_⟩
  intro f hf
  rcases p.each hf with u|⟨h,u,rfl⟩|⟨h,u,rfl⟩
  · exact ⟨_,in_pair (by simp) (by simp) p.ne,u⟩
  · exact ⟨_,in_pair (by simp) (by simp) c.symm,by simp [insert_subset_iff,l u]⟩
  exact ⟨_,in_pair (by simp) (by simp) d.symm,by simp [insert_subset_iff,g u]⟩

end FracDenom.Triples
