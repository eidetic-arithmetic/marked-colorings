/-
The one-transversal case at order seven.
-/
import FracDenom.TriplesRare

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


theorem Duo.budget (p : Duo W A x y U) (h : A.card ≤ W.card + 4) : Budget W A 1 6 := by
  refine ⟨{{x,y}},singleton_subset_iff.mpr p.pair,card_singleton _,?_⟩
  have e : leftOver {{x,y}} A = A \ above A {x,y} := by
    ext
    simp [leftOver,Avoid]
    tauto
  rw [e,card_sdiff_of_subset (show above A {x,y} ⊆ A from filter_subset _ _),p.above_card p.pair p.hit]
  omega

theorem third_count (d : U.card = 5) (f : V → ℕ)
    (l : ∀ v ∈ U, f v ≤ 5) (j : ∃ z ∈ U, f z = 1) (m : ∑ z ∈ U, f z = 17) :
    (U.filter (fun z => 3 ∣ f z)).card ≤ 2 := by
  obtain ⟨w,h,q⟩ := j
  have e (v) (i : v ∈ U) :
      f v + (if 3 ∣ f v then 2 else 0) + (if v = w then 4 else 0) ≤ 5 := by
    have := l v i
    split_ifs <;> first | omega | (subst v; omega)
  have k := sum_le_sum e
  rw [sum_add_distrib,sum_add_distrib,m,← sum_filter,sum_const,smul_eq_mul,
    sum_ite_eq' _ w,ite_eq_left h,sum_const,d,smul_eq_mul] at k
  omega

theorem Duo.third (p : Duo W A x y U) (a : NoPoint (side A x y))
    (b : NoPoint (side A y x)) : Third W A := by
  have c := p.cross x y
  have i := p.subset
  have j := p.swap.subset
  have m := a.six b c i j
  have k := p.total
  have d := p.count
  have := p.many
  have g : A.card ≤ W.card + 4 := by omega
  refine ⟨g,p.budget g,?_⟩
  intro l r
  have x' := a.four b c i j
  have y' := b.four a c.symm j i
  have u := p.subtotal
  have v := p.swap.subtotal
  have ax : Triples.freq A x ≤ 9 := by omega
  have ay : Triples.freq A y ≤ 9 := by omega
  have w : ∀ z ∈ U, Triples.freq A z ≤ 5 := by
    intro z hz
    rw [p.freq hz]
    have := a.low c.symm j i z
    have := b.low c i j z
    omega
  obtain ⟨z,h,e,t⟩ := a.unused b c i j p.big
  have one : Triples.freq A z = 1 := by rw [p.freq h,e,t]
  refine ⟨?_,⟨z,(p.mem.mp h).1,one⟩,?_⟩
  · intro o ho
    by_cases q : o = x
    · rwa [q]
    by_cases n : o = y
    · rwa [n]
    exact (w o (p.mem.mpr ⟨ho,q,n⟩)).trans (by decide)
  have nx : x ∉ U := by simp [p.mem]
  have ny : y ∉ U := by simp [p.mem]
  have s := sum_freq p.sub
  have s' : ∑ z ∈ U, Triples.freq A z = 17 := by
    rw [p.cover,sum_insert (by simp [p.ne,nx]),sum_insert ny] at s
    omega
  have q := third_count (by omega : U.card = 5) (Triples.freq A) w ⟨z,h,one⟩ s'
  have n : ¬ (3 ∣ Triples.freq A x ∧ 3 ∣ Triples.freq A y) := by omega
  rw [p.cover,filter_insert,filter_insert]
  split_ifs <;> first | omega |
    (apply (card_insert_le ..).trans; omega)

theorem Full.classify (p : Full W A) (m : 7 ≤ W.card) :
    Top W A ∨ Middle W A ∨ Third W A ∨ A.card ≤ 10 := by
  rcases p.split m with r|⟨x,y,U,h⟩
  · exact .inr (.inr (.inr r))
  rcases point_or (side A x y) with ⟨z,l⟩|l
  · exact (h.when_star l).imp_right Or.inl
  rcases point_or (side A y x) with ⟨z,r⟩|r
  · exact (h.swap.when_star r).imp_right Or.inl
  exact .inr (.inr (.inl (h.third l r)))

theorem Full.bound (p : Full W A) (m : 7 ≤ W.card) : A.card ≤ 3*W.card-8 := by
  rcases p.classify m with h|h|h|h
  · exact h.total.le
  · have := h.total; omega
  · have := h.total; omega
  omega

end FracDenom.Triples
