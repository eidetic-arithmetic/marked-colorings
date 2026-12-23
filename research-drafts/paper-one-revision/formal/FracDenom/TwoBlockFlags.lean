/-
Elementary tests on the two sides of a split.
-/
import FracDenom.TwoBlockSplit

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}

def Both (A : I → V) (a b : V) := Has A a ∧ Has A b

def Two (A : I → V) (a b d : V) :=
  Both A a b ∨ Both A a d ∨ Both A b d

def Test (A C : I → V) (a b d : V) (r : I) :=
  Both A a b ∨ (Both A a d ∧ C r = b) ∨ (Both A b d ∧ C r = a)

theorem Split.unique (g : Split A C) (x : V) : Has C x ↔ ¬Has A x :=
  ⟨fun h k => g.out k h,g.other⟩

theorem Split.two (g : Split A C) (a b d : V) :
    Two C a b d ↔ ¬Two A a b d := by
  unfold Two Both
  simp only [g.unique]
  tauto

theorem Two.some {A : I → V} (p : Two A a b d) :
    ∃ i, A i ∈ ({a,b,d} : Finset V) := by
  rcases p with ⟨⟨i,h⟩,_⟩|⟨⟨i,h⟩,_⟩|⟨⟨i,h⟩,_⟩ <;> exact ⟨i,by simp [h]⟩

theorem two_of (g : Function.Injective A) (n : i ≠ j)
    (p : A i ∈ ({a,b,d} : Finset V)) (q : A j ∈ ({a,b,d} : Finset V)) :
    Two A a b d := by
  have h := g.ne n
  simp only [mem_insert,mem_singleton] at p q
  have := has_apply A i
  have := has_apply A j
  unfold Two Both
  grind

theorem Split.no_both (g : Split A C) (q : Both A a b) : ¬Both C a b :=
  fun h => g.out q.1 h.1

theorem test_swap : Test A C b a d r ↔ Test A C a b d r := by
  unfold Test Both
  tauto

theorem test_two (h : Test A C a b d r) : Two A a b d := by
  unfold Test at h
  unfold Two
  tauto

theorem both_swap : Both A b a ↔ Both A a b := and_comm

theorem two_swap : Two A b a d ↔ Two A a b d := by
  unfold Two Both
  tauto

theorem two_cycle : Two A b d a ↔ Two A a b d := by
  unfold Two Both
  tauto

theorem test_disjoint (g : Split A C) (h : Test A C a b d r) : ¬ Test C A a b d r :=
  fun k => (g.two a b d).mp (test_two k) (test_two h)

variable [Fintype I]

theorem missing (h : 3 ≤ Fintype.card I) (p : Function.Injective A)
    {Z : Finset V} (n : Z.card ≤ 3) (q : ∃ x ∈ Z, ¬Has A x) : ∃ i, A i ∉ Z := by
  by_contra! w
  have hs : univ.image A ⊆ Z := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact w i
  have d := eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ p,card_univ]; omega)
  obtain ⟨x,hx,k⟩ := q
  rw [← d] at hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact k (has_apply _ _)

end FracDenom.TwoBlock
