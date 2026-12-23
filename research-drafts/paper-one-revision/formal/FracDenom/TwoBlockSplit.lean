/-
Splits of a two-block alphabet and their diagonal matchings.
-/
import FracDenom.EdgeGridSealTriple

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}

structure Split (A C : I → V) : Prop where
  left : Function.Injective A
  right : Function.Injective C
  gap : ∀ i j, A i ≠ C j
  full : ∀ x, (∃ i, A i = x) ∨ (∃ j, C j = x)

def Has (A : I → V) (x : V) := ∃ i, A i = x

noncomputable def diag (A C : I → V) (i : I) : Finset V := {A i,C i}

theorem Split.symm (g : Split A C) : Split C A :=
  ⟨g.right,g.left,fun i j => (g.gap j i).symm,fun x => (g.full x).symm⟩

theorem Split.cover (g : Split A C) (x : V) : Has A x ∨ Has C x := g.full x

theorem Split.out (g : Split A C) (h : Has A x) : ¬Has C x := by
  rintro ⟨j,k⟩
  obtain ⟨i,l⟩ := h
  exact g.gap i j (l.trans k.symm)

theorem Split.other (g : Split A C) (h : ¬Has A x) : Has C x :=
  (g.cover x).resolve_left h

theorem Split.apart (g : Split A C) (p : i ≠ j) (q : r ≠ s) :
    Disjoint ({A i,C r} : Finset V) {A j,C s} := by
  simp [disjoint_left,g.left.ne p,g.right.ne q,g.gap,g.symm.gap]

theorem Split.matching (g : Split A C) : Matching (diag A C) :=
  ⟨fun i => card_pair (g.gap i i),fun _ _ n => g.apart n n⟩

theorem Split.permute (g : Split A C) (σ τ : Equiv.Perm I) :
    Split (A ∘ σ) (C ∘ τ) := by
  refine ⟨g.left.comp σ.injective,g.right.comp τ.injective,fun i j => g.gap _ _,fun x => ?_⟩
  rcases g.full x with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact .inl ⟨σ.symm i,by simp⟩
  exact .inr ⟨τ.symm i,by simp⟩

@[simp] theorem has_apply (A : I → V) (i : I) : Has A (A i) := ⟨i,rfl⟩

@[simp] theorem has_comp (A : I → V) (σ : Equiv.Perm I) : Has (A ∘ σ) x ↔ Has A x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨σ.symm i,by simp⟩

theorem Split.separate (g : Split A C) (p : Has A a) (q : Has A b) (n : a ≠ b) :
    Separate (diag A C) a b := by
  intro i h k
  simp only [diag,mem_insert,mem_singleton] at h k
  exact n ((h.resolve_right (fun z => g.out p ⟨i,z.symm⟩)).trans
    (k.resolve_right (fun z => g.out q ⟨i,z.symm⟩)).symm)

variable [Fintype V] [Fintype I]

theorem of_size (h : Fintype.card V = 2 * Fintype.card I)
    (p : Function.Injective A) (q : Function.Injective C) (w : ∀ i j, A i ≠ C j) :
    Split A C := by
  have k : Disjoint (univ.image A) (univ.image C) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    exact w i j e.symm
  have e : univ.image A ∪ univ.image C = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,h,card_union_of_disjoint k,card_image_of_injective _ p,
      card_image_of_injective _ q,card_univ,two_mul]
  refine ⟨p,q,w,fun x => ?_⟩
  have : x ∈ univ.image A ∪ univ.image C := by simp [e]
  simpa using this

end FracDenom.TwoBlock
