/-
Freeing two places in each row for arbitrary pairs of letters.
-/
import FracDenom.PanelsBoard

open Finset
namespace FracDenom.Panels

open TwoBlock SwitchRows
open scoped Classical
variable {I X K V : Type} {κ : X → K} {m : K → ℕ} {k l : K}
variable {S T U W : Finset X} {R H : I → Finset X} {A B C D : I → X}
variable {i j r s o : I} {x y z : X}
variable {f : V → X} {e e' : Finset V} {P Q : I → V}

noncomputable def rest (R : I → Finset X) (A B : I → X) (i : I) :=
  R i \ {A i,B i}

noncomputable def place (H : I → Finset X) (f : V → X) (i : I) (e : Finset V) :=
  H i ∪ e.image f

structure Slot (κ : X → K) (m : K → ℕ) (H : I → Finset X) (f : V → X) : Prop where
  inj : Function.Injective f
  apart : ∀ ⦃i j⦄, i ≠ j → Disjoint (H i) (H j)
  outside : ∀ i v, f v ∉ H i
  panel : ∀ i e, e.card = 2 → Panel κ m (place H f i e)

theorem rest_sub (R : I → Finset X) (A B : I → X) (i : I) :
    rest R A B i ⊆ R i := sdiff_subset

theorem Board.outside (p : Board κ m R) (a : Path κ k R A) (b : Path κ k R B)
    (i : I) (v : PairIndex I) : letters A B v ∉ rest R A B i := by
  intro h
  obtain ⟨q,n⟩ := mem_sdiff.mp h
  rcases v with j|j
  · have := p.unique q (a.mem j)
    subst j
    exact n (mem_insert_self ..)
  have := p.unique q (b.mem j)
  subst j
  exact n (by simp [letters])

theorem Board.slot (p : Board κ m R) (a : Path κ k R A) (b : Path κ k R B) (w : Apart A B) :
    Slot κ m (rest R A B) (letters A B) := by
  have q := p.inject a b w
  refine ⟨q,fun i j d => Disjoint.mono (rest_sub ..) (rest_sub ..) (p.apart d),
    p.outside a b,fun i e he => ?_⟩
  have u : {A i,B i} ⊆ R i := by simp [insert_subset_iff,a.mem,b.mem]
  refine (p.panel i).exchange u (uniform_pair (a.same i) (b.same i))
    (uniform_image (letter_key a b) e) ?_ ?_
  · rw [card_pair (w i),card_image_of_injective _ q,he]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact p.outside a b i v hx

theorem Slot.disjoint (z : Slot κ m H f) (n : i ≠ j) (w : Disjoint e e') :
    Disjoint (place H f i e) (place H f j e') := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases mem_union.mp hx with q|q <;> rcases mem_union.mp hy with g|g
  · exact disjoint_left.mp (z.apart n) q g
  · obtain ⟨v,_,rfl⟩ := mem_image.mp g
    exact z.outside i v q
  · obtain ⟨v,_,rfl⟩ := mem_image.mp q
    exact z.outside j v g
  obtain ⟨v,hv,rfl⟩ := mem_image.mp q
  obtain ⟨u,hu,m⟩ := mem_image.mp g
  exact disjoint_left.mp w hv (z.inj m ▸ hu)

end FracDenom.Panels
