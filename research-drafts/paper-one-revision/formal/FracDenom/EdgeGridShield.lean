/-
Restrictions imposed by a new column against the original rows.
-/
import FracDenom.EdgeGridSpecial
import FracDenom.WitnessLabels

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}
variable [Fintype Ω] {F : I → Finset V → Finset Ω}
variable {α β : ℕ} {l : Ω → Option (V ⊕ I)}
variable {E : I → Finset V} {j k : I}

structure Matching (E : I → Finset V) : Prop where
  card : ∀ i, (E i).card = 2
  apart : ∀ ⦃i j⦄, i ≠ j → Disjoint (E i) (E j)

def Shield (F : I → Finset V → Finset Ω) (E : I → Finset V) (o : Ω) (j : I) :=
  ∀ ⦃r e⦄, r ≠ j → e.card = 2 → o ∈ F r e → Meet e (E j)

def Sealed (F : I → Finset V → Finset Ω) (E : I → Finset V) :=
  ∀ ⦃o j k⦄, Shield F E o j → Shield F E o k → j = k

def Separate (E : I → Finset V) (a b : V) := ∀ j, a ∈ E j → b ∉ E j

def Miss (E : I → Finset V) (Z : Finset V) := ∀ j, ¬Z ⊆ E j

omit [Fintype V] [Fintype I] [Fintype Ω] in
theorem Separate.miss (g : Separate E a b) (x : a ∈ Z) (y : b ∈ Z) : Miss E Z :=
  fun j h => g j (h x) (h y)

omit [Fintype V] [Fintype I] [Fintype Ω] in
theorem Matching.miss (m : Matching E) (h : 3 ≤ Z.card) : Miss E Z := by
  intro j hs
  have := card_le_card hs
  rw [m.card] at this
  omega

omit [Fintype V] [Fintype I] [Fintype Ω] in
theorem Matching.only (m : Matching E) (p : a ∈ E j) (q : a ∈ E k) : j = k :=
  by_contra fun n => disjoint_left.mp (m.apart n) p q

omit [Fintype V] [Fintype I] [Fintype Ω] in
theorem Shield.row (q : Shield F E o j) (g : Miss E Z) (k : Miss E S)
    (d : Disjoint Z S) (h : ∀ x ∈ Z, ∀ y ∈ S, o ∈ F r {x,y}) : j = r := by
  by_contra n
  obtain ⟨x,hx,l⟩ := not_subset.mp (g j)
  obtain ⟨y,hy,v⟩ := not_subset.mp (k j)
  have ne : x ≠ y := fun a => disjoint_left.mp d hx (a.symm ▸ hy)
  exact (pair_meet.mp (q (Ne.symm n) (card_pair ne) (h x hx y hy))).elim l v

omit [Fintype V] [Fintype Ω] in
theorem Shield.letter (q : Shield F E o j) (hc : 3 ≤ Fintype.card I)
    (g : Miss E S) (n : a ∉ S) (h : ∀ y ∈ S, ∀ r, o ∈ F r {a,y}) : a ∈ E j := by
  obtain ⟨y,hy,l⟩ := not_subset.mp (g j)
  obtain ⟨s,v,_⟩ := Witness.third hc j j
  have d : a ≠ y := fun e => n (e.symm ▸ hy)
  exact (pair_meet.mp (q v (card_pair d) (h y hy s))).resolve_right l

omit [Fintype V] [Fintype Ω] in
theorem Shield.triangle (q : Shield F E o j) (hc : 3 ≤ Fintype.card I)
    (m : Matching E) (v : Z.card = 3)
    (h : ∀ r, ∀ e ∈ pairs Z, o ∈ F r e) : E j ⊆ Z := by
  obtain ⟨s,n,_⟩ := Witness.third hc j j
  exact (mem_powersetCard.mp (triangle_meet v (m.card j) fun e he =>
    (q n (mem_powersetCard.mp he).2 (h s e he)).symm)).1

end FracDenom.EdgeGrid
