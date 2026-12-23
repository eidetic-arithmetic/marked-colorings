/-
An odd circuit of pairs transmits equality along two disjointness steps.
-/
import FracDenom.FourPairsRead

open Finset
namespace FracDenom.SixRoutes

open Triples FourPairs
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {w c r : V} {J R : Finset (Finset V)} {l m : Finset V}


def Parallel (R : Finset (Finset V)) (q : Finset V → Prop) :=
  ∀ ⦃e⦄, e ∈ R → ∀ ⦃g⦄, g ∈ R → ∀ ⦃f⦄, f ∈ R →
    Disjoint e g → Disjoint g f → (q e ↔ q f)

structure Linked (R : Finset (Finset V)) : Prop where
  start : R.Nonempty
  next : ∀ ⦃e⦄, e ∈ R → ∃ g ∈ R, Disjoint e g
  rule : ∀ q : Finset V → Prop, Parallel R q → ∀ ⦃e⦄, e ∈ R →
    ∀ ⦃f⦄, f ∈ R → (q e ↔ q f)

structure Route (U : Finset V) (J : Finset (Finset V)) : Prop where
  six : U.card = 6
  sub : J ⊆ pairs U
  active : ∀ ⦃e⦄, e ∈ J → ∀ ⦃T⦄, T ∈ tri (U \ e) → ∃ f ∈ J, f ⊆ T
  circuit : ∃ R ⊆ J, Linked R

theorem Linked.constant {α : Type} (p : Linked R) (F : Finset V → α)
    (h : ∀ ⦃e⦄, e ∈ R → ∀ ⦃g⦄, g ∈ R → ∀ ⦃f⦄, f ∈ R →
      Disjoint e g → Disjoint g f → F e = F f) (u : e ∈ R) (v : f ∈ R) :
    F e = F f :=
  (p.rule (fun a => F e = F a) (fun _ i _ j _ k m n => by dsimp only; rw [h i j k m n]) u v).mp rfl

theorem link_three (p : Disjoint e f) (q : Disjoint f g) (r : Disjoint g e) :
    Linked {e,f,g} := by
  let R : Finset (Finset V) := {e,f,g}
  have a : e ∈ R := by simp [R]
  have b : f ∈ R := by simp [R]
  have c : g ∈ R := by simp [R]
  refine ⟨⟨e,a⟩,?_,?_⟩
  · intro h i
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl
    · exact ⟨_,b,p⟩
    · exact ⟨_,c,q⟩
    exact ⟨_,a,r⟩
  intro P t u i v j
  have h := t a b c p q
  have k := t b c a q r
  simp only [mem_insert,mem_singleton] at i j
  grind

theorem link_five (a : Disjoint e f) (b : Disjoint f g) (c : Disjoint g l)
    (d : Disjoint l m) (u : Disjoint m e) : Linked {e,f,g,l,m} := by
  let R : Finset (Finset V) := {e,f,g,l,m}
  have i : e ∈ R := by simp [R]
  have j : f ∈ R := by simp [R]
  have k : g ∈ R := by simp [R]
  have s : l ∈ R := by simp [R]
  have t : m ∈ R := by simp [R]
  refine ⟨⟨e,i⟩,?_,?_⟩
  · intro h r
    simp only [mem_insert,mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,j,a⟩
    · exact ⟨_,k,b⟩
    · exact ⟨_,s,c⟩
    · exact ⟨_,t,d⟩
    exact ⟨_,i,u⟩
  intro P h A w B r
  have h₁ := h i j k a b
  have h₂ := h j k s b c
  have h₃ := h k s t c d
  have h₄ := h s t i d u
  simp only [mem_insert,mem_singleton] at w r
  grind

theorem circuit_of_three (a : e ∈ J) (b : f ∈ J) (c : g ∈ J)
    (p : Disjoint e f) (q : Disjoint f g) (r : Disjoint g e) :
    ∃ R ⊆ J, Linked R := ⟨_,insert_subset a (insert_subset b (singleton_subset_iff.mpr c)),
      link_three p q r⟩

theorem Route.next (p : Route U J) (k : e ∈ J) : ∃ f ∈ J, Disjoint e f := by
  have h := p.sub k
  obtain ⟨S,s,t⟩ := exists_subset_card_eq (show 3 ≤ (U \ e).card by
    rw [card_sdiff_of_subset (down h),p.six,size h]; decide)
  obtain ⟨f,r,l⟩ := p.active k (mem_powersetCard.mpr ⟨s,t⟩)
  exact ⟨_,r,Disjoint.mono_right (l.trans s) sdiff_disjoint.symm⟩

end FracDenom.SixRoutes
