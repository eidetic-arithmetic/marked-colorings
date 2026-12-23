/-
The intersection through a pair. Two consecutive intersections lie in one list.
-/
import FracDenom.SixRoutesMatch

open Finset
namespace FracDenom.SixRoutes

open Triples FourPairs
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end between)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {w c r : V} {J R : Finset (Finset V)} {l m : Finset V}
variable {Ω : Type} {D R' N : Finset Ω} {F F' : Finset V → Finset Ω} {k : ℕ} {o : Ω}


structure Lists (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω) : Prop where
  length : ∀ ⦃e⦄, e ∈ tri W → (F e).card+2 = 3*k
  sep : ∀ ⦃e⦄, e ∈ tri W → ∀ ⦃f⦄, f ∈ tri W → Disjoint e f → Disjoint (F e) (F f)

theorem tri_mono (h : U ⊆ W) (k : e ∈ tri U) : e ∈ tri W :=
  mem_powersetCard.mpr ⟨(down k).trans h,size k⟩

theorem pair_mono (h : U ⊆ W) (k : e ∈ pairs U) : e ∈ pairs W :=
  mem_powersetCard.mpr ⟨(down k).trans h,size k⟩

theorem Lists.sub (p : Lists W k F) (h : U ⊆ W) : Lists U k F :=
  ⟨fun _ i => p.length (tri_mono h i),fun _ i _ j => p.sep (tri_mono h i) (tri_mono h j)⟩

noncomputable def core (U : Finset V) (D : Finset Ω) (F : Finset V → Finset Ω)
    (e : Finset V) := D.filter (fun o => ∀ T ∈ tri U, e ⊆ T → o ∈ F T)

theorem core_sub (t : T ∈ tri U) (h : e ⊆ T) : core U D F e ⊆ F T :=
  fun _ g => (mem_filter.mp g).2 _ t h

theorem Lists.joint (p : Lists U k F) (D : Finset Ω) (t : T ∈ tri U) (h : e ⊆ T) (l : f ⊆ T) :
    (core U D F e ∪ core U D F f).card + 2 ≤ 3*k := by
  rw [← p.length t]
  exact Nat.add_le_add_right (card_le_card (union_subset (core_sub t h) (core_sub t l))) 2

theorem complement (p : U.card = 6) (h : e ∈ tri U) : U \ e ∈ tri U :=
  mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset (down h),p,size h]⟩

theorem Lists.apart (p : Lists U k F) (D : Finset Ω) (s : U.card = 6)
    (h : e ∈ pairs U) (l : f ∈ pairs U) (d : Disjoint e f) :
    Disjoint (core U D F e) (core U D F f) := by
  have g : e ⊆ U \ f := fun _ i => mem_sdiff.mpr ⟨down h i,disjoint_left.mp d i⟩
  obtain ⟨T,v,w,t⟩ := exists_subsuperset_card_eq g (show e.card ≤ 3 by rw [size h]; decide)
    (show 3 ≤ (U \ f).card by rw [card_sdiff_of_subset (down l),s,size l]; decide)
  have j : T ∈ tri U := mem_powersetCard.mpr ⟨w.trans sdiff_subset,t⟩
  have r : f ⊆ U \ T := fun x i => mem_sdiff.mpr
    ⟨down l i,fun n => (mem_sdiff.mp (w n)).2 i⟩
  exact Disjoint.mono (core_sub j v) (core_sub (complement s j) r)
    (p.sep j (complement s j) sdiff_disjoint.symm)

theorem middle (h : (D ∪ R').card + 2 ≤ 3*k) (l : (R' ∪ N).card + 2 ≤ 3*k)
    (a : 2*k ≤ D.card + 1) (b : 2*k ≤ N.card + 1) (d : Disjoint D N) :
    R'.card + 2 ≤ 2*k := by
  have t : R' ⊆ (D ∪ R') \ D ∪ ((R' ∪ N) \ N) := by
    intro o i
    by_cases k : o ∈ D
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ i,disjoint_left.mp d k⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ i,k⟩)
  have q := (card_le_card t).trans (card_union_le ..)
  rw [card_sdiff_of_subset subset_union_left,card_sdiff_of_subset subset_union_right] at q
  omega

end FracDenom.SixRoutes
