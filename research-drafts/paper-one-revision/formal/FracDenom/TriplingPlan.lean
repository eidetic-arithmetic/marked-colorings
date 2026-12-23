/-
Keep two letter groups in each row entry and use the given coloring in the remaining palette.
-/
import FracDenom.TriplingBuffer

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}
variable {w : Test C} {i j : Row C}
variable {A : V → Test C → Bool → Finset Ω}

theorem group_disjoint (p : Groups (univ : Finset (Fin n)) k P) (h : Disjoint e f) :
    Disjoint (e.biUnion P) (f.biUnion P) := by
  refine disjoint_left.mpr fun o l m => ?_
  obtain ⟨a,i,u⟩ := mem_biUnion.mp l
  obtain ⟨b,j,v⟩ := mem_biUnion.mp m
  exact disjoint_left.mp (p.apart (mem_univ _) (mem_univ _)
    (show a ≠ b from fun g => disjoint_left.mp h i (g.symm ▸ j))) u v

structure Plan (G : SimpleGraph V) (r : V) (k : ℕ)
    (P : Fin n → Finset Ω) (A : V → Test C → Bool → Finset Ω) : Prop where
  groups : Groups univ k P
  root : ∀ w, A r w false = P (key w)
  size : ∀ x w u, (A x w u).card = k
  clear : ∀ x w u, Disjoint (A x w u) ((univ \ w.val).biUnion P)
  lines : ∀ ⦃x y u v⦄, link G x y u v → ∀ w, Disjoint (A x w u) (A y w v)

theorem plan [Fintype Ω] (g : 9 ≤ n) (p : Fintype.card Ω = n*k+d)
    (h : HasFold G k (3*k+d)) (r : V) (C : Finset (Fin n)) :
    ∃ (P : Fin n → Finset Ω) (A : V → Test C → Bool → Finset Ω), Plan G r k P A := by
  have init : Groups (∅ : Finset (Fin n)) k (fun _ => (∅ : Finset Ω)) :=
    ⟨by simp,by simp⟩
  obtain ⟨P,b,-⟩ := init.complete (by rw [Fintype.card_fin]; omega)
  let R (w : Test C) := univ \ (univ \ w.val).biUnion P
  have sz (w : Test C) : (R w).card = 3*k+d := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,(b.piece _).total,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size w.property,
      Nat.sub_mul]
    have := Nat.mul_le_mul_right k (show 3 ≤ n by omega)
    omega
  have l (w : Test C) : P (key w) ⊆ R w := by
    intro o j
    refine mem_sdiff.mpr ⟨mem_univ _,fun i => ?_⟩
    obtain ⟨a,u,v⟩ := mem_biUnion.mp i
    exact disjoint_left.mp (b.apart (mem_univ _) (mem_univ _)
      (show key w ≠ a from fun q => (mem_sdiff.mp u).2 (q ▸ key_in w))) j v
  choose B u v a using fun w => buffers h (sz w) r (l w) (b.size _ (mem_univ _))
  exact ⟨P,fun x w => B w x,b,u,fun x w t => (v w x t).2,
    fun x w t => Disjoint.mono_left (v w x t).1 sdiff_disjoint,
    fun _ _ _ _ e w => a w e⟩

theorem Plan.avoids (p : Plan G r k P A) (x : V) (u : Bool) (l : Disjoint w.val T) :
    Disjoint (A x w u) (T.biUnion P) := by
  apply Disjoint.mono_right _ (p.clear x w u)
  apply biUnion_subset_biUnion_of_subset_left
  exact fun _ i => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp l i⟩

theorem Plan.index (p : Plan G r k P A) (x : V) (u : Bool)
    (j : e ∈ pairs (univ \ w.val)) : Disjoint (A x w u) (e.biUnion P) :=
  Disjoint.mono_right (biUnion_subset_biUnion_of_subset_left _ (down j)) (p.clear x w u)

end FracDenom.Tripling
