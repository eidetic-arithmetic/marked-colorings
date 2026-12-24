/-
Preserving the full distance profile with one extra vertex.
-/
import FracDenom.RootDemandApex

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}


lemma direct_fill (p : feasible F s d n) (l : d ≤ s) :
    pairCount (apex F) none (some none) s (s+n) (s-d) := by
  obtain ⟨L,_,q,k⟩ := relocate p (univ : Finset (Fin n)) (by simp)
  obtain ⟨C,_,h⟩ := exists_subset_card_eq
    (show s-d ≤ #(univ : Finset (Fin s)) by simp)
  let T : Point V W → Finset (Fin s ⊕ Fin n)
    | none => univ.disjSum ∅
    | some i => (if i = none then C else ∅).disjSum (L i)
  have e (v) : #(T v) = s := by
    rcases v with _|(_|_) <;> simp [T,q,demand,h]
    omega
  have w : ∀ ⦃i j⦄, (apex F).Adj i j → Disjoint (T i) (T j) := by
    intro i j a
    rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
      simp [apex_adj,apartRoot] at a
    all_goals simp only [T,reduceCtorEq,↓reduceIte]
    all_goals
      rw [Finset.disjoint_left]
      rintro (o | o) <;> simp only [inl_mem_disjSum,inr_mem_disjSum,notMem_empty,
        not_false_eq_true,implies_true,false_implies]
    all_goals exact fun v => Finset.disjoint_left.mp (k a) v
  refine ⟨_,inferInstance,inferInstance,⟨T,e,w⟩,by simp,fun _ => ?_⟩
  have r : T none ∩ T (some none) = C.disjSum ∅ := by
    ext (i|i) <;> simp [T]
  change #(T none ∩ T (some none)) = _
  rw [r,card_disjSum,h,card_empty,add_zero]

theorem direct_test [Fintype V] [Fintype W] (l : d ≤ s) :
    pairCount (apex F) none (some none) s n (s-d) ↔ s+price F s d ≤ n := by
  constructor
  · rintro ⟨Ω,i,j,f,rfl,w⟩
    have v := limit (apex_lower f (w ()) l)
    have b := card_le_univ (f.colors none)
    rw [f.size] at b
    omega
  intro e
  exact (direct_fill (has F s d) l).pad e

end FracDenom.RootDemand
