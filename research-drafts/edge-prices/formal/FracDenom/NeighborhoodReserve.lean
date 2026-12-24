/-
Every common neighbor must meet its row deficit outside all private row names.
-/
import FracDenom.NeighborhoodRows

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable [DecidableEq Ω] {A B C R : Finset Ω} {X Y : I → Finset Ω}
variable (f : Fold (graph K ρ) Ω s)
variable [Fintype I] [Fintype Ω]

def pool := univ \ (topSet f ∪ univ.biUnion (rest f))

lemma remaining (w : W) :
    f.colors (.key w) \ pool f ⊆ rest f (ρ w) := by
  intro o h
  obtain ⟨p,n⟩ := mem_sdiff.mp h
  have ht : o ∉ topSet f := by
    have l : Disjoint (f.colors (.key w)) (topSet f) := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨f.separate trivial,f.separate trivial⟩,f.separate trivial⟩
    exact disjoint_left.mp l p
  have j : o ∈ univ.biUnion (rest f) := by
    by_contra t
    exact n (mem_sdiff.mpr ⟨mem_univ _,fun v => (mem_union.mp v).elim ht t⟩)
  obtain ⟨i,_,u⟩ := mem_biUnion.mp j
  by_cases z : ρ w = i
  · rwa [z]
  have s : Disjoint (f.colors (.key w)) (bands f i) :=
    disjoint_union_right.mpr ⟨f.separate z,f.separate z⟩
  exact (disjoint_left.mp s p (mem_sdiff.mp u).1).elim

theorem demand : Serves K (need f ∘ ρ) #(pool f) := by
  apply portion (pool f) (fun w => f.colors (.key w))
  · intro w
    have u := card_le_card (remaining f w)
    have h := card_sdiff_add_card_inter (f.colors (.key w)) (pool f)
    rw [f.size] at h
    simp only [Function.comp_apply,need]
    omega
  intro x y g
  exact f.separate g

theorem room :
    #(topSet f) + Fintype.card I*s + #(pool f) ≤ Fintype.card Ω + ∑ i, need f i := by
  have e : Disjoint (univ.biUnion (rest f)) (topSet f) := by
    refine disjoint_left.mpr ?_
    intro o h t
    obtain ⟨i,_,z⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp z).2 t
  have h := card_sdiff_add_card_eq_card (subset_univ (topSet f ∪ univ.biUnion (rest f)))
  rw [card_univ,card_union_of_disjoint e.symm,total (sep_rest f)] at h
  change #(pool f) + _ = _ at h
  have u : Fintype.card I*s ≤ (∑ i, #(rest f i)) + ∑ i, need f i := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : I, s := by simp
      _ ≤ _ := sum_le_sum fun i _ => by unfold need; omega
  omega

end FracDenom.Neighborhood
