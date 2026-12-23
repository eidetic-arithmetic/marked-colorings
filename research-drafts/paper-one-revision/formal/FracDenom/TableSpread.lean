/-
Separated representatives in arbitrarily specified fibers.
Multiplying their size by one plus the number of sites
leaves room for all the successive ball exclusions.
-/
import FracDenom.TableArms

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Girth
variable {V I : Type} [Fintype V] [Fintype I] {g d n : ℕ}
    {H : SimpleGraph (Point V n)}

theorem spread (hd : DegLE H d) (hn : Fintype.card I * (d+1)^g < n) (a : I → V) :
    ∃ z : I → Fin n, ∀ i j, i ≠ j → Far H (g+1) (a i,z i) (a j,z j) := by
  classical
  suffices hh : ∀ S : Finset I, ∃ z : I → Fin n, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Far H (g+1) (a i,z i) (a j,z j) by
    obtain ⟨z,hz⟩ := hh univ
    exact ⟨z,fun i j => hz i (mem_univ _) j (mem_univ _)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => ⟨0,by omega⟩,by simp⟩
  | insert i S hi ih =>
    obtain ⟨z,hz⟩ := ih
    choose B hb hf using fun j => small_ball hd g (a j,z j)
    have hl : (S.biUnion B).card < n :=
      (card_biUnion_le.trans (Selection.sum_cap _ (card_le_univ _) (fun j _ => hb j))).trans_lt hn
    obtain ⟨u,hu⟩ : ∃ u, (a i,u) ∉ S.biUnion B := by
      by_contra! h
      have ho := card_le_card_of_injOn (s := (univ : Finset (Fin n))) (t := S.biUnion B)
        (Prod.mk (a i)) (fun u _ => h u) (fun _ _ _ _ e => congrArg Prod.snd e)
      exact hl.not_ge (by simpa using ho)
    have hnew (j) (hj : j ∈ S) : Far H (g+1) (a j,z j) (a i,u) :=
      hf j _ (fun e => hu (mem_biUnion.mpr ⟨j,hj,e⟩))
    have hne (j) (hj : j ∈ S) : j ≠ i := fun he => hi (he ▸ hj)
    refine ⟨Function.update z i u,?_⟩
    intro j pj k pk e
    rcases mem_insert.mp pj with rfl|hj <;> rcases mem_insert.mp pk with rfl|hk
    · exact (e rfl).elim
    · rw [Function.update_self,Function.update_of_ne (hne _ hk)]
      exact (hnew _ hk).symm
    · rw [Function.update_of_ne (hne _ hj),Function.update_self]
      exact hnew _ hj
    rw [Function.update_of_ne (hne _ hj),Function.update_of_ne (hne _ hk)]
    exact hz _ hj _ hk e

end FracDenom.Interpolation
