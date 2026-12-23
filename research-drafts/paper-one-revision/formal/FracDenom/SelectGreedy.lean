/-
Greedy choice with unequal demands and a common bound
on the number of names forbidden by any one name.
-/
import FracDenom.SelectBlock

open Finset SimpleGraph
namespace FracDenom.Selection
open Girth

variable {V Ω : Type} [Fintype V] {r D : ℕ} {R : SimpleGraph V}
    (C : Conflict V Ω r) {P : V → Finset Ω} {k : V → ℕ}

theorem greedy_on (hd : DegLE R D) (h : ∀ x, (D*r+1)*k x ≤ (P x).card)
    (U : Finset V) :
    ∃ f : V → Finset Ω, (∀ x ∈ U, f x ⊆ P x ∧ (f x).card = k x) ∧
      ∀ x ∈ U, ∀ y ∈ U, R.Adj x y →
        ∀ ⦃a⦄, a ∈ f x → ∀ ⦃b⦄, b ∈ f y → b ∉ C.ban x y a := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · exact ⟨fun _ => ∅,by simp⟩
    obtain ⟨x,hx,hk⟩ := exists_max_image U k hu
    obtain ⟨f,hf,he⟩ := ih _ (erase_ssubset hx)
    let N := nbr R x ∩ U.erase x
    let T := N.biUnion fun y => blocked C y x (f y)
    have ht : T.card ≤ D*r*k x := by
      rw [mul_assoc]
      refine card_biUnion_le.trans (sum_cap _ ((card_le_card inter_subset_left).trans
        (degree hd x)) ?_)
      intro y hy
      have hy' := (mem_inter.mp hy).2
      exact (width ..).trans (Nat.mul_le_mul_left _ ((hf y hy').2.trans_le
        (hk y (mem_of_mem_erase hy'))))
    have hc : k x ≤ (P x \ T).card := by
      have hh := h x
      rw [add_mul,one_mul] at hh
      exact le_trans (by omega) (le_card_sdiff ..)
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hc
    have clear {y a b} (hy : y ∈ U) (e : R.Adj x y) (ha : a ∈ S) (hb : b ∈ f y)
        (hc : b ∈ C.ban x y a) : False :=
      (mem_sdiff.mp (hS ha)).2 (mem_biUnion.mpr ⟨y,mem_inter.mpr
        ⟨mem_nbr.mpr e,mem_erase.mpr ⟨e.ne',hy⟩⟩,mem_blocked.mpr ⟨_,hb,C.rev hc⟩⟩)
    refine ⟨Function.update f x S,?_,?_⟩
    · intro y hy
      by_cases e : y = x
      · subst y; rw [Function.update_self]; exact ⟨hS.trans sdiff_subset,hs⟩
      rw [Function.update_of_ne e]
      exact hf _ (mem_erase.mpr ⟨e,hy⟩)
    intro y hy z hz e a ha b hb hc
    by_cases ey : y = x
    · subst y
      rw [Function.update_self] at ha
      rw [Function.update_of_ne e.ne'] at hb
      exact clear hz e ha hb hc
    rw [Function.update_of_ne ey] at ha
    by_cases ez : z = x
    · subst z
      rw [Function.update_self] at hb
      exact clear hy e.symm hb ha (C.rev hc)
    rw [Function.update_of_ne ez] at hb
    exact he y (mem_erase.mpr ⟨ey,hy⟩) z (mem_erase.mpr ⟨ez,hz⟩) e ha hb hc

theorem greedy (hd : DegLE R D) (h : ∀ x, (D*r+1)*k x ≤ (P x).card) :
    ∃ f : V → Finset Ω, (∀ x, f x ⊆ P x ∧ (f x).card = k x) ∧ Compatible C R f := by
  obtain ⟨f,hf,he⟩ := greedy_on C hd h univ
  exact ⟨f,fun x => hf _ (mem_univ x),
    fun x y e => he x (mem_univ _) y (mem_univ _) e⟩

end FracDenom.Selection
