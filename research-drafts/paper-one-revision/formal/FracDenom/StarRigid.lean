/-
The two families are the same full star. The local exchange
condition has no dependence on the sizes of the families.
-/
import FracDenom.StarFull

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

theorem opposite (m : Room n k) (u : Valid k X) (h : ¬Has q X) :
    ∃ Y, Valid k Y ∧ Has q Y ∧ ∀ i, Disjoint (X i) (Y i) := by
  classical
  have hh (i) : k i ≤ ((X i)ᶜ).card := by
    rw [card_compl,Fintype.card_fin,u]; have := m i; omega
  choose T ht hk using fun i => exists_subset_card_eq (hh i)
  obtain ⟨R,hr,he,hs⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_compl.mpr (show q.2 ∉ X q.1 from h)))
    (show ({q.2} : Finset _).card ≤ k q.1 by rw [card_singleton]; have := m q.1; omega) (hh q.1)
  let Y := Function.update T q.1 R
  have hy : Y q.1 = R := Function.update_self ..
  have hv (i) (hi : i ≠ q.1) : Y i = T i := Function.update_of_ne hi ..
  refine ⟨Y,fun i => ?_,by unfold Has; rw [hy]; exact hr (mem_singleton_self _),fun i => ?_⟩
  · by_cases hi : i = q.1
    · subst i; rwa [hy]
    rw [hv _ hi,hk]
  have hv' : Y i ⊆ (X i)ᶜ := by
    by_cases hi : i = q.1
    · subst i; rwa [hy]
    rw [hv _ hi]; exact ht _
  exact disjoint_left.mpr fun _ hx hy => mem_compl.mp (hv' hy) hx

theorem identify (m : Room n k) (c : Cross k F G)
    (hf : Full k F q) (hg : Full k G q) : Star k F q := by
  intro X u
  refine ⟨fun h => by_contra fun e => ?_,hf u⟩
  obtain ⟨Y,v,hy,hd⟩ := opposite m u e
  obtain ⟨r,h₁,h₂⟩ := c u v h (hg v hy)
  exact disjoint_left.mp (hd r.1) h₁ h₂

theorem rigid [Fintype I] (m : Room n k) (c : Cross k F G)
    (s : Stable k F) (t : Stable k G)
    (hf : ∃ X, Valid k X ∧ F X) (hg : ∃ Y, Valid k Y ∧ G Y) :
    ∃ q, Star k F q ∧ Star k G q := by
  obtain ⟨Y,v,g⟩ := hg
  obtain ⟨X,q,u,f,h⟩ := least m c s hf v g
  have a := fill m c s t u (q := q) ⟨f,Y,v,g,h⟩
  have b := fill m c.flip t s v (q := q) ⟨g,X,u,f,h.flip⟩
  exact ⟨q,identify m c a b,identify m c.flip b a⟩

end FracDenom.Stars
