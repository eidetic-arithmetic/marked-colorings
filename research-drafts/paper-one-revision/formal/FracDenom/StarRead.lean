/-
At a vertex, avoid a compulsory letter for every name that
also occurs at a neighbor. No consistency choices between
different vertices are needed.
-/
import FracDenom.StarRigid

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

variable {Ω : Type}

theorem dodge [Fintype Ω] (r : ∀ i, k i + Fintype.card Ω ≤ n i)
    (x : Ω → Letter n) :
    ∃ X, Valid k X ∧ ∀ o, Away (x o) X := by
  classical
  let B (i) := univ.image (fun o => x o i)
  have h (i) : k i ≤ ((B i)ᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    have hb : (B i).card ≤ Fintype.card Ω := card_image_le.trans_eq card_univ
    have := r i
    omega
  choose X hx hu using fun i => exists_subset_card_eq (h i)
  exact ⟨X,hu,fun o i he => mem_compl.mp (hx i he)
    (mem_image.mpr ⟨o,mem_univ _,rfl⟩)⟩

theorem avoid_star (m : Room n k) (s : Star k F q) :
    ∃ x, ∀ X, Valid k X → Away x X → ¬F X := by
  classical
  let a : Letter n := fun i => ⟨0,by have := m i; omega⟩
  refine ⟨Function.update a q.1 q.2,fun X u h f => h q.1 ?_⟩
  rw [Function.update_self]
  exact (s u).mp f

variable [Fintype I] [Fintype Ω] {V : Type} {H : SimpleGraph V}
    {C : V → Row n → Finset Ω}

def Uses (C : V → Row n → Finset Ω) (u : V) (o : Ω) (X : Row n) := o ∈ C u X

theorem read (m : Room n k) (r : ∀ i, k i + Fintype.card Ω ≤ n i)
    (s : ∀ u o, Stable k (Uses C u o))
    (c : ∀ ⦃u v⦄, H.Adj u v → ∀ o, Cross k (Uses C u o) (Uses C v o)) (u : V) :
    ∃ X, Valid k X ∧ ∀ ⦃v⦄, H.Adj u v → ∀ Y, Valid k Y → Disjoint (C u X) (C v Y) := by
  classical
  let P (o : Ω) := ∃ v, H.Adj u v ∧ ∃ Y, Valid k Y ∧ Uses C v o Y
  have hx (o : Ω) : ∃ x : Letter n, ∀ X, Valid k X → Away x X → P o → ¬Uses C u o X := by
    by_cases h : P o ∧ ∃ X, Valid k X ∧ Uses C u o X
    · obtain ⟨⟨v,e,hv⟩,hu⟩ := h
      obtain ⟨_,a,_⟩ := rigid m (c e o) (s u o) (s v o) hu hv
      obtain ⟨x,he⟩ := avoid_star m a
      exact ⟨x,fun X hX ha _ => he X hX ha⟩
    exact ⟨fun i => ⟨0,by have := m i; omega⟩,fun X hX _ he f => h ⟨he,X,hX,f⟩⟩
  choose x he using hx
  obtain ⟨X,hX,ha⟩ := dodge r x
  exact ⟨X,hX,fun v e Y hY => disjoint_left.mpr fun o ho hy =>
    he o X hX (ha o) ⟨v,e,Y,hY,hy⟩ ho⟩

end FracDenom.Stars
