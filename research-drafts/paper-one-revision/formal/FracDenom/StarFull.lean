/-
All rows containing the distinguished tag occur. Minimize
distance to the prescribed row without changing the tag.
-/
import FracDenom.StarStep

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

variable [Fintype I]

theorem fill (m : Room n k) (c : Cross k F G)
    (s : Stable k F) (t : Stable k G) (u : Valid k X) (r : Reach k F G q X) :
    Full k F q := by
  classical
  intro U hU hq
  let dist (Y : Row n) := ∑ i, (Y i \ U i).card
  let P (d : ℕ) := ∃ Y, Valid k Y ∧ Reach k F G q Y ∧ dist Y = d
  have hp : ∃ d, P d := ⟨_,X,u,r,rfl⟩
  obtain ⟨Y,v,hy,he⟩ := Nat.find_spec hp
  by_cases hh : ∀ i, Y i = U i
  · exact funext hh ▸ hy.1
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  obtain ⟨x,y,T,w,hT,hl,hm,_⟩ := Palettes.closer ((v i).trans (hU i).symm) hi
  let Z := Function.update Y i T
  have hz : Z i = T := Function.update_self ..
  have hu (j) (h : j ≠ i) : Z j = Y j := Function.update_of_ne h ..
  have z : Valid k Z := by
    intro j
    by_cases h : j = i
    · subst j; rw [hz,hT,v]
    rw [hu j h,v]
  have l : Little Y Z := by
    intro j
    by_cases h : j = i
    · subst j; rw [hz]; exact Or.inr ⟨_,_,w⟩
    exact Or.inl (hu j h).symm
  have hY : Has q Y := by obtain ⟨_,_,_,h⟩ := hy.2; exact h.1
  have hZ : Has q Z := by
    unfold Has at *
    by_cases h : q.1 = i
    · subst i; rw [hz]; exact hm (mem_inter.mpr ⟨hY,hq⟩)
    rw [hu _ h]; exact hY
  have hd : dist Z < dist Y := by
    apply sum_lt_sum _ ⟨i,mem_univ _,by rw [hz]; exact hl⟩
    intro j _
    by_cases h : j = i
    · subst j; rw [hz]; exact hl.le
    rw [hu j h]
  exact (Nat.find_min hp (hd.trans_eq he) ⟨Z,z,hy.step m c s t v l hZ,rfl⟩).elim

end FracDenom.Stars
