/-
Find two departures hitting prescribed distinct common letters,
or one departure hitting a common letter and avoiding a move.
-/
import FracDenom.StarBasic

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

theorem other (m : Room n k) (u : Valid k X) (x : Letter n) :
    ∃ a, In a X ∧ Sep a x := by
  have h (i : I) : ∃ z, z ∈ X i ∧ z ≠ x i := by
    obtain ⟨z,hz,he⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x i} : Finset _).card < (X i).card by rw [card_singleton,u]; exact (m i).1)
    exact ⟨z,hz,by simpa using he⟩
  choose a ha he using h
  exact ⟨a,ha,he⟩

theorem hit (m : Room n k) (u : Valid k X)
    (h : Has q X) (hn : q.2 ≠ x q.1) : ∃ a, In a X ∧ a q.1 = q.2 ∧ Sep a x := by
  classical
  obtain ⟨b,hb,he⟩ := other m u x
  refine ⟨Function.update b q.1 q.2,?_,Function.update_self ..,?_⟩
  · intro j
    by_cases hj : j = q.1
    · subst j; rw [Function.update_self]; exact h
    rw [Function.update_of_ne hj]; exact hb _
  intro j
  by_cases hj : j = q.1
  · subst j; rwa [Function.update_self]
  rw [Function.update_of_ne hj]; exact he _

theorem pair (m : Room n k) (u : Valid k X) (h : Has q X) (g : Has r X)
    (hn : q ≠ r) : ∃ a b, In a X ∧ In b X ∧ a q.1 = q.2 ∧ b r.1 = r.2 ∧ Sep a b := by
  classical
  choose z _ using fun i => card_pos.mp (show 0 < (X i).card by rw [u]; have := (m i).1; omega)
  obtain ⟨w,_,he⟩ := other m u z
  let y := if q.2 = z q.1 then w else z
  have hy : q.2 ≠ y q.1 := by
    unfold y
    split
    · rename_i e; rw [e]; exact (he _).symm
    assumption
  let x := Function.update y r.1 r.2
  obtain ⟨a,ha,hu,hw⟩ := hit m u h (x := x) (by
    obtain ⟨i,r⟩ := r
    obtain ⟨j,q⟩ := q
    dsimp [x]
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact fun e => hn (by rw [e])
    rw [Function.update_of_ne hj]
    exact hy)
  obtain ⟨b,hb,hv,hs⟩ := hit m u g (x := a) (by
    have eq : x r.1 = r.2 := Function.update_self ..
    rw [← eq]
    exact (hw _).symm)
  exact ⟨a,b,ha,hb,hu,hv,hs.flip⟩

end FracDenom.Stars
