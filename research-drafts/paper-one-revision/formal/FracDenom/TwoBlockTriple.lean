/-
The exceptional triple is detected by the row of the isolated special letter.
-/
import FracDenom.TwoBlockTripleBase

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}
open Majority Witness
variable {Ω : Type} [Fintype I] [Fintype V] [Fintype Ω]
variable {F : I → Finset V → Finset Ω} {G : I → I → Finset Ω}
variable {t α β h : ℕ} {l : Ω → Option (V ⊕ I)} {P : V → ℕ} {R : I → ℕ}
variable {M N : Finset Ω} {T : Ω → I → Finset (Finset V)} {o o₁ o₂ : Ω} {f : Ω → I}
variable (p : Reduced t F l α β 2 P R M T) (g : Split A C)
variable (q : Triple P R M T a b d r o₁ o₂)
include p g q

omit p g q [Fintype I] [Fintype V] [Fintype Ω] in
theorem off_row {U : I → Finset (Finset V)} (k : Ball U a b r) (h : Along U C a) :
    ∃ j, j ≠ r ∧ C j = b := by
  obtain ⟨i,j,n,u,v⟩ := h
  by_cases d : i = r
  · subst i
    exact ⟨j,n.symm,same_end.mp ((k v).2 n.symm)⟩
  exact ⟨i,d,same_end.mp ((k u).2 d)⟩

theorem triple_drop_at (u : Has A a) (w : Has A b ∨ (Has A d ∧ C r = b)) :
    value F A C ≤ α := by
  obtain ⟨i,l⟩ := u
  have z : P (A i) = 0 := mem_zeros.mp (by simp [q.zero,l])
  have h := upper (N:=∅) p g i (by
    intro o ho b'
    rw [l] at b'
    rw [q.names,mem_insert,mem_singleton] at ho
    rcases ho with e|e
    · subst o
      obtain ⟨j,n,k⟩ := off_row q.ball b'
      rcases w with y|⟨_,y⟩
      · exact (g.out y ⟨j,k⟩).elim
      exact (n (g.right (k.trans y.symm))).elim
    subst o
    rcases tip_along g.right q.ab q.tip b' with x|⟨⟨_,y⟩|⟨x,_⟩,k⟩
    · exact (q.ad x).elim
    · rcases w with m|⟨m,_⟩
      · exact (g.out m ⟨r,y⟩).elim
      exact (g.out m k).elim
    exact (q.ab x).elim)
  simpa [z] using h

theorem triple_drop (u : Test A C a b d r) : value F A C ≤ α := by
  rcases u with ⟨v,w⟩|⟨⟨v,w⟩,k⟩|⟨⟨v,w⟩,k⟩
  · exact triple_drop_at p g q v (.inl w)
  · exact triple_drop_at p g q v (.inr ⟨w,k⟩)
  exact triple_drop_at p g q.swap v (.inr ⟨w,k⟩)

theorem triple_high (h : ¬Test A C a b d r) : value F A C ≤ α+1 := by
  have z : ∃ x ∈ zeros P, ¬Has A x := by
    by_contra! k
    exact h (.inl ⟨k a (by simp [q.zero]),k b (by simp [q.zero])⟩)
  obtain ⟨i,u⟩ := missing p.array.size g.left q.size.le z
  have v := upper (N:=∅) p g i (by
    intro o ho y
    rw [q.zero] at u
    rw [q.names,mem_insert,mem_singleton] at ho
    rcases ho with e|e
    · subst o
      rcases pair_along q.ab q.ball y with ⟨x,_⟩|⟨x,_⟩ <;> exact (u (by simp [x])).elim
    subst o
    rcases tip_along g.right q.ab q.tip y with x|⟨⟨x,_⟩|⟨x,_⟩,_⟩ <;> exact (u (by simp [x])).elim)
  rw [card_empty] at v
  have := q.small (A i)
  omega

theorem triple : value F A C = α + if Test A C a b d r then 0 else 1 := by
  split
  next h =>
    rw [add_zero]
    exact le_antisymm (triple_drop p g q h) (triple_floor p g q)
  next h => exact le_antisymm (triple_high p g q h) (triple_raise p g q h)

end FracDenom.TwoBlock
