/-
Both members of the special pair must lie in a block for it to take the low value.
-/
import FracDenom.TwoBlockLines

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
variable (q : Twins P R M T a b f)
include p g q

theorem twins_min (j : I) : α + 1 ≤ value F A C + P (C j) := by
  have k := lower (N:=group M f j) p g j (by
    intro o ho w
    exact mem_filter.mpr ⟨ho,(pair_vary g.left (q.balls o ho) w).symm⟩)
  have := q.assign j
  omega

theorem twins_low (u : Both A a b) : value F A C = α := by
  obtain ⟨i,w⟩ := u.1
  have l := upper (N:=∅) p g i (by
    intro o ho y
    rcases pair_along q.ne (q.balls o ho) y with ⟨_,k⟩|⟨_,k⟩
    · exact (g.out u.2 k).elim
    exact (g.out u.1 k).elim)
  have z : P (A i) = 0 := mem_zeros.mp (by simp [q.zero,w])
  rw [z,card_empty] at l
  have := twins_min p g q i
  have := q.small (C i)
  omega

theorem twins_high (u : ¬Both A a b) : value F A C = α+1 := by
  have y : ∃ j, C j ∈ zeros P := by
    by_cases h : Has A a
    · obtain ⟨j,k⟩ := g.other (show ¬Has A b from fun w => u ⟨h,w⟩)
      exact ⟨j,by simp [q.zero,k]⟩
    obtain ⟨j,k⟩ := g.other h
    exact ⟨j,by simp [q.zero,k]⟩
  obtain ⟨j,hj⟩ := y
  have v := twins_min p g q j
  rw [mem_zeros.mp hj] at v
  have z : (zeros P).card ≤ 3 := by rw [q.zero,card_pair q.ne]; decide
  obtain ⟨i,w⟩ := missing p.array.size g.left z ⟨C j,hj,g.symm.out (has_apply C j)⟩
  have l := upper (N:=∅) p g i (by
    intro o ho y
    rw [q.zero] at w
    rcases pair_along q.ne (q.balls o ho) y with ⟨k,_⟩|⟨k,_⟩ <;> exact (w (by simp [k])).elim)
  have := q.small (A i)
  rw [card_empty] at l
  omega

theorem twins : value F A C = α + if Both A a b then 0 else 1 := by
  split
  next h => simpa using twins_low p g q h
  next h => exact twins_high p g q h

end FracDenom.TwoBlock
