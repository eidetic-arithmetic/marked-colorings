/-
The complementary lines of the exceptional triple.
-/
import FracDenom.TwoBlockTwins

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

theorem triple_floor : α ≤ value F A C := by
  have h : R r = 0 := by simp [q.row]
  by_cases k : C r ∈ zeros P
  · have l := lower (N:=M) p g r (fun _ ho _ => ho)
    rw [q.names,card_pair q.ne,mem_zeros.mp k,h] at l
    omega
  have l := lower (N:={o₁}) p g r (by
    intro o ho w
    rw [q.names,mem_insert,mem_singleton] at ho
    rcases ho with e|e
    · exact mem_singleton.mpr e
    subst o
    rw [q.zero] at k
    rcases tip_vary g.left q.ab q.tip w with y|⟨_,⟨y,_⟩|⟨y,_⟩⟩ <;>
      exact (k (by simp [y])).elim)
  have := q.small (C r)
  rw [h,card_singleton] at l
  omega

theorem triple_raise_at (h : ¬Test A C a b d r) (y : Has C a) :
    α+1 ≤ value F A C := by
  obtain ⟨j,k⟩ := y
  let N : Finset Ω := if j = r then {o₁} else ∅
  have l := lower (N:=N) p g j (by
    intro o ho w
    rw [q.names,mem_insert,mem_singleton] at ho
    rcases ho with e|e
    · subst o
      have d := pair_vary g.left q.ball w
      simp [N,d]
    subst o
    rw [k] at w
    rcases tip_vary g.left q.ab q.tip w with t|⟨w,⟨_,u⟩|⟨t,_⟩⟩
    · exact (q.ad t).elim
    · exact (h (.inr (.inr ⟨u,w ▸ k⟩))).elim
    exact (q.ab t).elim)
  have v : P (C j) = 0 := mem_zeros.mp (by simp [q.zero,k])
  have z : R j + N.card = 1 := by by_cases m : j = r <;> simp [q.row,m,N]
  omega

theorem triple_raise (h : ¬Test A C a b d r) :
    α+1 ≤ value F A C := by
  by_cases k : Has A a
  · have n : ¬Has A b := fun y => h (.inl ⟨k,y⟩)
    exact triple_raise_at p g q.swap (mt test_swap.mp h) (g.other n)
  exact triple_raise_at p g q h (g.other k)

end FracDenom.TwoBlock
