/-
A repeated triangle gives its smaller weight to the side holding at least two corners.
-/
import FracDenom.TwoBlockUniform
import FracDenom.TwoBlockFlags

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
variable (p : Reduced t F l α β 1 P R M T) (g : Split A C)
variable (q : One P R M T) (z₀ : zeros P = {a,b,d})
include p g q

theorem one_floor : α ≤ value F A C := by
  obtain ⟨j,w⟩ := p.cover.zr
  by_cases k : C j ∈ zeros P
  · have y := lower (N:=M) p g j (fun _ ho _ => ho)
    rw [mem_zeros.mp k,w,q.single] at y
    omega
  have y := lower (N:=∅) p g j (by
    rintro o ho ⟨i,_,_,h,_⟩
    rw [q.triangle o ho j] at h
    exact (k ((mem_powersetCard.mp h).1 (by simp))).elim)
  have := q.small (C j)
  rw [card_empty,w] at y
  omega

include z₀ in
theorem one_low (h : Two A a b d) : value F A C ≤ α := by
  obtain ⟨i,l⟩ := h.some
  have w := upper (N:=∅) p g i (by
    rintro o ho ⟨j,k,n,u,v⟩
    rw [q.triangle o ho j,z₀] at u
    rw [q.triangle o ho k,z₀] at v
    exact ((g.two a b d).mp (two_of g.right n ((mem_powersetCard.mp u).1 (by simp))
      ((mem_powersetCard.mp v).1 (by simp))) h).elim)
  rw [← z₀] at l
  simpa [mem_zeros.mp l] using w

include z₀ in
theorem one_high (h : ¬Two A a b d) : value F A C = α+1 := by
  obtain ⟨j,l⟩ := ((g.two a b d).mpr h).some
  have w := lower (N:=∅) p g j (by
    rintro o ho ⟨i,k,n,u,v⟩
    rw [q.triangle o ho j,z₀] at u v
    exact (h (two_of g.left n ((mem_powersetCard.mp u).1 (by simp))
      ((mem_powersetCard.mp v).1 (by simp)))).elim)
  rw [← z₀] at l
  rw [mem_zeros.mp l,q.none,card_empty] at w
  obtain ⟨i,k⟩ := missing p.array.size g.left q.three.le ⟨C j,l,g.symm.out (has_apply C j)⟩
  have y := upper (N:=∅) p g i (by
    rintro o ho ⟨j,_,_,u,_⟩
    rw [q.triangle o ho j] at u
    exact (k ((mem_powersetCard.mp u).1 (by simp))).elim)
  have := q.small (A i)
  rw [card_empty] at y
  omega

include z₀ in
theorem one : value F A C = α + if Two A a b d then 0 else 1 := by
  split
  next h =>
    rw [add_zero]
    exact le_antisymm (one_low p g q z₀ h) (one_floor p g q)
  next h => exact one_high p g q z₀ h

end FracDenom.TwoBlock
