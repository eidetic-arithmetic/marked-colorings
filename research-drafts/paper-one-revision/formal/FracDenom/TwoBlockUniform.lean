/-
When only uniform layers are needed every split has the same two weights.
-/
import FracDenom.TwoBlockRead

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

omit [Fintype Ω] in
theorem point_sum (p : Function.Injective A) (P : V → ℕ) : (∑ i, P (A i)) ≤ ∑ x, P x := by
  have k := sum_le_sum_of_subset (f:=P) (subset_univ (univ.image A))
  rwa [sum_image p.injOn] at k

theorem front_cap (p : Reduced t F l α β h P R M T) (g : Split A C) :
    Fintype.card I*value F A C ≤ Fintype.card I*α + (∑ x, P x) + M.card := by
  have u := axis_bound (grid p.array g) (fun i => tags l (some (.inl (A i)))) M
    fun i => at_left p g i fun _ ho _ => ho
  simp only [p.point,sum_add_distrib,sum_const,smul_eq_mul,card_univ] at u
  exact u.trans (Nat.add_le_add_right (Nat.add_le_add_left (point_sum g.left P) _) _)

theorem back_cap (p : Reduced t F l α β h P R M T) (g : Split A C) :
    Fintype.card I*back F A C ≤ Fintype.card I*(α+β) + (∑ x, P x) + (∑ j, R j) + M.card := by
  let U := fun j => tags l (some (.inl (C j))) ∪ tags l (some (.inr j))
  have b : Median.Grid t (fun j i => square F A C i j) :=
    ⟨fun _ _ => (grid p.array g).size _ _,fun a b => (grid p.array g).apart b a⟩
  have u := axis_bound b U M fun j => at_right p g j fun _ ho _ => ho
  have k := sum_le_sum (s:=univ) fun j => fun _ =>
    show (U j).card ≤ (tags l (some (.inl (C j)))).card + (tags l (some (.inr j))).card from
      card_union_le ..
  simp only [p.point,p.line,sum_add_distrib,sum_const,smul_eq_mul,card_univ] at k
  refine u.trans ?_
  rw [mul_add]
  have := point_sum g.right P
  omega

theorem uniform (p : Reduced t F l α β 0 P R M T) (g : Split A C) :
    value F A C = α := by
  have d := p.cover.total
  rw [mul_zero] at d
  have f := front_cap p g
  have b := back_cap p g
  have hb : back F A C ≤ α+β := by
    by_contra! l
    have e := Nat.mul_le_mul_left (Fintype.card I) (show α+β+1 ≤ back F A C by omega)
    rw [mul_add,mul_one] at e
    omega
  have u := complement p.array g
  have := p.cost
  by_contra! k
  have e := Nat.mul_le_mul_left (Fintype.card I) (show α+1 ≤ value F A C by omega)
  rw [mul_add,mul_one] at e
  omega

end FracDenom.TwoBlock
