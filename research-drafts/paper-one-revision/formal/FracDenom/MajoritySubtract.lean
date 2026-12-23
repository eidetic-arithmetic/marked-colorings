/-
Remove complete star collections in each direction.
-/
import FracDenom.MajorityOriginal

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}

structure Minimum (U : I → ℕ) (b : ℕ) : Prop where
  low : ∀ i, b ≤ U i
  eq : ∃ i, U i = b

def rem (U : I → ℕ) (b : ℕ) (i : I) := U i - b

theorem minimum (hs : 3 ≤ Fintype.card I) (P : I → ℕ) : ∃ b, Minimum P b := by
  have hp : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,-,hi⟩ := exists_min_image univ P univ_nonempty
  exact ⟨P i,fun j => hi j (mem_univ j),i,rfl⟩

omit [Fintype I] in
theorem Minimum.zero (p : Minimum P b) : ∃ x, rem P b x = 0 := by
  obtain ⟨i,hi⟩ := p.eq
  exact ⟨i,by simp [rem,hi]⟩

theorem Minimum.sum (p : Minimum P b) :
    mass P = Fintype.card I*b + mass (rem P b) := by
  have he := sum_congr (s₂ := univ) rfl (f := P)
    (g := fun i => b+rem P b i)
    (fun i _ => (Nat.add_sub_of_le (p.low i)).symm)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ] at he
  exact he

structure Trim (t : ℕ) (m : Marking W) (b d e : ℕ) : Prop where
  first : Minimum m.pa b
  second : Minimum m.rot.pa d
  third : Minimum m.rot.rot.pa e
  bound : b + d + e ≤ t

theorem Trim.rot (s : Trim t m b d e) : Trim t m.rot d e b :=
  ⟨s.second,s.third,s.first,by have := s.bound; omega⟩

theorem Cube.trim (p : Cube t W) (m : Marking W) : ∃ b d e, Trim t m b d e := by
  obtain ⟨b,hb⟩ := minimum p.size m.pa
  obtain ⟨d,hd⟩ := minimum p.size m.rot.pa
  obtain ⟨e,he⟩ := minimum p.size m.rot.rot.pa
  refine ⟨b,d,e,hb,hd,he,?_⟩
  have ht : mass m.pa + mass m.rot.pa + mass m.rot.rot.pa + m.M.card = Fintype.card Ω :=
    m.total
  rw [hb.sum,hd.sum,he.sum] at ht
  by_contra! hh
  have hh' := Nat.mul_le_mul_left (Fintype.card I) (show t+1 ≤ b+d+e from hh)
  simp only [mul_add,mul_one] at hh'
  have := p.names
  omega

end FracDenom.Majority
