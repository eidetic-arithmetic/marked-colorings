/-
Unmarked prices and the exact change on joining the two terminals.
-/
import FracDenom.AmplifierNamed
import FracDenom.HalfValue

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
open PlanarEmbed Theta
variable {w D : ℕ}
open Rings (roundUp rounded)
variable {s d z m : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem round_shift (hq : 0 < q) (s m : ℕ) :
    3*s + roundUp 1 q s ≤ m ↔ (3*q+1)*s ≤ q*m := by
  by_cases h : 3*s ≤ m
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_le_add_iff_left,rounded hq,one_mul,
      show (3*q+1)*s = q*(3*s)+s by ring,mul_add q,Nat.add_le_add_iff_left]
  have he := Nat.mul_lt_mul_of_pos_left (not_le.mp h) hq
  rw [show (3*q+1)*s = q*(3*s)+s by ring]
  omega

theorem Rows.opened (h : Rows G a b q) (ht : ∃ v, TriangleAt G v)
    (s m : ℕ) : HasFold G s m ↔ 3*s ≤ m := by
  constructor
  · classical
    rintro ⟨Ω,i,rfl,⟨f⟩⟩
    exact triangle_price ht f
  intro e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨Ω,i,j,f,l,-⟩ := (h.count (s := s) (d := d) (le_refl _)).mpr (by simp)
  exact ⟨Ω,i,l,⟨f⟩⟩

variable [Fintype V] [DecidableEq V]

theorem Rows.joined (h : Rows G a b q) (ht : ∃ v, TriangleAt G v)
    (hq : 0 < q) (e : a ≠ b) (s m : ℕ) :
    HasFold (G ⊔ edge a b) s m ↔ (3*q+1)*s ≤ q*m := by
  rw [← pairCount.join_iff e,h.price ht hq,and_iff_right (Nat.zero_le _),Nat.sub_zero,
    round_shift hq]

theorem Rows.values (h : Rows G a b q) (ht : ∃ v, TriangleAt G v)
    (hq : 0 < q) (e : a ≠ b) :
    fracChromaticNumber G = 3 ∧ fracChromaticNumber (G ⊔ edge a b) = 3+1/(q : ℝ) ∧
      ∀ s, foldPrice G s = 3*s ∧ foldPrice (G ⊔ edge a b) s = 3*s+roundUp 1 q s := by
  have hu (s m) : HasFold G s m ↔ 3*s ≤ 1*m := by rw [one_mul,h.opened ht]
  have u := Halves.fractional (by decide) hu
  have v := Halves.fractional hq (h.joined ht hq e)
  norm_num at u v
  have hq' : (q:ℝ) ≠ 0 := by positivity
  refine ⟨u,by rw [v]; field_simp,fun s => ?_⟩
  have hp (m) : HasFold (G ⊔ edge a b) s m ↔ 3*s+roundUp 1 q s ≤ m :=
    (h.joined ht hq e s m).trans (round_shift hq s m).symm
  exact ⟨LeastFold.eq ⟨(h.opened ht s _).mpr le_rfl,fun m => (h.opened ht s m).mp⟩,
    LeastFold.eq ⟨(hp _).mpr le_rfl,fun m => (hp m).mp⟩⟩

end FracDenom.Amplifier
