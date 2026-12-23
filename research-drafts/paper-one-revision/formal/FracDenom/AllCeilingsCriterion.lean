/-
The two local tests suffice for the price given by any rational ceiling above two.
-/
import FracDenom.IntegerLineMinimum
import FracDenom.OrbitClassify

open Finset SimpleGraph
namespace FracDenom.AllCeilings

open Rings Swing Interpolation CeilingTests
variable {P d c r n t s h q k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}

theorem choose_line (u : Ratio P d) (v : Candidate P d t) (ht : 0 < t) :
    ∃ q h, 2*h < q ∧ 0 < h ∧ q*d < h*P ∧ h*roundUp P d t = q*t+1 := by
  have hl : 2*t < roundUp P d t := by
    rw [← not_le,rounded u.den,← mul_assoc,mul_comm d]
    exact (Nat.mul_lt_mul_of_pos_right u.room ht).not_ge
  by_cases he : roundUp P d t = 2*t+1
  · refine ⟨2*(t+1)+1,t+1,by omega,by omega,?_,by rw [he]; ring⟩
    have hp := v.1
    have hv : ¬roundUp P d (t+1) ≤ 2*(t+1)+1 := by omega
    rw [rounded u.den,not_le] at hv
    rwa [mul_comm _ d,mul_comm _ P]
  by_cases e : t = 1
  · subst t
    refine ⟨roundUp P d 1-1,1,by omega,Nat.one_pos,?_,by omega⟩
    rw [mul_comm _ d,mul_comm 1]
    exact lt_of_not_ge (mt (rounded u.den).mpr (by omega))
  obtain ⟨h,q,hh,hv,hw⟩ := Farey.invert (show 1 < t by omega) (Orbit.low_coprime u v ht)
  refine ⟨q,h,?_,hh,Orbit.low_approx u v hh hv hw,hw⟩
  have hu := Nat.mul_le_mul_left h (show 2*t+2 ≤ roundUp P d t by omega)
  rw [hw,mul_add,← mul_assoc,mul_comm h 2] at hu
  by_contra! hm
  have := Nat.mul_le_mul_right t hm
  omega

theorem local_iff (u : Ratio P d) :
    Price (bump (roundUp P d) t) ↔ 0 < t ∧ Candidate P d t := by
  constructor
  · intro h
    have hw : Low.Input (roundUp P d) d t := ⟨(minimum u).scale,h⟩
    exact ⟨hw.pos_fold,Descent.strict hw⟩
  rintro ⟨ht,v⟩
  obtain ⟨q,h,hq,hh,hv,he⟩ := choose_line u v ht
  exact ((minimum u).scale.independent t).mpr
    (IntegerLine.gap_at hq hh (Price.circle u) (fun _ => Orbit.above u hv) he)

theorem criterion (u : Ratio P d) :
    Universal (roundUp P d) E ↔ ∀ t ∈ E, 0 < t ∧ Candidate P d t := by
  rw [Low.criterion]
  refine ⟨fun h i hi => (local_iff u).mp (h.2.2 i hi),fun h =>
    ⟨three u,Price.circle u,fun i hi => (local_iff u).mpr (h i hi)⟩⟩

theorem classify (u : Ratio P d) :
    Universal (roundUp P d) E ↔ ∀ t ∈ E, Orbit.Eligible P d t := by
  rw [criterion u]
  simp_rw [Orbit.eligible_iff u]

theorem exact_subsets (u : Ratio P d) :
    (∀ S ⊆ E, Price (Low.subsetPrice (roundUp P d) S)) ↔ ∀ t ∈ E, Orbit.Eligible P d t := by
  rw [← classify u,Low.all_subsets,and_iff_right (three u)]

theorem marked_tests {I J : Type} [Fintype I] [Fintype J] (u : Ratio P d)
    (he : ∀ t ∈ E, Orbit.Eligible P d t) (R : Policy (roundUp P d) I J) :
    Realizes (roundUp P d) E R ↔ Coherent E R :=
  (classify u).mpr he _ _ R

end FracDenom.AllCeilings
