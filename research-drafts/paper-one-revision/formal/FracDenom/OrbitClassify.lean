/-
Exact classification of independent marked tests for all rational ceilings strictly between two and three.
-/
import FracDenom.OrbitApproach
import FracDenom.CeilingValues

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings Swing Interpolation
variable {q h n t m s a r k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}
open CeilingTests
variable {P d i j : ℕ}


theorem local_iff (u : Ratio P d) (up : P < 3*d) :
    Price (bump (roundUp P d) t) ↔ 0 < t ∧ Candidate P d t := by
  refine ⟨fun h => ?_,fun h => raise_candidate u up h.2 h.1⟩
  have hw : Low.Input (roundUp P d) d t := ⟨(minimum u).scale,h⟩
  exact ⟨hw.pos_fold,Descent.strict hw⟩

theorem criterion (u : Ratio P d) (up : P < 3*d) :
    Universal (roundUp P d) E ↔ ∀ t ∈ E, 0 < t ∧ Candidate P d t := by
  rw [Low.criterion]
  refine ⟨fun h i hi => (local_iff u up).mp (h.2.2 i hi),fun h =>
    ⟨three u,Price.circle u,fun i hi => (local_iff u up).mpr (h i hi)⟩⟩

def Eligible (P d t : ℕ) :=
  0 < t ∧ t ≤ d ∧ residual P d t + 2*d < P ∧
    ∀ i, 0 < i → i < t → residual P d t < residual P d i

theorem eligible_iff (u : Ratio P d) : Eligible P d t ↔ 0 < t ∧ Candidate P d t := by
  refine ⟨fun h => ⟨h.1,(characterize u.den).mpr h.2.2⟩,fun h =>
    ⟨h.1,h.2.small u,(characterize u.den).mp h.2⟩⟩

theorem classify (u : Ratio P d) (up : P < 3*d) :
    Universal (roundUp P d) E ↔ ∀ t ∈ E, Eligible P d t := by
  rw [criterion u up]
  simp_rw [eligible_iff u]

theorem exact_subsets (u : Ratio P d) (up : P < 3*d) :
    (∀ S ⊆ E, Price (Low.subsetPrice (roundUp P d) S)) ↔ ∀ t ∈ E, Eligible P d t := by
  rw [← classify u up,Low.all_subsets,and_iff_right (three u)]

theorem marked_tests {I J : Type} [Fintype I] [Fintype J] (u : Ratio P d) (up : P < 3*d)
    (he : ∀ t ∈ E, Eligible P d t) (R : Policy (roundUp P d) I J) :
    Realizes (roundUp P d) E R ↔ Coherent E R :=
  (classify u up).mpr he _ _ R

theorem last_eligible (u : Ratio P d) : Eligible P d d := by
  have hz : roundUp P d d = P := by simpa using rounded_mul u.den P 1
  have he : residual P d d = 0 := by simp [CeilingTests.residual,hz,mul_comm d P]
  refine ⟨u.den,le_rfl,by rw [he,zero_add]; exact u.room,fun i hi hl => ?_⟩
  rw [he]
  exact CeilingTests.positive u hi hl

end FracDenom.Orbit
