/-
Nonzero winding forces exactly the same letter test at all sites of the short circuit.
-/
import FracDenom.ClockRows

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}
variable {R : Site h → Finset (Site m)} {r : ℕ}

def Solo (h d : ℕ) := ∃ x : Site h, x * (2*d) = 1

theorem one_solo (h : ℕ) : Solo h 1 :=
  ⟨-h,by rw [Nat.cast_one,mul_one]; linear_combination -twice h⟩

theorem two_solo (h : ℕ) : Solo h 2 := by
  refine ⟨(h:Site h)^2,?_⟩
  rw [Nat.cast_two]
  linear_combination (2*(h:Site h)-1) * twice h

theorem Solo.move (a : Solo h d) (c : Site h) (z : ℕ) (u b : Site m) :
    ∃ i, phase d c z i = 0 ∧ ∀ j, j ≠ i → roll u b d c z j = roll u b d c (z+1) j := by
  obtain ⟨x,hx⟩ := a
  refine ⟨x*(z-c),?_,?_⟩
  · unfold phase
    linear_combination (z-c)*hx
  intro j hj
  apply (roll_step _ u b).symm
  intro he
  apply hj
  unfold phase at he
  linear_combination x * he - j * hx

def Rows (R : Site h → Finset (Site m)) :=
  (∀ i, Ban (R i) (R (i+h))) ∧ ∀ L, Maps L → h ≤ (hits R L).card+1

theorem Rows.rich (a : Rows R) {L : Site h → Site m} (l : Maps L) : Rich (hits R L) := by
  refine ⟨?_,a.2 _ l⟩
  intro i hi hj
  exact a.1 i _ (sees.mp hi) _ (sees.mp hj) (l i)

noncomputable def race (R : Site h → Finset (Site m)) (u b : Site m)
    (d : ℕ) (c : Site h) (r z : ℕ) := hits R (roll u b d c (r+z))

theorem Rows.common (a : Rows R) (s : Speed h m d u) (v : Solo h d)
    (hw : wind (read ∘ race R u b d c r) (period h * period m) ≠ 0) :
    ∃ x, ∀ i y, y ∈ R i ↔ x ∈ Rings.arc m y := by
  have hv (z : ℕ) : ∃ i, AtMost i (race R u b d c r z) (race R u b d c r (z+1)) ∧
      phase d (c-(r:Site h)) z i = 0 := by
    obtain ⟨i,hi,ht⟩ := v.move c (r+z) u b
    refine ⟨i,?_,?_⟩
    · intro j hj
      rw [race,race,sees,sees,← add_assoc,ht j hj]
    unfold phase at *
    rw [Nat.cast_add] at hi
    linear_combination hi
  have hm : Motion (race R u b d c r) :=
    ⟨s.wide,fun z => a.rich (s.maps _ _ _),fun z => (hv z).imp fun _ e => e.1⟩
  have he : race R u b d c r (period h * period m) = race R u b d c r 0 := by
    rw [race,race,add_zero,funext (s.closed b c r)]
  have hs (i : Site h) : Split (R i) := by
    obtain ⟨⟨z,hz⟩,w,hw⟩ := hm.varies he hw i
    exact ⟨⟨_,sees.mp hz⟩,_,fun hv => hw (sees.mpr hv)⟩
  apply same_row s.small a.1 hs
  have ht := hm.total s.toPace (by rw [show period h - 2*d = period m by
    have := s.length; unfold period; omega]) he hw hv
  unfold race at ht
  rw [s.rows] at ht
  exact count_rows s ht

end FracDenom.OddPal
