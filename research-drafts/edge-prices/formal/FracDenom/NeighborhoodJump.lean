/-
The fractional cost of a nonedge and the exact test for an increase of one.
-/
import FracDenom.NeighborhoodAvoid

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}

variable [Fintype V] [DecidableEq V] {p q k a : ℝ}


omit [Fintype V] [DecidableEq V] in
theorem comparisons (hp : 2 ≤ p) (hk : 0 ≤ k) (ha : 0 ≤ a) (hu : a ≤ 1)
    (v : k ≤ p-2+a) (w : 2*(p-1)*(q-p) ≤ a*(p+k-a)) :
    k ≤ p-1 ∧ q-p ≤ a ∧ (0 < a → k < p-2+a → q-p < a) ∧
      2*(p-1)*(q-p) ≤ p-1+k := by
  have l : 0 < 2*(p-1) := by linarith
  refine ⟨by linarith,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ l
    linarith [mul_le_mul_of_nonneg_left v ha]
  · intro z y
    apply lt_of_mul_lt_mul_left _ l.le
    linarith [mul_lt_mul_of_pos_left y z]
  linarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ p+k-a-1 by linarith)]

theorem estimate (ne : x ≠ y) (gp : fracChromaticNumber G = p) (hp : 2 ≤ p) :
    fracChromaticNumber (core G x y) ≤ p-1 ∧
    2*(p-1)*(fracChromaticNumber (G ⊔ edge x y)-p) ≤ p-1+fracChromaticNumber (core G x y) := by
  obtain ⟨s,hs,⟨n,⟨Ω,i,rfl,⟨f⟩⟩,e⟩,_⟩ := small_tight_fold G
  rw [gp] at e
  let z := f.joint x y
  have c : pairCount G x y s (Fintype.card Ω) z := ⟨Ω,i,inferInstance,f,rfl,fun _ => rfl⟩
  have hr : (0:ℝ) < s := by exact_mod_cast hs
  have l : 2*s ≤ Fintype.card Ω := by
    have b := mul_le_mul_of_nonneg_right hp hr.le
    rw [← e] at b
    exact_mod_cast b
  let a := (z:ℝ)/s
  have u : (z:ℝ) = a*s := (div_mul_cancel₀ _ hr.ne').symm
  have h : a ≤ 1 := by
    rw [show a = (z:ℝ)/s from rfl,div_le_iff₀ hr,one_mul]
    exact_mod_cast small_count c
  have hk : 0 ≤ fracChromaticNumber (core G x y) := by
    obtain ⟨j,t⟩ := exists_optimal (core G x y)
    exact t ▸ j.weight_nonneg
  have v := comparisons hp hk (show 0 ≤ a by unfold a; positivity) h (room_rate c hs e u)
    (from_overlap ne c hs l e u)
  exact ⟨v.1,v.2.2.2⟩

theorem jump_bound (ne : x ≠ y) (gp : fracChromaticNumber G = p) (hp : 2 ≤ p) :
    fracChromaticNumber (G ⊔ edge x y)-p ≤
      1/2+fracChromaticNumber (core G x y)/(2*(p-1)) := by
  have l : 0 < 2*(p-1) := by linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ l]
  linarith [(estimate ne gp hp).2]

theorem unit_iff (ne : x ≠ y) (gp : fracChromaticNumber G = p) (hp : 2 ≤ p) :
    fracChromaticNumber (G ⊔ edge x y) = p+1 ↔ fracChromaticNumber (core G x y) = p-1 := by
  obtain ⟨l,h⟩ := estimate ne gp hp
  constructor
  · intro e
    rw [e] at h
    linarith
  intro e
  apply le_antisymm
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(p-1) by linarith)
    linarith
  linarith [floor_joined (G := G) ne]

end FracDenom.Neighborhood
