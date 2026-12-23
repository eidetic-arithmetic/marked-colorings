/-
If the complete star collections have weight t, the three weights do not depend on the matchings.
-/
import FracDenom.MajorityRead

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}
variable {σ : Equiv.Perm I} {D : Finset Ω} {u v w : I}

omit [Fintype Ω] in
theorem twin {i j : I} (p : freeFamily M F)
    (ha : a ∈ M) (h : i ≠ j) (hi : F a i (σ i) x) (hj : F a j (σ j) x) :
    a ∈ extra M F σ x := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,?_⟩,i,hi⟩
  intro hu
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hu
  have hg := stock_mem.mp hv
  have e₁ := (p _ ha).cross hg.2 hi
  have e₂ := (p _ ha).cross hg.2 hj
  exact h ((e₁.elim id (fun e => σ.injective e)).symm.trans
    (e₂.elim id (fun e => σ.injective e)))

theorem zero_index (hu : mass P < Fintype.card I) : ∃ i, P i = 0 := by
  by_contra! he
  have h (i) : 1 ≤ P i := Nat.one_le_iff_ne_zero.mpr (he i)
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,smul_eq_mul,mul_one] at hh
  exact hu.not_ge hh

theorem Trim.exact_weight (p : Cube t W) (s : Trim t m b d e)
    (he : b+d+e=t) (σ : Equiv.Perm I) : weight W σ = b := by
  have hc := (s.remainder p (show b+d+e+0=t by omega)).rot
  have ht := (hc.tracks σ).total
  rw [mul_zero] at ht
  have tag {U V : I → ℕ} (h : mass U + mass V + 2 ≤ 0 + Fintype.card I) :
      (∃ i, U i = 0) ∧ (∃ j, V j = 0) :=
    ⟨zero_index (by omega),zero_index (by omega)⟩
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := tag ht
  rw [Pi.add_apply] at hj
  simp only [tally,rem] at hi hj
  apply p.read (x := j) (y := i) (d := d+e) (by omega)
  · refine (row_bound (y := i) (z := σ i) (D := stock m.M (spin (trace W)) i (σ i))
      m (fun a ha k l h hg hf => stock_mem.mpr ⟨ha,k,l,h,hg,hf⟩)).trans ?_
    omega
  refine (column_bound (x := j) (D := extra m.M (spin (trace W)) σ j) m σ
    (fun _ ha _ _ h hg hf => twin hc.free ha h hg hf)).trans ?_
  omega

end FracDenom.Majority
