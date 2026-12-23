/-
The residuals of active loose tests inject into the shorter
of two intervals. This applies even with no marks.
-/
import FracDenom.CeilingResidual

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

theorem characterize (hk : 0 < k) :
    Candidate p k t ↔ residual p k t + 2*k < p ∧
      ∀ i, 0 < i → i < t → residual p k t < residual p k i := by
  rw [Candidate,next_iff hk]
  refine and_congr_right fun _ => ⟨fun g i hi hl => ?_,fun g i j hi hj e => ?_⟩
  · have hx := Nat.add_sub_of_le hl.le
    exact (split_iff hk hx).mp (g i (t-i) hi (by omega) hx)
  exact (split_iff hk e).mpr (g i hi (by omega))

theorem Candidate.small (d : Ratio p k) (a : Candidate p k t) : t ≤ k := by
  by_contra! ht
  have h := ((characterize d.den).mp a).2 _ d.den ht
  have hz : roundUp p k k = p := by simpa using rounded_mul d.den p 1
  simp [residual,hz,mul_comm k p] at h

theorem Candidate.bound (d : Ratio p k) (hp : p < 3*k)
    (a : Candidate p k t) (ht : 0 < t) :
    residual p k t ≤ min (3*k-p) (p-2*k-1) := by
  obtain ⟨h₁,h₂⟩ := (characterize d.den).mp a
  have hh : residual p k t ≤ residual p k 1 :=
    if h : 1 = t then h ▸ le_rfl else (h₂ 1 (by decide) (by omega)).le
  have hu : roundUp p k 1 ≤ 3 := (rounded d.den).mpr (by rw [mul_one]; omega)
  have he := Nat.mul_le_mul_left k hu
  have hl := remainder d.den p 1
  rw [mul_one] at hl
  omega

theorem count (d : Ratio p k) (hp : p < 3*k)
    (a : ∀ t ∈ E, Candidate p k t) (loose : ∀ t ∈ E, ¬k ∣ t) :
    E.card ≤ min (3*k-p) (p-2*k-1) ∧ 2*E.card < k := by
  have ht (i) (hi : i ∈ E) : 0 < i ∧ i < k := by
    have hu := (a i hi).small d
    have hl := loose i hi
    exact ⟨Nat.pos_of_ne_zero (fun e => hl (by simp [e])),
      lt_of_le_of_ne hu (fun e => hl (by rw [e]))⟩
  have h : E.card ≤ (Icc 1 (min (3*k-p) (p-2*k-1))).card := by
    apply card_le_card_of_injOn (residual p k)
    · exact fun t he => mem_Icc.mpr
        ⟨positive d (ht t he).1 (ht t he).2,(a t he).bound d hp (ht t he).1⟩
    intro i hi j hj e
    rcases lt_trichotomy i j with hu|hu|hu
    · exact False.elim ((((characterize d.den).mp (a _ hj)).2 _ (ht i hi).1 hu).ne e.symm)
    · exact hu
    exact False.elim ((((characterize d.den).mp (a _ hi)).2 _ (ht j hj).1 hu).ne e)
  rw [Nat.card_Icc] at h
  have := d.room
  omega

theorem upper (d : Ratio p k) (hp : p < 3*k) (u : Universal (roundUp p k) E)
    (loose : ∀ t ∈ E, ¬k ∣ t) :
    E.card ≤ min (3*k-p) (p-2*k-1) ∧ 2*E.card < k :=
  count d hp (fun _ => necessary d u) loose

end FracDenom.CeilingTests
