/-
A nonnegative integer potential eventually nonincreasing along a fixed
step becomes constant along that step, uniformly over all residues.
-/
import FracDenom.RatioTest

open Finset

namespace FracDenom

lemma stabilize_step {f : ℕ → ℕ} {d B : ℕ} (hd : 0 < d)
    (hs : ∀ n ≥ B, f (d+n) ≤ f n) :
    ∃ N, ∀ n ≥ N, f (d+n) = f n := by
  classical
  have iter (n : ℕ) (hn : B ≤ n) (k : ℕ) : f (d*k+n) ≤ f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,add_right_comm,add_comm _ d]
      exact (hs _ (by omega)).trans ih
  have rep (r : Fin d) : ∃ n, B ≤ n ∧ n % d = r.val ∧
      ∀ k ≥ B, k % d = r.val → f n ≤ f k := by
    have hn : ∃ m, ∃ n ≥ B, n % d = r.val ∧ f n = m := by
      refine ⟨_,r.val+d*B,?_,?_,rfl⟩
      · have := Nat.le_mul_of_pos_left B hd; omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    obtain ⟨n,hb,hr,he⟩ := Nat.find_spec hn
    exact ⟨n,hb,hr,fun k hk he' => he.trans_le (Nat.find_min' hn ⟨k,hk,he',rfl⟩)⟩
  choose j hj hr hlo using rep
  refine ⟨univ.sup j,fun n hn => ?_⟩
  let r : Fin d := ⟨n % d,Nat.mod_lt _ hd⟩
  have he : j r ≤ n := (le_sup (f := j) (mem_univ r)).trans hn
  have hB := (hj r).trans he
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' he).mp (hr r : j r ≡ n [MOD d])
  have hl := iter (j r) (hj r) k
  rw [← hk,Nat.sub_add_cancel he] at hl
  exact le_antisymm (hs n hB) (hl.trans (hlo r _ (by omega) (by
    rw [Nat.add_mod_left])))

lemma stabilize_linear {w : ℕ → ℕ} {t : ℝ} {d m B : ℕ} (hd : 0 < d)
    (hm : (m : ℝ) = d*t)
    (hl : ∀ n : ℕ, (n : ℝ) * t ≤ w n)
    (hs : ∀ n ≥ B, w (d+n) ≤ m + w n) :
    ∃ N, ∀ n ≥ N, w (d+n) = m + w n := by
  let f (n) := d * w n - n*m
  have hb (n) : n*m ≤ d*w n := by
    have ht : (n : ℝ) * m ≤ d * (w n : ℝ) := by
      rw [hm,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hl n) (by positivity)
    exact_mod_cast ht
  have he (n) : f n + n*m = d * w n := Nat.sub_add_cancel (hb n)
  have hf (n) (hn : B ≤ n) : f (d+n) ≤ f n := by
    have h1 := he (d+n)
    rw [add_mul] at h1
    have h2 := Nat.mul_le_mul_left d (hs n hn)
    rw [mul_add] at h2
    have := he n
    omega
  obtain ⟨N,hN⟩ := stabilize_step hd hf
  refine ⟨N,fun n hn => Nat.eq_of_mul_eq_mul_left hd ?_⟩
  rw [← he (d+n),hN n hn,add_mul,mul_add,← he n]
  omega

end FracDenom
