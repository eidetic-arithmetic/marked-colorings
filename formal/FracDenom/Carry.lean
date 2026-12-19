/-
Copyright (c) 2026. Formalization of "Superexponential Denominators of
Fractional Chromatic Numbers" (Gray research program, November 2026).

The carry chain: a linear equation with large integer coefficients is equivalent to
a chain of equations with coefficients in `{-1, 0, 1}` and bounded carries,

  `∑ j < L, 2^j S_j = 0  ↔  ∃ C, C 0 = 0 ∧ C L = 0 ∧ ∀ j < L, C j + S j = 2 C (j+1)`.

Soundness holds in any commutative ring (it telescopes), so it serves the real direction
of the count programs. Completeness is over `ℤ`, with every carry bounded by any bound on
the `S j`, which is what lets each carry be split into boundedly many pieces in `[0, s]`.
-/
import FracDenom.Prelude

open Finset

namespace FracDenom.Carry

/-! ### Telescoping -/

/-- Partial sums of a carry chain telescope: `∑ j < n, 2^j S_j = 2^n C_n - C_0`. -/
lemma partial_sum {K : Type*} [CommRing K] (S C : ℕ → K) (L : ℕ)
    (hc : ∀ j < L, C j + S j = 2 * C (j + 1)) :
    ∀ n ≤ L, ∑ j ∈ range n, 2 ^ j * S j = 2 ^ n * C n - C 0 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [sum_range_succ, ih (by omega)]
    have h := hc n (by omega)
    have : S n = 2 * C (n + 1) - C n := by rw [← h]; ring
    rw [this, pow_succ]; ring

/-- **Soundness** of the carry chain, in any commutative ring. -/
theorem sound {K : Type*} [CommRing K] (S C : ℕ → K) (L : ℕ) (h0 : C 0 = 0) (hL : C L = 0)
    (hc : ∀ j < L, C j + S j = 2 * C (j + 1)) :
    ∑ j ∈ range L, 2 ^ j * S j = 0 := by
  rw [partial_sum S C L hc L le_rfl, h0, hL]; ring

/-- Carries started at zero stay within any bound on the digit sums. Only the recurrence and
`C 0 = 0` are used, so this holds for every solution of the chain. -/
theorem carry_bound (S C : ℕ → ℤ) (L : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hS : ∀ j < L, |S j| ≤ B) (h0 : C 0 = 0) (hc : ∀ j < L, C j + S j = 2 * C (j + 1)) :
    ∀ j ≤ L, |C j| ≤ B := by
  intro j
  induction j with
  | zero => intro _; rw [h0, abs_zero]; exact hB
  | succ j ih =>
    intro hj
    have h := hc j (by omega)
    have h1 := ih (by omega)
    have h2 := hS j (by omega)
    have : |2 * C (j + 1)| ≤ 2 * B := by
      rw [← h]; exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul] at this; norm_num at this; linarith

/-- The carries of a vanishing binary sum: `C j = -∑_{j ≤ j' < L} 2^(j'-j) S_{j'}`.
An integer by construction, so completeness needs no divisibility argument. -/
def carry (S : ℕ → ℤ) (L j : ℕ) : ℤ := -∑ i ∈ Ico j L, 2 ^ (i - j) * S i

lemma carry_rec (S : ℕ → ℤ) (L j : ℕ) (hj : j < L) :
    carry S L j + S j = 2 * carry S L (j + 1) := by
  unfold carry
  rw [sum_eq_sum_Ico_succ_bot hj, Nat.sub_self, pow_zero, one_mul, mul_neg, mul_sum]
  have : ∑ i ∈ Ico (j + 1) L, 2 ^ (i - j) * S i =
      ∑ i ∈ Ico (j + 1) L, 2 * (2 ^ (i - (j + 1)) * S i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_Ico.1 hi).1
    have e : i - j = (i - (j + 1)) + 1 := by omega
    rw [e, pow_succ]; ring
  rw [this]; ring

lemma carry_zero (S : ℕ → ℤ) (L : ℕ) (h : ∑ j ∈ range L, 2 ^ j * S j = 0) :
    carry S L 0 = 0 := by
  unfold carry
  simp only [Nat.sub_zero]
  rw [← range_eq_Ico, h, neg_zero]

lemma carry_top (S : ℕ → ℤ) (L : ℕ) : carry S L L = 0 := by simp [carry]

/-- **Completeness** of the carry chain over `ℤ`, with bounded carries. -/
theorem complete (S : ℕ → ℤ) (L : ℕ) (B : ℤ) (hB : 0 ≤ B) (hS : ∀ j < L, |S j| ≤ B)
    (h : ∑ j ∈ range L, 2 ^ j * S j = 0) :
    ∃ C : ℕ → ℤ, C 0 = 0 ∧ C L = 0 ∧ (∀ j < L, C j + S j = 2 * C (j + 1)) ∧
      ∀ j ≤ L, |C j| ≤ B :=
  ⟨carry S L, carry_zero S L h, carry_top S L, fun j hj => carry_rec S L j hj,
    carry_bound S (carry S L) L B hB hS (carry_zero S L h) fun j hj => carry_rec S L j hj⟩

/-- **The carry chain**, both directions over `ℤ`. -/
theorem iff (S : ℕ → ℤ) (L : ℕ) (B : ℤ) (hB : 0 ≤ B) (hS : ∀ j < L, |S j| ≤ B) :
    ∑ j ∈ range L, 2 ^ j * S j = 0 ↔
      ∃ C : ℕ → ℤ, C 0 = 0 ∧ C L = 0 ∧ (∀ j < L, C j + S j = 2 * C (j + 1)) ∧
        ∀ j ≤ L, |C j| ≤ B :=
  ⟨complete S L B hB hS, fun ⟨C, h0, hL, hc, _⟩ => sound S C L h0 hL hc⟩

/-! ### Binary digits -/

/-- A natural number below `2^L` is the sum of its binary digits. -/
lemma sum_digits : ∀ (L n : ℕ), n < 2 ^ L → ∑ j ∈ range L, 2 ^ j * (n / 2 ^ j % 2) = n := by
  intro L
  induction L with
  | zero => intro n hn; simp at hn; simp [hn]
  | succ L ih =>
    intro n hn
    rw [sum_range_succ']
    have hn2 : n / 2 < 2 ^ L := by rw [pow_succ] at hn; omega
    have e : ∀ j, 2 ^ (j + 1) * (n / 2 ^ (j + 1) % 2) = 2 * (2 ^ j * (n / 2 / 2 ^ j % 2)) := by
      intro j; rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm (2 ^ j) 2]; ring
    simp only [e, ← mul_sum, ih _ hn2]
    simp; omega

/-- The signed binary digit of an integer: `sign a` times the `j`-th bit of `|a|`.
Lies in `{-1, 0, 1}`. -/
def digit (a : ℤ) (j : ℕ) : ℤ := a.sign * ((a.natAbs / 2 ^ j % 2 : ℕ) : ℤ)

lemma abs_digit_le (a : ℤ) (j : ℕ) : |digit a j| ≤ 1 := by
  unfold digit
  rw [abs_mul]
  have h1 : |a.sign| ≤ 1 := by rcases Int.sign_trichotomy a with h | h | h <;> simp [h]
  have h2 : |((a.natAbs / 2 ^ j % 2 : ℕ) : ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; have := Nat.mod_lt (a.natAbs / 2 ^ j) two_pos; omega
  nlinarith [abs_nonneg a.sign, abs_nonneg ((a.natAbs / 2 ^ j % 2 : ℕ) : ℤ)]

/-- An integer with `|a| < 2^L` is the sum of its signed digits. -/
lemma sum_digit (a : ℤ) (L : ℕ) (h : a.natAbs < 2 ^ L) :
    ∑ j ∈ range L, 2 ^ j * digit a j = a := by
  unfold digit
  have := sum_digits L a.natAbs h
  have e : ∑ j ∈ range L, (2 : ℤ) ^ j * (a.sign * ((a.natAbs / 2 ^ j % 2 : ℕ) : ℤ)) =
      a.sign * ((∑ j ∈ range L, 2 ^ j * (a.natAbs / 2 ^ j % 2) : ℕ) : ℤ) := by
    push_cast; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e, this, Int.sign_mul_natAbs]

/-- A linear form with integer coefficients of bit length `≤ L` is a binary sum of digit
sums `S_j = ∑_i digit (a i) j * u i`, in any commutative ring. -/
lemma linear_eq_digits {K : Type*} [CommRing K] {ι : Type*} (T : Finset ι) (a : ι → ℤ)
    (u : ι → K) (L : ℕ) (h : ∀ i ∈ T, (a i).natAbs < 2 ^ L) :
    ∑ i ∈ T, (a i : K) * u i = ∑ j ∈ range L, 2 ^ j * ∑ i ∈ T, (digit (a i) j : K) * u i := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have e := congrArg (fun z : ℤ => (z : K)) (sum_digit (a i) L (h i hi))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at e
  rw [← e, sum_mul]
  refine sum_congr rfl fun j _ => by ring

end FracDenom.Carry
